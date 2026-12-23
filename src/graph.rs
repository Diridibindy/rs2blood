//! Who calls whom, as rustc resolved it, for `prune.py`: one `calls.tsv` per crate.
use crate::cx::Cx;
use rustc_hir as hir;
use rustc_hir::def::{DefKind, Res};
use rustc_hir::intravisit::{self, Visitor};
use rustc_hir::ExprKind;
use rustc_middle::ty::{self, TyCtxt, TypeVisitableExt, TypeckResults};
use rustc_span::def_id::DefId;
use std::collections::BTreeSet;

struct G<'a, 'tcx> { cx: &'a Cx<'tcx>, tr: &'tcx TypeckResults<'tcx>, env: ty::TypingEnv<'tcx>, from: String, out: &'a mut BTreeSet<String> }

fn id(cx: &Cx<'_>, d: DefId) -> String { let (a, b) = cx.name(d); format!("{a}.{b}") }

impl<'tcx> G<'_, 'tcx> {
    fn to(&mut self, s: String) { self.out.insert(format!("call\t{}\t{s}\n", self.from)); }

    fn ty(&mut self, d: DefId) { if self.cx.ours(d) { let s = format!("type:{}", id(self.cx, d)); self.to(s); } }

    fn def(&mut self, d: DefId, at: hir::HirId) {
        let tcx = self.cx.tcx;
        match tcx.def_kind(d) {
            DefKind::Ctor(..) => { let p = tcx.parent(d); let p = if tcx.def_kind(p) == DefKind::Variant { tcx.parent(p) } else { p }; self.ty(p) }
            DefKind::Variant => self.ty(tcx.parent(d)),
            DefKind::Fn | DefKind::AssocFn | DefKind::Const | DefKind::AssocConst | DefKind::Static { .. } => {
                let args = self.tr.node_args(at);
                let mut d = d;
                if tcx.trait_of_assoc(d).is_some() && !args.is_empty() {
                    let args = tcx.erase_and_anonymize_regions(args);
                    if !args.has_escaping_bound_vars() && !args.has_non_region_infer() {
                        if let Ok(Some(i)) = ty::Instance::try_resolve(tcx, self.env, d, args) { d = i.def_id(); }
                    }
                }
                // What a std function is told to use: `iter().map(T::name)`, `parse::<T>()`.
                for t in args.types() { if let ty::Adt(a, _) = t.peel_refs().kind() { if !self.cx.ours(d) { self.ty(a.did()); } } if let ty::FnDef(x, _) = t.kind() { if self.cx.ours(x) { let s = id(self.cx, x); self.to(s); } } }
                if !self.cx.ours(d) { return; }
                if tcx.trait_of_assoc(d).is_some() { let s = format!("trait:{}", id(self.cx, d)); self.to(s); }
                let s = id(self.cx, d);
                self.to(s);
            }
            _ => {}
        }
    }
}

impl<'tcx> Visitor<'tcx> for G<'_, 'tcx> {
    type NestedFilter = rustc_middle::hir::nested_filter::OnlyBodies;
    fn maybe_tcx(&mut self) -> TyCtxt<'tcx> { self.cx.tcx }
    fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
        match e.kind {
            ExprKind::Path(ref q) => { if let Res::Def(_, d) = self.tr.qpath_res(q, e.hir_id) { self.def(d, e.hir_id); } }
            ExprKind::Struct(..) => { if let ty::Adt(a, _) = self.tr.expr_ty(e).kind() { self.ty(a.did()); } }
            _ => {}
        }
        if let Some(d) = self.tr.type_dependent_def_id(e.hir_id) { self.def(d, e.hir_id); }
        intravisit::walk_expr(self, e);
    }
}

pub fn calls(cx: &Cx<'_>) -> String {
    let tcx = cx.tcx;
    let mut out = BTreeSet::new();
    for o in tcx.hir_body_owners() {
        let d = o.to_def_id();
        if !matches!(tcx.def_kind(d), DefKind::Fn | DefKind::AssocFn | DefKind::Const | DefKind::AssocConst | DefKind::Static { .. }) { continue; }
        let from = id(cx, d);
        if let Some(im) = tcx.impl_of_assoc(d) {
            if let Some(tr) = tcx.impl_opt_trait_ref(im) {
                if tcx.is_automatically_derived(im) { continue; }
                let t = tr.skip_binder().self_ty();
                let t = match t.peel_refs().kind() { ty::Adt(a, _) if cx.ours(a.did()) => format!("type:{}", id(cx, a.did())), _ => "type:".into() };
                let m = tcx.trait_item_of(d);
                match m { Some(m) if cx.ours(m) => out.insert(format!("impl\ttrait:{}\t{t}\t{from}\n", id(cx, m))), _ => out.insert(format!("call\t{t}\t{from}\n")) };
            }
        }
        let body = tcx.hir_body_owned_by(o);
        G { cx, tr: tcx.typeck(o), env: ty::TypingEnv::non_body_analysis(tcx, d), from, out: &mut out }.visit_expr(body.value);
    }
    out.into_iter().collect()
}
