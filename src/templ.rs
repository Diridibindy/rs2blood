//! Functions over traits that do I/O. Blood's traits are pure, so a type parameter cannot carry such a trait: the
//! function is written as a template (`<D2: io Trait>`), a call names the types it wants in its own name
//! (`f_IO_...`), and the merge writes one instance per combination asked for.
use crate::cx::Cx;
use crate::fx::{Fx, E};
use crate::types::K;
use rustc_hir as hir;
use rustc_hir::{ExprKind, HirId, PatKind};
use rustc_hir::def::Res;
use rustc_middle::ty::{self, Ty};
use rustc_span::def_id::{DefId, LocalDefId};
use std::collections::{BTreeMap, HashMap};
use std::path::{Path, PathBuf};

pub const MARK: &str = "_IO_";
const CODES: [(char, char); 15] = [('_', '_'), ('.', 'd'), (',', 'c'), (' ', 's'), ('<', 'l'), ('>', 'g'), ('[', 'b'), (']', 'e'), ('(', 'p'), (')', 'q'), ('|', 'i'), ('=', 'k'), (';', 'm'), (':', 'a'), ('&', 'r')];

pub fn encode(s: &str) -> String {
    let mut o = String::new();
    for c in s.chars() { match CODES.iter().find(|x| x.0 == c) { Some(x) => { o.push('_'); o.push(x.1); } None => o.push(c) } }
    o
}

fn decode(s: &str) -> String {
    let (mut o, mut it) = (String::new(), s.chars());
    while let Some(c) = it.next() { if c != '_' { o.push(c); continue; } let n = it.next().unwrap_or('_'); o.push(CODES.iter().find(|x| x.1 == n).map_or(n, |x| x.0)); }
    o
}

/// What stands for a type in a call: a generic parameter or a `&dyn` argument.
enum From { Generic(u32), Arg(usize) }

impl From { fn key(&self) -> usize { match self { From::Generic(i) => *i as usize, From::Arg(i) => 1000 + i } } }

impl<'tcx> Cx<'tcx> {
    /// Has methods a Blood trait cannot hold.
    pub fn io_trait(&self, d: DefId) -> bool {
        if let Some(r) = self.io_memo.borrow().get(&d) { return *r; }
        self.io_memo.borrow_mut().insert(d, false);
        let r = self.ours(d) && self.by_hand(d).is_none() && !self.absent(d) && (self.tcx.associated_items(d).in_definition_order().any(|a| matches!(a.kind, ty::AssocKind::Fn { .. }) && !crate::expr::is_any(self, a.def_id) && crate::items::poly(self, a.def_id))
            || self.clauses(d).iter().any(|c| matches!(c.kind().skip_binder(), ty::ClauseKind::Trait(p) if p.def_id() != d && p.self_ty().is_param(0) && self.io_trait(p.def_id()))));
        self.io_memo.borrow_mut().insert(d, r);
        r
    }

    /// `&dyn Trait` parameter `i` of `d` ends up in a value: it has to be the trait's enum from the start.
    pub fn keeps_dyn(&self, d: DefId, i: usize) -> bool {
        if !self.ours(d) { return false; }
        if let Some(t) = self.tcx.trait_item_of(d) { if t != d && self.ours(t) { return self.keeps_dyn(t, i); } }
        // A trait written by hand has no enum.
        if self.sig(d).inputs().get(i).and_then(|t| self.dyn_trait(t.peel_refs())).is_some_and(|t| self.by_hand(t).is_some()) { return false; }
        if let Some(v) = self.keeps_memo.borrow().get(&(d, i)) { return *v; }
        self.keeps_memo.borrow_mut().insert((d, i), false);
        let r = if d.is_local() {
            let mut all: Vec<LocalDefId> = vec![d.expect_local()];
            if let Some(tr) = self.tcx.trait_of_assoc(d) { for im in self.tcx.all_impls(tr).filter(|x| x.is_local()) { all.extend(self.tcx.associated_items(im).in_definition_order().filter(|a| a.trait_item_def_id() == Some(d)).filter_map(|a| a.def_id.as_local())); } }
            all.into_iter().any(|l| self.keeps_in(l, i))
        } else { let (ns, n) = self.raw_name(d); self.known_keeps.contains(&format!("{ns}.{n}#{i}")) };
        self.keeps_memo.borrow_mut().insert((d, i), r);
        r
    }

    fn keeps_in(&self, l: LocalDefId, i: usize) -> bool {
        let Some(body) = self.tcx.hir_maybe_body_owned_by(l) else { return false };
        let Some(p) = body.params.get(i) else { return false };
        let PatKind::Binding(_, id, _, _) = p.pat.kind else { return false };
        struct S<'a, 'tcx> { cx: &'a Cx<'tcx>, tr: &'tcx ty::TypeckResults<'tcx>, ids: Vec<HirId>, kept: bool }
        impl<'tcx> hir::intravisit::Visitor<'tcx> for S<'_, 'tcx> {
            type NestedFilter = rustc_middle::hir::nested_filter::OnlyBodies;
            fn maybe_tcx(&mut self) -> ty::TyCtxt<'tcx> { self.cx.tcx }
            fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
                if let ExprKind::Path(hir::QPath::Resolved(_, p)) = e.kind { if let Res::Local(id) = p.res { if self.ids.contains(&id) { self.used(e); } } }
                hir::intravisit::walk_expr(self, e)
            }
        }
        impl<'tcx> S<'_, 'tcx> {
            fn used(&mut self, e: E<'tcx>) {
                let mut at = e.hir_id;
                loop {
                    let r = match self.cx.tcx.parent_hir_node(at) {
                        hir::Node::Expr(p) => match p.kind {
                            ExprKind::AddrOf(..) | ExprKind::Unary(hir::UnOp::Deref, _) | ExprKind::DropTemps(_) | ExprKind::Cast(..) => { at = p.hir_id; continue; }
                            ExprKind::MethodCall(_, r, ..) if r.hir_id == at => false,
                            ExprKind::MethodCall(_, _, a, _) => self.arg(p, a.iter().position(|x| x.hir_id == at).unwrap() + 1),
                            ExprKind::Call(f, _) if f.hir_id == at => false,
                            ExprKind::Call(_, a) => self.arg(p, a.iter().position(|x| x.hir_id == at).unwrap()),
                            _ => true,
                        },
                        hir::Node::Stmt(_) => false,
                        hir::Node::LetStmt(l) => match l.pat.kind { PatKind::Binding(_, id, _, None) if l.els.is_none() => { if !self.ids.contains(&id) { self.ids.push(id); } false } PatKind::Wild => false, _ => true },
                        _ => true,
                    };
                    self.kept |= r;
                    return;
                }
            }
            fn arg(&self, call: E<'tcx>, i: usize) -> bool {
                let Some(d) = self.cx.callee(self.tr, call) else { return true };
                if !self.cx.ours(d) { return true; }
                match self.cx.sig(d).inputs().get(i).map(|t| t.kind()) {
                    Some(ty::Ref(_, u, _)) => if self.cx.dyn_trait(u).is_some() { self.cx.keeps_dyn(d, i) } else { !matches!(u.kind(), ty::Param(_)) },
                    _ => true,
                }
            }
        }
        let mut s = S { cx: self, tr: self.tcx.typeck(l), ids: vec![id], kept: false };
        hir::intravisit::Visitor::visit_expr(&mut s, body.value);
        s.kept
    }

    /// Whether `d` calls, through parameter `key` (a generic's index, or 1000 plus an argument's), what a trait bound cannot carry.
    pub fn inst(&self, d: DefId, key: usize) -> bool {
        if self.tcx.trait_item_of(d).is_some_and(|t| self.ours(t)) {
            // One rule for a trait's method and every implementation of it.
            if key >= 1000 { return self.sig(d).inputs().get(key - 1000).and_then(|t| self.dyn_trait(t.peel_refs())).is_some_and(|t| self.io_trait(t)); }
            return self.clauses(d).iter().any(|c| matches!(c.kind().skip_binder(), ty::ClauseKind::Trait(b) if matches!(b.self_ty().kind(), ty::Param(p) if p.index as usize == key) && self.io_trait(b.def_id())));
        }
        if d.is_local() { return self.inst.borrow().contains(&(d, key)); }
        let (ns, n) = self.raw_name(d);
        self.known_inst.contains(&format!("{ns}.{n}#{key}"))
    }

    /// Finds the local functions `inst` holds for.
    pub fn find_inst(&self) {
        struct S<'a, 'tcx> { cx: &'a Cx<'tcx>, tr: &'tcx ty::TypeckResults<'tcx>, d: DefId, ids: Vec<(HirId, usize)>, direct: Vec<(DefId, usize)>, edges: Vec<((DefId, usize), (DefId, usize))> }
        impl<'tcx> S<'_, 'tcx> {
            fn param(&self, t: Ty<'tcx>) -> Option<usize> { if let ty::Param(p) = t.peel_refs().kind() { Some(p.index as usize) } else { None } }
            /// The parameter `a` is, by its type or its name.
            fn from(&self, a: E<'tcx>) -> Option<usize> {
                let adj = self.tr.expr_adjustments(a);
                let t = if let Some(ty::adjustment::Adjust::Pointer(ty::adjustment::PointerCoercion::Unsize)) = adj.last().map(|a| &a.kind) { if adj.len() > 1 { adj[adj.len() - 2].target } else { self.tr.expr_ty(a) } } else { self.tr.expr_ty_adjusted(a) };
                if let Some(p) = self.param(t) { return Some(p); }
                if !matches!(t.peel_refs().kind(), ty::Dynamic(..)) { return None; }
                let mut x = Fx::unblock(a);
                while let ExprKind::AddrOf(_, _, y) | ExprKind::Unary(hir::UnOp::Deref, y) = x.kind { x = Fx::unblock(y); }
                let ExprKind::Path(hir::QPath::Resolved(_, p)) = x.kind else { return None };
                let Res::Local(id) = p.res else { return None };
                self.ids.iter().find(|i| i.0 == id).map(|i| i.1)
            }
            /// A place other than a parameter that holds a `&T`.
            fn borrowed(&self, a: E<'tcx>) -> bool {
                let mut x = Fx::unblock(a);
                while let ExprKind::AddrOf(_, _, y) | ExprKind::Unary(hir::UnOp::Deref, y) = x.kind { x = Fx::unblock(y); }
                let t = self.tr.expr_ty(x);
                if !matches!(t.kind(), ty::Ref(_, u, _) if matches!(u.kind(), ty::Param(_))) { return false; }
                !matches!(x.kind, ExprKind::Path(hir::QPath::Resolved(_, p)) if matches!(p.res, Res::Local(id) if self.ids.iter().any(|i| i.0 == id)))
            }
            /// The traits asked of parameter `k` in so many words.
            fn bounds(&self, k: usize) -> Vec<DefId> {
                if k >= 1000 { return self.cx.sig(self.d).inputs().get(k - 1000).and_then(|t| self.cx.dyn_trait(t.peel_refs())).into_iter().collect(); }
                self.cx.clauses(self.d).iter().filter_map(|c| match c.kind().skip_binder() { ty::ClauseKind::Trait(b) if matches!(b.self_ty().kind(), ty::Param(p) if p.index as usize == k) => Some(b.def_id()), _ => None }).collect()
            }
            fn call(&mut self, c: DefId, nargs: ty::GenericArgs<'tcx>, args: &[E<'tcx>]) {
                if !self.cx.ours(c) { return; }
                if self.cx.tcx.trait_of_assoc(c).is_some() && crate::items::poly(self.cx, c) {
                    let k = args.first().and_then(|a| self.from(a)).or_else(|| nargs.types().next().and_then(|t| self.param(t)));
                    if let Some(k) = k { self.direct.push((self.d, k)); }
                }
                if let (Some(t), Some(a)) = (self.cx.tcx.trait_of_assoc(c), args.first()) { if let Some(k) = self.from(a) {
                    // A bound of ours does not bring its supertraits, and a borrowed `T` has none of `T`'s traits.
                    if self.borrowed(a) || !self.bounds(k).contains(&t) { self.direct.push((self.d, k)); }
                } }
                for a in args { if self.borrowed(a) && self.cx.ours(c) { if let Some(k) = self.from(a) { self.direct.push((self.d, k)); } } }
                for (_, p) in self.cx.params(c, false) {
                    let (k, key) = match p { From::Generic(i) => (nargs.get(i as usize).and_then(|a| a.as_type()).and_then(|t| self.param(t)), i as usize), From::Arg(i) => (args.get(i).and_then(|a| self.from(a)), 1000 + i) };
                    if let Some(k) = k { self.edges.push(((self.d, k), (c, key))); }
                }
            }
        }
        impl<'tcx> hir::intravisit::Visitor<'tcx> for S<'_, 'tcx> {
            type NestedFilter = rustc_middle::hir::nested_filter::OnlyBodies;
            fn maybe_tcx(&mut self) -> ty::TyCtxt<'tcx> { self.cx.tcx }
            fn visit_local(&mut self, l: &'tcx hir::LetStmt<'tcx>) {
                if let (PatKind::Binding(_, id, _, None), Some(e)) = (l.pat.kind, l.init) { if matches!(self.tr.expr_ty(e).peel_refs().kind(), ty::Dynamic(..)) { if let Some(k) = self.from(e) { self.ids.push((id, k)); } } }
                hir::intravisit::walk_local(self, l)
            }
            fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
                if let ExprKind::MethodCall(p, _, _, _) = e.kind { if matches!(p.ident.as_str(), "is" | "downcast_ref" | "downcast_mut") { if let Some(k) = self.tr.node_args(e.hir_id).types().last().and_then(|t| if let ty::Param(p) = t.kind() { Some(p.index as usize) } else { None }) { self.direct.push((self.d, k)); } } }
                match e.kind {
                    ExprKind::MethodCall(_, r, a, _) => if let Some(c) = self.tr.type_dependent_def_id(e.hir_id) { let v: Vec<_> = std::iter::once(r).chain(a).collect(); self.call(c, self.tr.node_args(e.hir_id), &v); },
                    ExprKind::Call(f, a) => if let ExprKind::Path(ref q) = f.kind { if let Res::Def(hir::def::DefKind::Fn | hir::def::DefKind::AssocFn, c) = self.tr.qpath_res(q, f.hir_id) { let v: Vec<_> = a.iter().collect(); self.call(c, self.tr.node_args(f.hir_id), &v); } },
                    ExprKind::Path(ref q) => if let Res::Def(hir::def::DefKind::Fn | hir::def::DefKind::AssocFn, c) = self.tr.qpath_res(q, e.hir_id) { self.call(c, self.tr.node_args(e.hir_id), &[]); },
                    _ => {}
                }
                hir::intravisit::walk_expr(self, e)
            }
        }
        let tcx = self.tcx;
        let (mut have, mut edges) = (std::collections::HashSet::new(), vec![]);
        for l in tcx.hir_body_owners() {
            let d = l.to_def_id();
            if !matches!(tcx.def_kind(d), hir::def::DefKind::Fn | hir::def::DefKind::AssocFn) { continue; }
            let Some(body) = tcx.hir_maybe_body_owned_by(l) else { continue };
            let ids = body.params.iter().enumerate().filter_map(|(i, p)| if let PatKind::Binding(_, id, _, _) = p.pat.kind { Some((id, 1000 + i)) } else { None }).collect();
            let mut s = S { cx: self, tr: tcx.typeck(l), d, ids, direct: vec![], edges: vec![] };
            hir::intravisit::Visitor::visit_expr(&mut s, body.value);
            have.extend(s.direct);
            edges.extend(s.edges);
        }
        for (_, to) in &edges { if !to.0.is_local() || tcx.trait_item_of(to.0).is_some() { if self.inst(to.0, to.1) { have.insert(*to); } } }
        loop { let n = have.len(); for (a, b) in &edges { if have.contains(b) { have.insert(*a); } } if have.len() == n { break; } }
        *self.inst.borrow_mut() = have.into_iter().filter(|h| h.0.is_local()).collect();
    }

    fn io_params(&self, d: DefId, dyn_only: bool) -> Vec<(String, From)> { self.params(d, dyn_only).into_iter().filter(|(_, p)| self.inst(d, p.key())).collect() }

    /// Has a reference inside: no type argument of a generic function, so the function gets an instance.
    pub fn holds_ref(&self, t: Ty<'tcx>, env: ty::TypingEnv<'tcx>, seen: &mut Vec<DefId>) -> bool {
        match t.kind() {
            ty::Ref(_, u, m) => m.is_mut() || !matches!(u.kind(), ty::Str | ty::Slice(_)) && self.ty(t, env).starts_with("view ") || self.holds_ref(u, env, seen),
            ty::Tuple(ts) => ts.iter().any(|t| self.holds_ref(t, env, seen)),
            ty::Array(t, _) | ty::Slice(t) => self.holds_ref(t, env, seen),
            ty::Adt(a, args) => args.types().any(|t| self.holds_ref(t, env, seen)) || self.ours(a.did()) && self.by_hand(a.did()).is_none() && !matches!(self.kind(t), K::Rc | K::Weak) && !seen.contains(&a.did()) && {
                seen.push(a.did());
                a.all_fields().any(|f| self.holds_ref(self.norm(f.ty(self.tcx, args).skip_norm_wip(), env), env, seen))
            },
            _ => false,
        }
    }

    /// The parameters of `d` its instances may differ in.
    fn params(&self, d: DefId, dyn_only: bool) -> Vec<(String, From)> {
        let tcx = self.tcx;
        let g = tcx.generics_of(d);
        let mut out = vec![];
        if !dyn_only {
            for p in g.parent.map(|p| tcx.generics_of(p).own_params.as_slice()).unwrap_or(&[]).iter().chain(&g.own_params) {
                if p.name.as_str() == "Self" || !matches!(p.kind, ty::GenericParamDefKind::Type { .. }) { continue; }
                let t = Ty::new_param(tcx, p.index, p.name);
                if self.fn_bound(t, d).is_some() || self.conv_bound(t, d).is_some() { continue; }
                { let ty::Param(pp) = t.kind() else { continue }; if !self.clauses(d).iter().any(|c| matches!(c.kind().skip_binder(), ty::ClauseKind::Trait(b) if b.self_ty() == t && self.ours(b.def_id()))) { continue; } out.push((crate::types::param_name(pp), From::Generic(p.index))); }
            }
        }
        let env = ty::TypingEnv::non_body_analysis(tcx, d);
        let kept = self.kept(d);
        let mut k = 0;
        for (i, t) in self.sig(d).inputs().iter().enumerate() {
            if self.kind(self.norm(*t, env)) == K::Phantom { continue; }
            if let ty::Ref(_, u, _) = t.kind() { if kept.get(i) != Some(&true) && self.dyn_trait(u).is_some() && !self.keeps_dyn(d, i) { out.push((format!("D{k}"), From::Arg(i))); } }
            k += 1;
        }
        out
    }
}

/// The type `a` has before it becomes a `&dyn Trait`, by its full name.
fn from_type<'tcx>(f: &mut Fx<'_, 'tcx>, a: E<'tcx>) -> String {
    let adj = f.tr.expr_adjustments(a);
    let t = if let Some(ty::adjustment::Adjust::Pointer(ty::adjustment::PointerCoercion::Unsize)) = adj.last().map(|a| &a.kind) { if adj.len() > 1 { adj[adj.len() - 2].target } else { f.ety(a) } } else { f.aty(a) };
    let t = f.inst_ty(t);
    let t = f.cx.norm(t, f.env).peel_refs();
    if matches!(t.kind(), ty::Dynamic(..)) {
        let x = crate::pat::strip(f, a);
        if let ExprKind::Path(hir::QPath::Resolved(_, p)) = x.kind { if let Res::Local(id) = p.res { if let Some(n) = f.dyn_names.get(&id) { return n.clone(); } } }
    }
    abs_type(f, t)
}

fn abs_type<'tcx>(f: &Fx<'_, 'tcx>, t: Ty<'tcx>) -> String { let (cx, env) = (f.cx, f.env); let s = cx.strip_view(cx.abs(|| cx.ty(t, env))); if cx.holds_ref(t.peel_refs(), env, &mut vec![]) { format!("&{s}") } else { s } }

/// The same for a function used as a value: `&dyn` arguments come in as the trait's enum.
pub fn mark_value<'tcx>(f: &mut Fx<'_, 'tcx>, d: DefId) -> String {
    let ps = f.cx.io_params(d, true);
    if ps.is_empty() { return String::new(); }
    let sig = f.cx.sig(d);
    let v: Vec<String> = ps.into_iter().map(|(n, p)| { let From::Arg(i) = p else { unreachable!() }; format!("{n}={}", abs_type(f, sig.inputs()[i].peel_refs())) }).collect();
    let (ns, n) = f.cx.name(d);
    format!("{MARK}{}", encode(&format!("{ns}.{n}|{}", v.join(";"))))
}

fn generic_name(f: &Fx<'_, '_>, t: &str) -> bool { let mut g = Some(f.owner); while let Some(d) = g { let x = f.cx.tcx.generics_of(d); if x.own_params.iter().any(|p| p.name.as_str() == t) { return true; } g = x.parent; } false }

/// What a call adds to the name of `d`: the instance it wants. `mono` names a target other than `d` itself.
pub fn mark<'tcx>(f: &mut Fx<'_, 'tcx>, d: DefId, nargs: ty::GenericArgs<'tcx>, args: &[E<'tcx>], sfx: &str, mono: Option<&str>) -> String {
    let tcx = f.cx.tcx;
    let ps = f.cx.params(d, mono.is_some());
    let pure = tcx.trait_of_assoc(d).is_some() && !crate::items::poly(f.cx, d);
    let mut out = vec![];
    for (n, p) in ps {
        let hard = f.cx.inst(d, p.key());
        if pure && !hard { continue; }
        let t = match p {
            From::Generic(i) => nargs.get(i as usize).and_then(|a| a.as_type()).map(|t| { let t = f.inst_ty(t); let t = f.cx.norm(t, f.env); abs_type(f, t) }),
            From::Arg(i) => args.get(i).map(|a| from_type(f, a)),
        };
        let Some(t) = t else { if hard { return String::new(); } continue };
        // Otherwise only for a type that holds references, or one that may turn out to.
        if !hard && !t.contains('&') && !f.dyn_names.values().any(|x| *x == t) && !generic_name(f, &t) { continue; }
        out.push(format!("{n}={t}"));
    }
    if out.is_empty() { return String::new(); }
    let q = match mono {
        Some(m) => m.to_string(),
        None if tcx.trait_of_assoc(d).is_some() && !args.is_empty() => { let r = from_type(f, args[0]); format!("{r}::{}{}{sfx}", f.cx.name(d).1.rsplit('.').next().unwrap(), f.cx.poly_suffix(d)) }
        None => { let (ns, n) = f.cx.name(d); format!("{ns}.{n}{sfx}") }
    };
    format!("{MARK}{}", encode(&format!("{q}|{}", out.join(";"))))
}

struct Def { file: usize, name: String, params: Vec<(String, String, bool)>, rest: String }

fn split_top(s: &str, sep: char) -> Vec<String> {
    let (mut d, mut o, mut cur) = (0, vec![], String::new());
    let mut prev = ' ';
    for c in s.chars() {
        match c { '<' | '(' | '[' | '{' => d += 1, '>' if prev == '-' => {} '>' | ')' | ']' | '}' => d -= 1, _ => {} }
        prev = c;
        if c == sep && d == 0 { o.push(std::mem::take(&mut cur)); } else { cur.push(c); }
    }
    if !cur.trim().is_empty() { o.push(cur); }
    o.into_iter().map(|x| x.trim().to_string()).collect()
}

/// `name`, its parameters and what follows them, of a `fn` line.
fn head(l: &str) -> Option<(String, Vec<(String, String, bool)>, String)> {
    let l = l.strip_prefix("fn ")?;
    let at = l.find(['<', '('])?;
    if !l[at..].starts_with('<') { return None; }
    let (mut d, mut end, mut prev) = (0, 0, ' ');
    for (i, c) in l[at..].char_indices() { match c { '<' => d += 1, '>' if prev != '-' => { d -= 1; if d == 0 { end = at + i; break; } } _ => {} } prev = c; }
    let ps: Vec<(String, String, bool)> = split_top(&l[at + 1..end], ',').into_iter().map(|p| { let (n, b) = p.split_once(": ").map_or((p.clone(), String::new()), |(a, b)| (a.to_string(), b.to_string())); let io = b.split(" + ").any(|x| x.starts_with("io ")); (n, b, io) }).collect();
        Some((l[..at].to_string(), ps, l[end + 1..].to_string()))
}

fn blood_files(d: &Path, out: &mut Vec<PathBuf>) {
    let mut v: Vec<PathBuf> = std::fs::read_dir(d).into_iter().flatten().flatten().map(|e| e.path()).collect();
    v.sort();
    for p in v { if p.is_dir() { blood_files(&p, out); } else if p.extension().is_some_and(|x| x == "blood") { out.push(p); } }
}

fn word_sub(s: &str, map: &[(String, String)]) -> String {
    let mut o = String::with_capacity(s.len());
    let mut w = String::new();
    let mut flush = |w: &mut String, o: &mut String| { if !w.is_empty() { if let Some((a, p)) = w.split_once("CAST_") { if let Some(m) = map.iter().find(|m| m.0 == p) { o.push_str(a); o.push_str(&crate::facts::variant_of(m.1.trim_start_matches('&'))); w.clear(); return; } } match map.iter().find(|m| m.0 == *w) { Some(m) if !o.ends_with('.') => o.push_str(&m.1), _ => o.push_str(w) } w.clear(); } };
    for c in s.chars() { if c.is_alphanumeric() || c == '_' { w.push(c); } else { flush(&mut w, &mut o); o.push(c); } }
    flush(&mut w, &mut o);
    o
}

struct Work { defs: HashMap<String, Def>, names: BTreeMap<String, String>, used: HashMap<String, String>, queue: Vec<(String, Vec<String>, String)> }

impl Work {
    /// Replaces the marks in `s`, after `map` is applied to what they say.
    fn marks(&mut self, s: &str, map: &[(String, String)]) -> String {
        let mut o = String::with_capacity(s.len());
        let mut rest = s;
        while let Some(i) = rest.find(MARK) {
            let end = rest[i..].find(|c: char| !(c.is_alphanumeric() || c == '_')).map_or(rest.len(), |x| i + x);
            o.push_str(&rest[..i]);
            let said = decode(&rest[i + MARK.len()..end]);
            rest = &rest[end..];
            let (q, ps) = said.split_once('|').unwrap_or((&said, ""));
            let q = &word_sub(q, map);
            let mut have: Vec<(String, String)> = split_top(ps, ';').iter().filter_map(|p| p.split_once('=').map(|(a, b)| (a.to_string(), word_sub(b, map)))).collect();
            let key = match q.split_once("::") { Some((r, m)) => format!("{}.{m}", r.split('<').next().unwrap()), None => q.to_string() };
            let key = key.trim_start_matches('&').to_string();
            let Some(d) = self.defs.get(&key) else { continue };
            if !d.params.iter().any(|p| p.2) && !have.iter().any(|h| h.1.contains('&') && d.params.iter().any(|p| p.0 == h.0)) { continue; }
            // The receiver says what its own parameters are.
            if let Some((r, _)) = q.split_once("::") { if let (Some(a), Some(b)) = (r.split_once('<'), d.rest.split_once("me: ").and_then(|x| x.1.split_once('<'))) {
                let theirs = split_top(a.1.strip_suffix('>').unwrap_or(a.1), ',');
                let mut depth = 1;
                let n = b.1.find(|c| { match c { '<' => depth += 1, '>' => depth -= 1, _ => {} } depth == 0 }).unwrap_or(0);
                for (p, t) in split_top(&b.1[..n], ',').into_iter().zip(theirs) { if !have.iter().any(|h| h.0 == p) { have.push((p, t)); } }
            } }
            // What stays a type parameter keeps its name.
            let args: Vec<String> = d.params.iter().map(|p| have.iter().find(|h| h.0 == p.0 && (p.2 || h.1.contains('&'))).map_or(p.0.clone(), |h| h.1.clone())).collect();
            let id = format!("{key}|{}", args.join(";"));
            let sfx = match self.names.get(&id) { Some(s) => s.clone(), None => {
                let short: String = args.iter().enumerate().filter(|(i, a)| d.params[*i].2 || a.contains('&')).map(|(_, a)| a.split(|c: char| !(c.is_alphanumeric() || c == '_' || c == '.')).filter(|w| !w.is_empty() && *w != "view").map(|w| w.rsplit('.').next().unwrap()).collect::<String>()).collect::<Vec<_>>().join("_");
                let mut s = format!("__{short}");
                let mut n = 2;
                while self.used.contains_key(&format!("{key}{s}")) { s = format!("__{short}{n}"); n += 1; }
                self.used.insert(format!("{key}{s}"), id.clone());
                self.names.insert(id, s.clone());
                self.queue.push((key, args, s.clone()));
                s
            } };
            o.push_str(&sfx);
        }
        o.push_str(rest);
        o
    }
}

/// Writes the instances into the files under `dir` and drops the templates.
pub fn instantiate(dir: &Path) {
    let mut paths = vec![];
    blood_files(dir, &mut paths);
    let mut w = Work { defs: HashMap::new(), names: BTreeMap::new(), used: HashMap::new(), queue: vec![] };
    let mut texts: Vec<String> = vec![];
    let mut before: Vec<String> = vec![];
    for (fi, p) in paths.iter().enumerate() {
        let s = std::fs::read_to_string(p).unwrap_or_default();
        let ns = s.lines().find_map(|l| l.strip_prefix("namespace ")).unwrap_or("").trim().to_string();
        let mut kept = String::with_capacity(s.len());
        let mut it = s.lines();
        while let Some(l) = it.next() {
            let Some((name, params, rest)) = head(l) else { kept.push_str(l); kept.push('\n'); continue };
            let mut t = rest;
            if l.ends_with('{') { for l in it.by_ref() { t.push('\n'); t.push_str(l); if l == "}" { break; } } }
            if !params.iter().any(|p| p.2) { kept.push_str(l); kept.push('\n'); if l.ends_with('{') { kept.push_str(t.split_once('\n').map_or("", |x| x.1)); kept.push('\n'); } }
            w.defs.insert(format!("{ns}.{name}"), Def { file: fi, name, params, rest: t });
        }
        texts.push(kept);
        before.push(s);
    }
    for i in 0..texts.len() { if texts[i].contains(MARK) { let t = w.marks(&std::mem::take(&mut texts[i]), &[]); texts[i] = t; } }
    let mut n = 0;
    while let Some((key, args, sfx)) = w.queue.pop() {
        n += 1;
        if n > 100_000 { eprintln!("too many instances"); break; }
        let d = &w.defs[&key];
        let map: Vec<(String, String)> = d.params.iter().map(|p| p.0.clone()).zip(args.iter().cloned()).filter(|x| x.0 != x.1).collect();
        let plain: Vec<(String, String)> = map.iter().map(|m| (m.0.clone(), m.1.replace('&', ""))).collect();
        let g: Vec<String> = d.params.iter().filter(|p| !map.iter().any(|m| m.0 == p.0)).map(|p| if p.1.is_empty() { p.0.clone() } else { format!("{}: {}", p.0, p.1) }).collect();
        let (file, name, rest) = (d.file, d.name.clone(), d.rest.clone());
        let g = if g.is_empty() { String::new() } else { format!("<{}>", g.join(", ")) };
        let body = w.marks(&rest, &map);
        texts[file].push_str(&format!("\nfn {name}{sfx}{}\n", word_sub(&format!("{g}{body}"), &plain)));
    }
    for (i, p) in paths.iter().enumerate() { if texts[i] != before[i] { std::fs::write(p, &texts[i]).unwrap(); } }
    eprintln!("{} templates, {n} instances", w.defs.values().filter(|d| d.params.iter().any(|p| p.2)).count());
}
