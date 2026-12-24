//! Writes through `&T`: `Cell`, `RefCell`, locks and atomics are plain fields in Blood, so a parameter
//! whose interior a function changes is `mut`, all the way up the call graph.
use crate::cx::Cx;
use crate::types::K;
use rustc_hir as hir;
use rustc_hir::def::{DefKind, Res};
use rustc_hir::{ExprKind, HirId, PatKind};
use rustc_middle::ty;
use rustc_span::def_id::DefId;
use std::collections::{HashMap, HashSet};

type E<'tcx> = &'tcx hir::Expr<'tcx>;

fn writes(k: &str) -> bool {
    let (h, m) = k.split_once("::").unwrap_or(("", k));
    match h {
        "RefCell" => matches!(m, "borrow_mut" | "replace" | "take" | "swap" | "replace_with" | "try_borrow_mut"),
        "Cell" => matches!(m, "set" | "replace" | "take" | "swap" | "update"),
        "Mutex" => matches!(m, "lock" | "try_lock"),
        "RwLock" => matches!(m, "write" | "try_write"),
        "OnceLock" | "OnceCell" => matches!(m, "set" | "get_or_init"),
        _ => h.starts_with("Atomic") && (m == "store" || m == "swap" || m.starts_with("fetch_") || m.starts_with("compare_exchange")),
    }
}

struct S<'b, 'tcx> {
    cx: &'b Cx<'tcx>,
    tr: &'tcx ty::TypeckResults<'tcx>,
    from: HashMap<HirId, Result<usize, E<'tcx>>>,
    hit: HashSet<usize>,
    /// (callee, its parameter, ours)
    pass: Vec<(DefId, usize, usize)>,
    ops: Vec<E<'tcx>>,
    calls: Vec<(DefId, usize, E<'tcx>)>,
}

impl<'tcx> S<'_, 'tcx> {
    fn bind(&mut self, p: &'tcx hir::Pat<'tcx>, to: Result<usize, E<'tcx>>) {
        let mut v = vec![];
        p.each_binding(|_, id, _, _| v.push(id));
        for id in v { self.from.insert(id, to); }
    }

    /// The parameter whose storage `e` reaches without passing through an `Rc`.
    fn root(&self, e: E<'tcx>, depth: usize) -> Option<usize> {
        if depth > 40 { return None; }
        let t = self.tr.expr_ty_opt(e)?;
        if matches!(self.cx.kind(t.peel_refs()), K::Rc | K::Weak) { return None; }
        match e.kind {
            ExprKind::Path(ref q) => match self.tr.qpath_res(q, e.hir_id) { Res::Local(id) => match self.from.get(&id)? { Ok(i) => Some(*i), Err(x) => self.root(x, depth + 1) }, _ => None },
            ExprKind::Field(x, _) | ExprKind::Index(x, ..) | ExprKind::AddrOf(_, _, x) | ExprKind::Unary(hir::UnOp::Deref, x) | ExprKind::DropTemps(x) => self.root(x, depth + 1),
            ExprKind::Block(b, _) => self.root(b.expr?, depth + 1),
            ExprKind::MethodCall(_, x, ..) | ExprKind::Call(_, [x, ..]) if t.walk().any(|x| x.as_type().is_some_and(|t| t.is_ref() || matches!(self.cx.kind(t), K::Guard | K::Iter))) => self.root(x, depth + 1),
            ExprKind::Match(x, _, hir::MatchSource::TryDesugar(_)) => self.root(x, depth + 1),
            _ => None,
        }
    }
}

impl<'tcx> hir::intravisit::Visitor<'tcx> for S<'_, 'tcx> {
    type NestedFilter = rustc_middle::hir::nested_filter::OnlyBodies;
    fn maybe_tcx(&mut self) -> ty::TyCtxt<'tcx> { self.cx.tcx }
    fn visit_local(&mut self, l: &'tcx hir::LetStmt<'tcx>) { if let Some(i) = l.init { self.bind(l.pat, Err(i)); } hir::intravisit::walk_local(self, l) }
    fn visit_expr(&mut self, e: E<'tcx>) {
        match e.kind {
            ExprKind::Let(l) => self.bind(l.pat, Err(l.init)),
            ExprKind::Match(s, arms, _) => for a in arms { self.bind(a.pat, Err(s)) },
            ExprKind::MethodCall(_, r, args, _) => {
                for a in args { if let ExprKind::Closure(c) = a.kind { for p in self.cx.tcx.hir_body(c.body).params { self.bind(p.pat, Err(r)); } } }
                if let Some(d) = self.tr.type_dependent_def_id(e.hir_id) {
                    if self.cx.ours(d) { for (i, a) in std::iter::once(r).chain(args.iter()).enumerate() { self.calls.push((d, i, a)); } } else if writes(&self.cx.short(d)) { self.ops.push(r); }
                }
            }
            ExprKind::Call(_, args) => if let Some(d) = self.cx.callee(self.tr, e) {
                if self.cx.ours(d) { for (i, a) in args.iter().enumerate() { self.calls.push((d, i, a)); } } else if writes(&self.cx.short(d)) { if let Some(a) = args.first() { self.ops.push(a); } }
            } else {
                for a in args { if self.tr.expr_ty_adjusted_opt(a).is_some_and(|t| matches!(t.kind(), rustc_middle::ty::Ref(_, u, _) if self.cx.has_interior_mut(u, 0))) { self.ops.push(a); } }
            },
            _ => {}
        }
        hir::intravisit::walk_expr(self, e)
    }
}

pub fn run(cx: &Cx<'_>, known: &HashSet<String>) {
    let tcx = cx.tcx;
    let mut hit: HashSet<(DefId, usize)> = HashSet::new();
    let mut edges: Vec<((DefId, usize), (DefId, usize))> = vec![];
    for id in tcx.hir_body_owners() {
        if !matches!(tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn) { continue; }
        let d = id.to_def_id();
        if cx.adopted.contains_key(&cx.raw_name(d).0) || cx.by_hand(d).is_some() { continue; }
        let body = tcx.hir_body_owned_by(id);
        let mut s = S { cx, tr: tcx.typeck(id), from: HashMap::new(), hit: HashSet::new(), pass: vec![], ops: vec![], calls: vec![] };
        let ins = cx.sig(d).inputs().to_vec();
        for (i, p) in body.params.iter().enumerate() {
            if !matches!(ins.get(i).map(|t| t.kind()), Some(ty::Ref(_, _, m)) if !m.is_mut()) { continue; }
            if let PatKind::Binding(_, id, _, None) = p.pat.kind { s.from.insert(id, Ok(i)); }
        }
        hir::intravisit::Visitor::visit_expr(&mut s, body.value);
        for x in std::mem::take(&mut s.ops) { if let Some(i) = s.root(x, 0) { s.hit.insert(i); } }
        for (g, j, x) in std::mem::take(&mut s.calls) { if let Some(i) = s.root(x, 0) { s.pass.push((g, j, i)); } }
        for i in s.hit { hit.insert((d, i)); }
        for (g, j, i) in s.pass {
            edges.push(((d, i), (g, j)));
            if !g.is_local() { let (ns, n) = cx.raw_name(g); if known.contains(&format!("{ns}.{n}#{j}")) { hit.insert((g, j)); } }
        }
        if let Some(t) = tcx.trait_item_of(d) { if cx.ours(t) { for i in 0..body.params.len() { edges.push(((t, i), (d, i))); edges.push(((d, i), (t, i))); } } }
    }
    loop {
        let n = hit.len();
        for (a, b) in &edges { if hit.contains(b) { hit.insert(*a); } }
        if hit.len() == n { break; }
    }
    hit.retain(|(d, _)| !d.is_local() || !cx.adopted.contains_key(&cx.raw_name(*d).0));
    let mut by: HashMap<DefId, Vec<usize>> = HashMap::new();
    for (d, i) in hit { by.entry(d).or_default().push(i); }
    *cx.lent_mut.borrow_mut() = by;
}
