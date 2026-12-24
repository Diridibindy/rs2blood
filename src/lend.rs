//! `&mut T` as a value. Blood has no reference to a field, so the value steps out into a one-item
//! vector for as long as Rust holds the reference and goes back after its last use.
use crate::cx::kw;
use crate::fx::{Dst, Fx, Ret, E, V};
use crate::pat::Test;
use crate::types::K;
use rustc_hir as hir;
use rustc_hir::def::Res;
use rustc_hir::{ExprKind, HirId, PatKind, StmtKind};
use rustc_middle::ty::{self, Ty};
use rustc_span::def_id::DefId;

/// `maybe`: the vector can be empty, and putting back twice is harmless.
pub struct Open { pub name: String, pub restore: String, pub binders: Vec<HirId>, pub maybe: bool }

/// A function that answers `&mut T` is two here: one takes the value out, one puts it back.
#[derive(Clone, Copy, PartialEq)]
pub enum Half { Take, Put }

/// Run-time choice between places: the selector's name, a put per place and index slots.
pub struct Choice { pub sel: String, pub puts: Vec<String>, pub slots: Vec<String>, pub name: String, pub bad: bool, pub inner: std::collections::HashSet<HirId> }

/// `(outer, T)` for `&mut T`, `Option<&mut T>` and `Result<&mut T, _>`.
pub fn mut_out<'tcx>(cx: &crate::cx::Cx<'tcx>, t: Ty<'tcx>) -> Option<(K, Ty<'tcx>)> {
    let inner = |t: Ty<'tcx>| match t.kind() { ty::Ref(_, u, m) if m.is_mut() && !matches!(u.kind(), ty::Slice(_) | ty::Str) => Some(u), _ => None };
    if let Some(u) = inner(t) { return Some((K::Other, u)); }
    let k = cx.kind(t);
    if let (K::Opt | K::Res, ty::Adt(_, a)) = (k, t.kind()) { return inner(a.types().nth(0)?).map(|u| (k, u)); }
    None
}

fn diverged(l: Option<&String>) -> bool {
    l.and_then(|l| l.lines().last()).is_some_and(|l| ["return", "break", "continue", "fail "].iter().any(|k| l.starts_with(k)))
}

fn mentions<'tcx>(ids: &[HirId], stmts: &'tcx [hir::Stmt<'tcx>], e: Option<E<'tcx>>) -> bool {
    struct C<'a>(&'a [HirId], bool);
    impl<'v> hir::intravisit::Visitor<'v> for C<'_> {
        fn visit_path(&mut self, p: &hir::Path<'v>, _: HirId) { if let Res::Local(id) = p.res { if self.0.contains(&id) { self.1 = true; } } }
    }
    if ids.is_empty() { return false; }
    let mut c = C(ids, false);
    for s in stmts { hir::intravisit::Visitor::visit_stmt(&mut c, s); }
    if let Some(e) = e { hir::intravisit::Visitor::visit_expr(&mut c, e); }
    c.1
}

/// The local a place starts from.
fn root<'tcx>(e: E<'tcx>) -> Option<HirId> {
    match e.kind {
        ExprKind::Path(hir::QPath::Resolved(_, p)) => if let Res::Local(id) = p.res { Some(id) } else { None },
        ExprKind::Field(x, _) | ExprKind::Index(x, ..) | ExprKind::Unary(hir::UnOp::Deref, x) | ExprKind::AddrOf(_, _, x) | ExprKind::DropTemps(x) => root(x),
        ExprKind::MethodCall(_, x, ..) => root(x),
        _ => None,
    }
}

/// An element named as a place, as the one-element slice that stands for `&mut` to it.
pub fn lent_item(v: V) -> V {
    if !v.place || !v.s.ends_with(']') || !matches!(v.seq, 1..=3) { return v; }
    if v.seq == 3 { return match v.s.strip_suffix("[0]") { Some(b) => V::atom(b), None => v }; }
    let i = crate::expr::open(&v.s);
    let (b, ix) = (&v.s[..i], &v.s[i + 1..v.s.len() - 1]);
    V::atom(if v.seq == 1 { format!("{b}.slice_mut({ix}, {ix} + 1)") } else { format!("rs.sub_mut(mut {b}, {ix}, {ix} + 1)") })
}

impl<'a, 'tcx> Fx<'a, 'tcx> {
    /// Whether a value of this type can keep a borrow alive.
    pub fn borrowy(&self, t: Ty<'tcx>) -> bool {
        t.walk().any(|x| match x.kind() { ty::GenericArgKind::Lifetime(_) => true, ty::GenericArgKind::Type(t) => matches!(t.kind(), ty::Ref(..) | ty::Dynamic(..) | ty::Closure(..)), _ => false })
    }

    /// The text that takes the value out of `p`, and whether `p` stays usable.
    pub fn taken(&mut self, p: &str, t: Ty<'tcx>, leave: bool) -> Option<String> {
        let t = if self.cx.kind(t) == K::Guard { match t.kind() { ty::Adt(_, a) => a.types().next().unwrap_or(t), _ => t } } else { t };
        if self.copy(t) { return Some(p.to_string()); }
        let inside = matches!(self.ret, Ret::Closure);
        if !leave && !inside && !p.contains(['[', '(']) && !p.starts_with("cx.") { return Some(format!("move {p}")); }
        let h = self.cx.hole(t, self.env)?;
        Some(format!("std.mem.replace(mut {p}, {h})"))
    }

    /// Opens a loan of `p: t`; the answer names the one-item vector.
    pub fn lend(&mut self, p: &str, t: Ty<'tcx>, as_dyn: Option<Ty<'tcx>>, e: E<'tcx>) -> Option<String> {
        self.lent = true;
        if self.lent_mark.as_ref().is_some_and(|m| m.0 == p) {
            let d = as_dyn.map(|d| (self.ty(d), self.cx.dyn_variant(t, self.env)));
            let m = self.lent_mark.as_mut().unwrap();
            if m.2.is_some() { return None; }
            m.2 = Some(d);
            return Some(m.1.clone());
        }
        let Some(x) = self.taken(p, t, false) else { let ts = self.ty(t); self.cx.gap(format!("reference to a place whose type has no empty value: {ts}"), e.span); return None; };
        let l = self.t("lent");
        let (ts, x, restore) = match as_dyn {
            None => (self.ty(t), x, if self.copy(t) { format!("{p} = {l}[0]") } else { format!("{p} = rs.back(move {l})") }),
            Some(d) => { let ds = self.ty(d); let v = self.cx.dyn_variant(t, self.env); (ds.clone(), format!("{ds}.{v}([{x}])"), format!("match rs.back(move {l}) {{\n.{v}(v) => {p} = rs.back(move v)\n_ => rt.panic<()>(\"payload\")\n}}")) }
        };
        self.emit(format!("let {l}: Vec<{ts}> = [{x}]"));
        self.opened(l.clone(), restore);
        Some(l)
    }

    pub fn opened(&mut self, name: String, restore: String) {
        self.restores.push(restore.clone());
        self.opens.push(Open { name, maybe: restore.starts_with("if "), restore, binders: vec![] });
    }

    /// Puts back what a failed test took, at the top of its `else`.
    pub fn undo(&mut self, n: usize) { let r: Vec<String> = self.opens[n..].iter().rev().filter(|o| o.maybe).map(|o| o.restore.clone()).collect(); self.lines.extend(r); }

    /// Tests `p` against the place `v: t` and lends the payload its bindings write through.
    pub fn payload(&mut self, p: &'tcx hir::Pat<'tcx>, v: &V, t: Ty<'tcx>) -> Option<Vec<String>> {
        let p = { let mut p = p; while let PatKind::Ref(q, ..) | PatKind::Deref(q) = p.kind { p = q; } p };
        if matches!(p.kind, PatKind::Wild | PatKind::Binding(..)) || !crate::pat::mutating(self, p) && !crate::pat::names_mut(self, p) { return Some(crate::pat::conds(self, p, v)); }
        let t = match t.kind() { ty::Ref(_, u, _) => u, _ => t };
        let (d, name, var, subs) = crate::pat::parts(self, p)?;
        let ty::Adt(adt, args) = t.kind() else { return None };
        let vd = crate::pat::variant(self, d);
        let tys: Vec<Ty<'tcx>> = vd.fields.iter().map(|f| self.cx.norm(f.ty(self.cx.tcx, args).skip_norm_wip(), self.env)).collect();
        if !var {
            let mut c = vec![];
            for ((f, s), ft) in vd.fields.iter().zip(&subs).zip(&tys) { if let Some(s) = s { c.extend(self.payload(s, &V::place(format!("{}.{}", v.post(), crate::cx::field(f.name.as_str()))), *ft)?); } }
            return Some(c);
        }
        let p = v.s.clone();
        let l = self.t("lent");
        let mut slim = false;
        if self.cx.kind(t) == K::Opt {
            let ts = self.ty(tys[0]);
            slim = is_slice(&ts);
            if slim { self.emit(format!("let {l}: Vec<{ts}> = rs.opt_sl(mut {p})")); } else {
                self.emit(format!("let {l}: Vec<{ts}> = rs.opt_vec(std.mem.replace(mut {p}, .None))"));
                self.opened(l.clone(), format!("if {l}.len() > 0 {{\n{p} = .Some(rs.pop(mut {l}))\n}}"));
            }
        } else {
            let h = self.cx.hole(t, self.env)?;
            let named = vd.ctor.is_none();
            let ns: Vec<String> = (0..tys.len()).map(|i| format!("x{i}")).collect();
            let ts: Vec<String> = tys.iter().map(|t| self.ty(*t)).collect();
            let fs: Vec<String> = vd.fields.iter().map(|f| crate::cx::field(f.name.as_str())).collect();
            let shape = |g: &dyn Fn(usize) -> String| if named { format!("{name} {{ {} }}", (0..tys.len()).map(|i| format!("{}: {}", fs[i], g(i))).collect::<Vec<_>>().join(", ")) } else { format!("{name}({})", (0..tys.len()).map(g).collect::<Vec<_>>().join(", ")) };
            let one = tys.len() == 1;
            let _ = adt;
            let mv = |i: usize, x: String| if self.cx.is_copy(tys[i], self.env) { x } else { format!("move {x}") };
            let (vt, vv) = if one { (ts[0].clone(), mv(0, "x0".into())) } else { (format!("({})", ts.join(", ")), format!("({})", ns.iter().enumerate().map(|(i, n)| mv(i, n.clone())).collect::<Vec<_>>().join(", "))) };
            let back = if one { shape(&|_| format!("rs.pop(mut {l})")) } else { shape(&|i| format!("y{i}")) };
            let take = format!("let {l}: Vec<{vt}> = if {p} is {} {{\nmatch std.mem.replace(mut {p}, {h}) {{\n{} => [{vv}]\n_ => rt.panic(\"payload\")\n}}\n}} else {{\n[]\n}}", if named { format!("{name} {{ .. }}") } else { shape(&|_| "_".into()) }, shape(&|i| ns[i].clone()));
            let put = if one { format!("{p} = {back}") } else { format!("let ({}) = rs.pop(mut {l})\n{p} = {back}", (0..tys.len()).map(|i| format!("y{i}")).collect::<Vec<_>>().join(", ")) };
            self.emit(take);
            self.opened(l.clone(), format!("if {l}.len() > 0 {{\n{put}\n}}"));
        }
        let mut c = vec![format!("{l}.len() > 0")];
        let many = tys.len() > 1;
        for (i, s) in subs.iter().enumerate() {
            let Some(s) = s else { continue };
            let mut at = V { seq: if many { 0 } else { 1 }, ..V::place(if many { format!("{l}[0].{i}") } else if slim { format!("{l}[0][0]") } else { format!("{l}[0]") }) };
            let mut ft = tys[i];
            // `as_deref_mut`, or a box behind the pattern.
            if self.cx.kind(ft) == K::Box && self.ty(ft).starts_with("Vec<") {
                let bound = match s.kind { PatKind::Binding(_, id, ..) => self.tr.node_type_opt(id).map(|t| self.cx.norm(t.peel_refs(), self.env)), _ => Some(self.cx.norm(self.tr.pat_ty(s).peel_refs(), self.env)) };
                if let (Some(b), ty::Adt(_, a)) = (bound, ft.kind()) { let u = a.types().nth(0).unwrap(); if self.cx.norm(u, self.env) == b { ft = u; at = V { seq: 1, ..V::place(format!("{}[0]", at.s)) }; } }
            }
            // Later parts are read only once the first tests hold.
            let n = self.lines.len();
            let more = self.payload(s, &at, ft)?;
            let ls = self.lines.split_off(n);
            for x in ls { if let Some((head, r)) = x.split_once(" = ").filter(|_| x.starts_with("let ")) { self.emit(format!("{head} = if {} {{\n{r}\n}} else {{\n[]\n}}", c[0])); } else { return None; } }
            c.extend(more);
        }
        Some(c)
    }

    /// Forgets a loan without putting the value back.
    pub fn forget(&mut self, i: usize) { let o = self.opens.remove(i); if let Some(j) = self.restores.iter().rposition(|r| *r == o.restore) { self.restores.remove(j); } }

    fn close(&mut self, i: usize) {
        let r = self.opens[i].restore.clone();
        self.forget(i);
        if !diverged(self.lines.last()) { self.emit(r); }
    }

    pub fn close_all(&mut self, n: usize) { while self.opens.len() > n { let i = self.opens.len() - 1; self.close(i); } }

    /// Ends the loans an expression opened when its value cannot hold them.
    pub fn close_into(&mut self, n: usize, v: V, t: Ty<'tcx>) -> V {
        if t.is_never() { while self.opens.len() > n { self.forget(self.opens.len() - 1); } return v; }
        if t.is_unit() || v.s.is_empty() || v.s == "()" {
            if !v.s.is_empty() && v.s != "()" { self.emit(v.s); }
            self.close_all(n);
            return V::atom("()");
        }
        let r = self.t("got");
        let ts = if v.p == 0 && !v.s.starts_with("try ") { format!(": {}", self.ty(t)) } else { String::new() };
        let mv = if v.place && !self.copy(t) { "move " } else { "" };
        self.emit(format!("let {r}{ts} = {mv}{}", v.s));
        self.close_all(n);
        if self.copy(t) { V::atom(r) } else { V::bin(format!("move {r}"), 5) }
    }

    /// After a statement: names the locals that hold its loans and ends the loans no later code needs.
    pub fn settle_stmt(&mut self, base: usize, before: usize, s: &'tcx hir::Stmt<'tcx>, rest: &'tcx [hir::Stmt<'tcx>], tail: Option<E<'tcx>>) {
        let mut bs = vec![];
        match s.kind {
            StmtKind::Let(l) => if self.borrowy(self.tr.pat_ty(l.pat)) { let mut b = vec![]; crate::pat::bindings(l.pat, &mut b); bs = b.into_iter().filter(|(id, _)| self.tr.node_type_opt(*id).is_some_and(|t| self.borrowy(t))).map(|x| x.0).collect(); if let Some(i) = l.init { for o in 0..self.opens.len() { if mentions(&self.opens[o].binders, &[], Some(i)) { self.opens[o].binders.extend(bs.iter().copied()); } } } },
            StmtKind::Semi(e) | StmtKind::Expr(e) => if let ExprKind::Assign(l, ..) = e.kind { bs.extend(root(l)); },
            _ => {}
        }
        for o in &mut self.opens[before..] { o.binders.extend(bs.iter().copied()); }
        let mut i = self.opens.len();
        while i > base { i -= 1; if !mentions(&self.opens[i].binders, rest, tail) { self.close(i); } }
    }

    /// After a block's last expression.
    pub fn settle_tail(&mut self, base: usize, e: E<'tcx>, dst: Dst) {
        if self.opens.len() <= base { return; }
        let e = Fx::unblock(e);
        let t = self.ety(e);
        if t.is_never() || diverged(self.lines.last()) { while self.opens.len() > base { self.forget(self.opens.len() - 1); } return; }
        let deep = matches!(e.kind, ExprKind::If(..) | ExprKind::Match(..) | ExprKind::Block(..) | ExprKind::Loop(..));
        let value = match dst { Dst::Unit => false, _ => !t.is_unit() && !self.cx.is_fmt_result(t) };
        if !value { return self.close_all(base); }
        // The arms returned by themselves.
        if dst == Dst::Ret && deep { while self.opens.len() > base { self.forget(self.opens.len() - 1); } return; }
        if self.borrowy(t) && matches!(t.kind(), ty::Ref(..)) { let r = self.cx.gap("borrow leaves the block of its loan", e.span); self.emit(format!("rt.todo<()>({})", crate::lit::str_lit(&r))); }
        let last = self.lines.pop().unwrap_or_default();
        let o = self.t("out");
        let (last, q) = match last.strip_suffix('?') { Some(l) => (l.to_string(), "?"), None => (last, "") };
        self.emit(if q.is_empty() { format!("let {o} = {last}") } else { format!("let {o} = (try {last})") });
        self.close_all(base);
        if q.is_empty() { self.emit(o); } else { self.emit(format!("match {o} {{\n.Ok(v) => v\n.Err(e) => fail e\n}}")); }
    }

    /// `e: &mut T` as a place and the type of what it names.
    pub fn mut_place(&mut self, e: E<'tcx>, typed: bool) -> (V, Ty<'tcx>) {
        let x = crate::pat::strip(self, e);
        let t = self.ety(x);
        let v = match crate::slot::place_v(self, x) { Some(v) => v, None => self.ex(x, typed) };
        let v = if v.place { let v = crate::pat::stable(self, v); V { s: crate::facts::writable(&v.s), ..v } } else { v };
        (v, if let ty::Ref(_, u, _) = t.kind() { u } else { t })
    }

    /// `e: &mut T` as a `[T]` of one item.
    pub fn mut_val(&mut self, e: E<'tcx>, u: Ty<'tcx>, typed: bool) -> String {
        if let (Some(_), ExprKind::If(..) | ExprKind::Match(..) | ExprKind::Block(..)) = (&self.choice, &Fx::unblock(e).kind) { return self.ex(e, typed).at(1); }
        let (v, t) = self.mut_place(e, typed);
        let wrap = if self.cx.dyn_trait(u).is_some() && !matches!(t.peel_refs().kind(), ty::Dynamic(..)) { if let (K::Box, true) = (self.cx.kind(t), matches!(t.kind(), ty::Adt(_, a) if a.types().next().is_some_and(|t| matches!(t.kind(), ty::Dynamic(..))))) { None } else { Some(u) } } else { None };
        if self.choice.is_some() { return self.choose(e, v, t); }
        if !v.place { return if wrap.is_some() { self.todo("mutable reference as dyn Trait", e).s } else { v.s }; }
        if wrap.is_none() {
            if v.seq == 3 { if let Some(b) = v.s.strip_suffix("[0]") { return b.to_string(); } }
            if v.seq != 0 && v.s.ends_with(']') {
                let i = crate::expr::open(&v.s);
                let (b, ix) = (&v.s[..i], &v.s[i + 1..v.s.len() - 1]);
                return if v.seq == 1 { format!("{b}.slice_mut({ix}, {ix} + 1)") } else { format!("rs.sub_mut(mut {b}, {ix}, {ix} + 1)") };
            }
        }
        // A value the function made itself has no other home.
        match self.lend(&v.s, t, wrap, e) { Some(l) => format!("{l}.slice_mut(0, 1)"), None => { let ts = self.ty(u); format!("rt.todo<Vec<{ts}>>(\"lent\")") } }
    }

    /// One arm of a run-time choice between places.
    fn choose(&mut self, e: E<'tcx>, v: V, t: Ty<'tcx>) -> String {
        let inner_root = root(e).is_some_and(|id| self.choice.as_ref().unwrap().inner.contains(&id));
        let bad = !v.place || inner_root || v.seq == 3 && v.s.contains("slot") ;
        let x = if bad { None } else { self.taken(&v.s, t, true) };
        let Some(x) = x else { self.choice.as_mut().unwrap().bad = true; return self.todo("mutable reference chosen at run time", e).s; };
        // Index temporaries of this arm move to names that outlive it.
        let mut p = v.s.clone();
        let toks: Vec<String> = p.split(|c: char| !c.is_alphanumeric() && c != '_').filter(|w| w.rfind("_t").is_some_and(|i| i > 0 && w[i + 2..].chars().all(|c| c.is_ascii_digit()))).map(|s| s.to_string()).collect();
        for w in toks {
            if !v.s.contains(&format!("[{w}]")) { self.choice.as_mut().unwrap().bad = true; return self.todo("mutable reference chosen at run time", e).s; }
            let n = self.t("ix");
            self.choice.as_mut().unwrap().slots.push(n.clone());
            self.emit(format!("{n} = {w}"));
            p = crate::facts::subst(&p, &w, &n);
        }
        let c = self.choice.as_mut().unwrap();
        let (k, sel) = (c.puts.len(), c.sel.clone());
        let l = c.name.clone();
        c.puts.push(if self.cx.is_copy(t, self.env) { format!("{p} = {l}[0]") } else { format!("{p} = rs.back(move {l})") });
        self.emit(format!("{sel} = {k}"));
        x
    }

    /// `let r = if c { &mut a } else { &mut b }`: the chosen value steps out, a selector says where from.
    pub fn chosen_place(&mut self, e: E<'tcx>, t: Ty<'tcx>) -> Option<V> {
        if self.choice.is_some() { return None; }
        let (l, sel) = (self.t("lent"), self.t("sel"));
        self.lent = true;
        let gaps = self.cx.gaps.borrow().len();
        let opens = self.opens.len();
        let mut inner = std::collections::HashSet::new();
        {
            struct B<'a>(&'a mut std::collections::HashSet<HirId>);
            impl<'v> hir::intravisit::Visitor<'v> for B<'_> {
                fn visit_pat(&mut self, p: &'v hir::Pat<'v>) {
                    if let PatKind::Binding(_, id, _, _) = p.kind { self.0.insert(id); }
                    hir::intravisit::walk_pat(self, p);
                }
            }
            hir::intravisit::Visitor::visit_expr(&mut B(&mut inner), e);
        }
        self.choice = Some(Choice { sel: sel.clone(), puts: vec![], slots: vec![], name: l.clone(), bad: false, inner });
        let b = self.body(|f| f.tail(e, Dst::Val));
        let c = self.choice.take().unwrap();
        if c.bad || self.opens.len() != opens || c.puts.is_empty() { self.cx.gaps.borrow_mut().truncate(gaps); return None; }
        for s in &c.slots { self.emit(format!("let {s}: u64 = 0")); }
        self.emit(format!("let {sel}: u64 = 0"));
        let ts = self.ty(t);
        self.emit(format!("let {l}: Vec<{ts}> = [{{\n{b}\n}}]"));
        let n = c.puts.len();
        let arms: Vec<String> = c.puts.iter().enumerate().map(|(i, p)| format!("{} => {p}", if i + 1 == n { "_".into() } else { i.to_string() })).collect();
        self.opened(l.clone(), if n == 1 { c.puts[0].clone() } else { format!("match {sel} {{\n{}\n}}", arms.join("\n")) });
        Some(V { seq: 1, ..V::place(format!("{l}[0]")) })
    }

    /// A call to a function of two halves. `Option` results answer the vector's name with `seq` 9.
    pub fn pair_call(&mut self, e: E<'tcx>, d: DefId, args: &[E<'tcx>]) -> V {
        self.lent = true;
        let sig = self.cx.sig(d);
        let method = self.cx.tcx.opt_associated_item(d).is_some_and(|a| a.is_method());
        let t = self.ety(e);
        let Some((k, u)) = mut_out(self.cx, t) else { return self.todo("mutable result of an unexpected type", e) };
        let recv = if method { Some(crate::slot::base(self, args[0])) } else { None };
        let (mut a1, mut a2) = (vec![], vec![]);
        for (i, a) in args.iter().enumerate().skip(method as usize) {
            let s = crate::call::arg_in(self, a, sig.inputs().get(i).copied(), Some(d));
            let plain = |s: &str| s.chars().all(|c| c.is_alphanumeric() || "_.\"".contains(c));
            if let Some(x) = s.strip_prefix("move ") { a1.push(format!("rs.own({x})")); a2.push(s.clone()); }
            else if s.starts_with("mut ") || plain(&s) || s.starts_with('"') || s.starts_with('.') || s.starts_with("{ ") { a1.push(s.clone()); a2.push(s); }
            else {
                let n = self.t("a");
                let pt = self.aty(a);
                let view = self.cx.param(sig.inputs()[i], Some(d), self.env).mode.is_empty() && !self.copy(pt.peel_refs());
                self.emit(if view { let ts = self.ty(pt.peel_refs()); format!("let {n}: view {} = {s}", ts.trim_start_matches("view ")) } else { format!("let {n} = {s}") });
                a1.push(n.clone()); a2.push(n);
            }
        }
        let l = self.t("lent");
        let gaps = self.cx.gaps.borrow().len();
        self.half = Some(("_take", a1, recv.clone()));
        let take = crate::call::ours(self, e, d);
        a2.push(if mut_out(self.cx, t).is_some_and(|x| x.0 == K::Opt) { format!("rs.pop(mut {l})") } else { format!("rs.back(move {l})") });
        self.half = Some(("_put", a2, recv));
        let put = crate::call::ours(self, e, d);
        self.half = None;
        let _ = gaps;
        let ts = self.ty(u);
        match k {
            K::Opt => {
                self.emit(format!("let {l}: Vec<{ts}> = rs.opt_vec({take})"));
                self.opened(l.clone(), format!("if {l}.len() > 0 {{\n{put}\n}}"));
                V { seq: 9, ..V::atom(l) }
            }
            K::Res => {
                self.opened(l.clone(), put);
                V { seq: 8, parts: vec![V::atom(take)], ..V::atom(l) }
            }
            _ => {
                self.emit(format!("let {l}: Vec<{ts}> = [{take}]"));
                self.opened(l.clone(), put);
                V { seq: 1, ..V::place(format!("{l}[0]")) }
            }
        }
    }

    /// A result of a function of two halves: the value goes out, or comes back.
    pub fn half_tail(&mut self, h: Half, e: E<'tcx>) {
        let e = Fx::unblock(e);
        let t = self.ety(e);
        if t.is_never() { return self.tail(e, Dst::Unit); }
        match e.kind { ExprKind::If(..) | ExprKind::Match(_, _, hir::MatchSource::Normal) | ExprKind::Block(..) => return self.tail(e, Dst::Ret), _ => {} }
        let none = |f: &mut Self| f.exit(0, if h == Half::Take { "return .None".into() } else { "return".into() });
        if let Some((k, x)) = self.res_ctor(e) {
            if k == "Ok" { return self.half_place(h, x, false); }
            if h == Half::Put { return self.exit(0, "return".into()); }
            let s = self.val(x, true);
            let r = self.t("out");
            self.emit(format!("let {r} = {s}"));
            return self.exit(0, format!("fail {r}"));
        }
        let k = self.cx.kind(t);
        if k != K::Opt { return if k == K::Res { let v = self.todo("mutable reference out of a Result", e); self.emit(format!("let _ = {}", v.s)); } else { self.half_place(h, e, false) }; }
        match e.kind {
            ExprKind::Call(_, [x]) if self.cx.callee(self.tr, e).is_none() => return self.half_place(h, x, true),
            ExprKind::Path(_) if t.kind() == t.kind() => { let v = self.ex(e, true); if v.s.ends_with(".None") { return none(self); } }
            _ => {}
        }
        if self.half_opt(h, e, &mut |f, v, t| f.half_leaf(h, v, t, true, e)) { return none(self); }
        let v = self.todo("mutable reference out of an Option", e);
        self.emit(format!("let _ = {}", v.s));
        none(self)
    }

    /// Runs `then` with the place inside `Option<&mut T>`, in the branch where there is one.
    fn half_opt(&mut self, h: Half, e: E<'tcx>, then: &mut dyn FnMut(&mut Self, V, Ty<'tcx>)) -> bool {
        let e = Fx::unblock(e);
        if crate::slot::slot_probe(self, e) {
            let Some((_, u)) = mut_out(self.cx, self.ety(e)) else { return false };
            let n = self.opens.len();
            let Some(sl) = crate::slot::slot(self, e) else { return false };
            let c = match &sl.test { Test::Bool(b) => b.clone(), Test::Some(x, i) => format!("{x} is .Some({i})") };
            let b = self.body(|f| { f.lines.extend(sl.pre); then(f, V { seq: sl.seq, ..V::place(sl.place) }, u) });
            self.emit(format!("if {c} {{\n{b}\n}}"));
            self.close_all(n);
            return true;
        }
        let ExprKind::MethodCall(_, r, args, _) = e.kind else { return false };
        let Some(d) = self.tr.type_dependent_def_id(e.hir_id) else { return false };
        match (self.cx.short(d).as_str(), args) {
            ("Option::as_mut" | "Option::as_deref_mut", []) => {
                let (v, t) = self.mut_place(r, true);
                let ty::Adt(_, a) = t.kind() else { return false };
                let u = a.types().nth(0).unwrap();
                if !v.place { return false; }
                // The payload leaves the option empty and refills it.
                let (l, p) = (self.t("lent"), v.s);
                let ts = self.ty(u);
                let slim = is_slice(&ts);
                self.emit(if slim { format!("let {l}: Vec<{ts}> = rs.opt_sl(mut {p})") } else { format!("let {l}: Vec<{ts}> = rs.opt_vec(std.mem.replace(mut {p}, .None))") });
                let n = self.opens.len();
                if !slim { self.opened(l.clone(), format!("if {l}.len() > 0 {{\n{p} = .Some(rs.pop(mut {l}))\n}}")); }
                let boxed = self.cx.kind(u) == K::Box && self.ty(u).starts_with("Vec<") && self.cx.short(d).ends_with("deref_mut");
                let (place, u) = if boxed { let ty::Adt(_, a) = u.kind() else { return false }; (format!("{l}[0][0]"), a.types().nth(0).unwrap()) } else { (format!("{l}[0]{}", if slim { "[0]" } else { "" }), u) };
                let _ = h;
                let b = self.body(|f| then(f, V { seq: 1, ..V::place(place) }, u));
                self.emit(format!("if {l}.len() > 0 {{\n{b}\n}}"));
                self.close_all(n);
                true
            }
            ("Option::map" | "Option::and_then", [c]) => {
                let ExprKind::Closure(c) = Fx::unblock(c).kind else { return false };
                let map = self.cx.short(d) == "Option::map";
                let body = self.cx.tcx.hir_body(c.body);
                self.half_opt(h, r, &mut |f, v, _| {
                    crate::pat::conds(f, body.params[0].pat, &v);
                    if map { f.half_place(h, body.value, true); } else { f.half_tail(h, body.value); }
                })
            }
            _ => false,
        }
    }

    fn half_place(&mut self, h: Half, e: E<'tcx>, some: bool) {
        let x = Fx::unblock(e);
        if let ExprKind::Block(b, None) = x.kind { if let Some(t) = b.expr { for s in b.stmts { self.stmt_pub(s); } return self.half_place(h, t, some); } }
        if let ExprKind::If(c, a, Some(b)) = x.kind {
            let n = self.opens.len();
            let c = self.cond(c);
            let (a, b) = (self.body(|f| f.half_place(h, a, some)), self.body(|f| f.half_place(h, b, some)));
            self.emit(format!("if {c} {{\n{a}\n}} else {{\n{b}\n}}"));
            while self.opens.len() > n { self.forget(self.opens.len() - 1); }
            return;
        }
        let want = self.aty(e);
        let (v, t) = self.mut_place(e, true);
        if let ty::Ref(_, u, _) = want.kind() { if matches!(u.kind(), ty::Dynamic(..)) && !matches!(t.kind(), ty::Dynamic(..)) && self.cx.kind(t) != K::Box { let v = self.todo("mutable reference as dyn Trait", e); self.emit(format!("let _ = {}", v.s)); return self.exit(0, "return rt.panic(\"dyn\")".into()); } }
        self.half_leaf(h, v, t, some, e)
    }

    fn half_leaf(&mut self, h: Half, v: V, t: Ty<'tcx>, some: bool, e: E<'tcx>) {
        // `[T]` answered by another function.
        let p = if v.place { v.s } else { let n = self.t("slot"); self.emit(format!("let {n} = {}", v.s)); format!("{n}[0]") };
        let whole = self.opens.iter().position(|o| p == format!("{}[0]", o.name));
        if h == Half::Put { self.emit(format!("{p} = {}put_v", if self.copy(t) { "" } else { "move " })); return self.exit(0, "return".into()); }
        let x = match whole {
            Some(i) => { let n = self.opens[i].name.clone(); self.forget(i); format!("rs.back(move {n})") }
            None => match self.taken(&p, t, true) { Some(x) => x, None => { let ts = self.ty(t); self.cx.gap(format!("reference to a place whose type has no empty value: {ts}"), e.span); let r = "rt.panic(\"no empty value\")".to_string(); r } },
        };
        let o = self.t("out");
        let ts = self.ty(t);
        self.emit(format!("let {o}: {ts} = {x}"));
        self.exit(0, if some { format!("return .Some(move {o})") } else if self.copy(t) { format!("return {o}") } else { format!("return move {o}") });
    }
}

impl<'tcx> crate::cx::Cx<'tcx> {
    /// Parameters `&'a mut T` whose borrow the result (or the receiver) keeps: they arrive as `[T]`.
    pub fn kept(&self, d: DefId) -> Vec<bool> {
        let tcx = self.tcx;
        if !matches!(tcx.def_kind(d), hir::def::DefKind::Fn | hir::def::DefKind::AssocFn) || !self.ours(d) { return vec![]; }
        let d = tcx.trait_item_of(d).unwrap_or(d);
        let (ns, _) = self.raw_name(d);
        if self.adopted.contains_key(&ns) { return vec![]; }
        let sig = tcx.fn_sig(d).instantiate_identity().skip_norm_wip().skip_binder();
        let method = tcx.opt_associated_item(d).is_some_and(|a| a.is_method());
        let holds = |t: Ty<'tcx>, r: ty::Region<'tcx>| t.walk().any(|x| matches!(x.kind(), ty::GenericArgKind::Type(t) if match t.kind() { ty::Adt(_, a) => a.regions().any(|x| x == r), ty::Dynamic(_, x) => x == r, _ => false }));
        sig.inputs().iter().enumerate().map(|(i, t)| {
            let ty::Ref(r, u, m) = t.kind() else { return false };
            if !m.is_mut() || matches!(u.kind(), ty::Slice(_) | ty::Str) || i == 0 && method { return false; }
            if self.fn_like_pub(u, Some(d)) { return false; }
            holds(sig.output(), r) || sig.inputs().iter().enumerate().any(|(j, x)| j != i && matches!(x.kind(), ty::Ref(_, y, m) if m.is_mut() && holds(y, r)))
        }).collect()
    }

    /// An empty value to leave behind while the real one is out.
    pub fn hole(&self, t: Ty<'tcx>, env: ty::TypingEnv<'tcx>) -> Option<String> {
        let t = self.norm(t, env);
        let arg = |i: usize| match t.kind() { ty::Adt(_, a) => a.types().nth(i), _ => None };
        Some(match t.kind() {
            ty::Bool => "false".into(), ty::Int(_) | ty::Uint(_) | ty::Char => "0".into(), ty::Float(_) => "0.0".into(),
            ty::Tuple(ts) => format!("({})", ts.iter().map(|t| self.hole(t, env)).collect::<Option<Vec<_>>>()?.join(", ")),
            ty::Array(x, n) => { let n = n.try_to_target_usize(self.tcx)?; let h = self.hole(x, env)?; if n == 0 { "[]".into() } else if self.is_copy(x, env) { format!("[{h}; {n}]") } else if n <= 32 { format!("[{}]", vec![h; n as usize].join(", ")) } else { return None } }
            ty::Ref(_, u, m) => if m.is_mut() || matches!(u.kind(), ty::Slice(_)) { "[]".into() } else if self.kind(u) == K::Str { "\"\"".into() } else { return None },
            ty::Dynamic(..) if self.dyn_trait(t).is_some() => format!("{}.Gone", self.ty(t, env)),
            ty::Adt(a, _) => match self.kind(t) {
                K::Str => "\"\"".into(), K::Vec | K::Slice | K::Once => "[]".into(), K::Opt => ".None".into(), K::Map => "Map.new()".into(), K::Set => "Set.new()".into(),
                K::Deque => "std.VecDeque.new()".into(), K::BMap => "std.BTreeMap.new()".into(), K::BSet => "std.BTreeSet.new()".into(), K::Heap => "rs.Heap.new()".into(),
                K::Box => { let x = arg(0)?; if matches!(x.kind(), ty::Dynamic(..)) { return self.hole(x, env); } "[]".into() }
                K::Rc | K::Weak => "rt.Handle.dangling()".into(),
                K::Cell | K::Lock => return self.hole(arg(0)?, env),
                K::Nanos => "0".into(), K::Atomic => if self.ty(t, env) == "bool" { "false".into() } else { "0".into() }, K::Phantom => "()".into(), K::Ordering => "Ordering.Eq".into(),
                K::Other if self.ours(a.did()) => {
                    let (ns, n) = self.name(a.did());
                    if n.contains("InternalBitFlags") { return Some("0".into()); }
                    if self.adopted.get(&ns).is_some_and(|m| m.contains_key(&format!("{n}.hole"))) { return Some(format!("{}.hole()", self.qual(a.did()))); }
                    if self.absent(a.did()) || self.adopted.contains_key(&ns) || self.hand.get(&ns).is_some_and(|h| h.contains_key(&n)) || !self.generics(a.did()).is_empty() { return None; }
                    self.holes.borrow_mut().insert(format!("{ns}.{n}"));
                    format!("{}.hole()", self.qual(a.did()))
                }
                _ if matches!(self.tcx.crate_name(a.did().krate).as_str(), "glam") => { let n = self.ty(t, env); if n == "rt.Opaque" { return None; } format!("{n}.hole()") }
                _ => return None,
            },
            _ => return None,
        })
    }

    /// `fn T.hole() -> T` for one of this crate's types.
    pub fn hole_fn(&self, d: DefId) -> Option<String> {
        let a = self.tcx.adt_def(d);
        let env = ty::TypingEnv::non_body_analysis(self.tcx, d);
        let args = ty::GenericArgs::identity_for_item(self.tcx, d);
        let n = self.name(d).1;
        let one = |v: &ty::VariantDef| -> Option<Vec<(String, String)>> { v.fields.iter().filter(|f| self.kind(self.norm(f.ty(self.tcx, args).skip_norm_wip(), env)) != K::Phantom).map(|f| Some((crate::cx::field(f.name.as_str()), self.hole(f.ty(self.tcx, args).skip_norm_wip(), env)?))).collect() };
        let body = if a.is_struct() {
            let fs = one(a.non_enum_variant())?;
            if fs.is_empty() { format!("{n} {{}}") } else { format!("{n} {{\n{},\n}}", fs.iter().map(|(a, b)| format!("{a}: {b}")).collect::<Vec<_>>().join(",\n")) }
        } else {
            let mut vs: Vec<&ty::VariantDef> = a.variants().iter().collect();
            vs.sort_by_key(|v| v.fields.len());
            let (v, fs) = vs.into_iter().find_map(|v| Some((v, one(v)?)))?;
            let q = format!("{n}.{}", kw(v.name.as_str()));
            if fs.is_empty() { q } else if v.ctor.is_some() { format!("{q}({})", fs.iter().map(|f| f.1.clone()).collect::<Vec<_>>().join(", ")) } else { format!("{q} {{ {} }}", fs.iter().map(|(a, b)| format!("{a}: {b}")).collect::<Vec<_>>().join(", ")) }
        };
        Some(format!("fn {n}.hole() -> {n} {{\n{body}\n}}"))
    }
}

/// The local pattern names a parameter by.
pub fn simple(p: &hir::Pat<'_>) -> Option<HirId> { if let PatKind::Binding(_, id, _, None) = p.kind { Some(id) } else { None } }

/// `[T]`, not `[T; n]`.
pub fn is_slice(ts: &str) -> bool { ts.starts_with('[') && ts.ends_with(']') && !ts.contains("; ") }
