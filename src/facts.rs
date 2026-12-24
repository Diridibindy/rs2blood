//! What callers must know about a function beyond its signature: accessors that are only a name for
//! a place are pasted at the call, and `&mut self -> &mut Self` answers its receiver.
use crate::cx::Cx;
use crate::fx::{Fx, Ret, V};
use crate::types::K;
use rustc_hir as hir;
use rustc_hir::def::{DefKind, Res};
use rustc_hir::{ExprKind, PatKind};
use rustc_middle::ty::{self, Ty};
use rustc_span::def_id::DefId;

#[derive(Clone, Debug, PartialEq)]
pub enum Fact {
    None,
    /// Answers its own receiver.
    Me,
    /// The place the result names, with `__p0`, `__p1` for the arguments, and statements that
    /// must run first (they become the function's body).
    Place { tpl: String, pre: Vec<String> },
    /// Answers `&mut`: called as `_take` and `_put`.
    Pair,
}

impl<'tcx> Cx<'tcx> {
    pub fn fact(&self, d: DefId) -> Fact {
        if !self.ours(d) || !matches!(self.tcx.def_kind(d), DefKind::Fn | DefKind::AssocFn) { return Fact::None; }
        let (ns, n) = self.name(d);
        if self.adopted.contains_key(&ns) { return Fact::None; }
        let key = format!("{ns}.{n}");
        if let Some(f) = self.facts.borrow().get(&key) { return f.clone(); }
        if !d.is_local() { return Fact::None; }
        self.facts.borrow_mut().insert(key.clone(), Fact::None);
        let f = self.compute(d);
        self.facts.borrow_mut().insert(key, f.clone());
        f
    }

    fn compute(&self, d: DefId) -> Fact {
        let tcx = self.tcx;
        let sig = self.sig(d);
        let env = ty::TypingEnv::non_body_analysis(tcx, d);
        let out = self.norm(sig.output(), env);
        let muts = crate::lend::mut_out(self, out).is_some();
        // A trait's method is the same everywhere.
        let of = tcx.trait_of_assoc(d).or_else(|| tcx.trait_item_of(d).and_then(|t| tcx.trait_of_assoc(t)));
        if of.is_some_and(|t| self.ours(t)) { return if muts && !self.adopted.contains_key(&self.name(of.unwrap()).0) { Fact::Pair } else { Fact::None }; }
        if of.is_some() && !muts { return Fact::None; }
        let id = d.expect_local();
        let Some(body) = tcx.hir_maybe_body_owned_by(id) else { return Fact::None; };
        let method = tcx.opt_associated_item(d).is_some_and(|a| a.is_method());
        let me: Option<Ty<'tcx>> = sig.inputs().first().filter(|_| method).map(|t| self.norm(*t, env));
        if let (ty::Ref(_, a, m), Some(ty::Ref(_, b, n))) = (out.kind(), me.map(|t| t.kind())) {
            if m.is_mut() && n.is_mut() && a == b && self.all_self(id, body) { return Fact::Me; }
        }
        let wanted = match out.kind() {
            _ if muts => true,
            ty::Ref(_, u, m) => m.is_mut() && !matches!(u.kind(), ty::Slice(_) | ty::Str) || !m.is_mut() && sig.inputs().is_empty() && self.kind(u) != K::Str,
            _ => self.kind(out) == K::Guard,
        };
        if !wanted { return Fact::None; }
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| self.place_of(d, body)));
        if let Some(f) = r.ok().flatten() { return f; }
        if muts && effects(self, tcx.typeck(id), body.value) { return Fact::None; }
        if muts && (of.is_some() || self.lends(d, body, out)) { Fact::Pair } else { Fact::None }
    }

    /// Whether the body answers a place that has no `[T]` of its own.
    fn lends(&self, d: DefId, body: &'tcx hir::Body<'tcx>, out: Ty<'tcx>) -> bool {
        let saved = (self.gaps.borrow().len(), self.wants.borrow().clone(), std::mem::take(&mut *self.cur_ns.borrow_mut()), self.owner.replace(Some(d)));
        let hs = self.holes.borrow().clone();
        let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let mut f = Fx::new(self, d.expect_local());
            f.mutated = crate::items::mutated(&f, body);
            f.ret_ty = out;
            f.ret = if self.fails_of(out).is_some() { Ret::Fails(self.fails_of(out).unwrap().1) } else { Ret::Plain };
            for (i, p) in body.params.iter().enumerate() { if let Some(id) = crate::lend::simple(p.pat) { f.bind(id, V::place(format!("__p{i}"))) } }
            f.tail(body.value, crate::fx::Dst::Ret);
            f.lent
        }));
        self.gaps.borrow_mut().truncate(saved.0);
        *self.wants.borrow_mut() = saved.1;
        *self.cur_ns.borrow_mut() = saved.2;
        self.owner.set(saved.3);
        *self.holes.borrow_mut() = hs;
        r.unwrap_or(false)
    }

    fn place_of(&self, d: DefId, body: &'tcx hir::Body<'tcx>) -> Option<Fact> {
        let saved = (self.gaps.borrow().len(), self.wants.borrow().clone(), std::mem::take(&mut *self.cur_ns.borrow_mut()), self.owner.replace(Some(d)));
        let mut f = Fx::new(self, d.expect_local());
        f.mutated = crate::items::mutated(&f, body);
        let mut ok = true;
        for (i, p) in body.params.iter().enumerate() {
            match p.pat.kind { PatKind::Binding(_, id, _, None) => f.bind(id, V::place(format!("__p{i}"))), PatKind::Wild => {} _ => ok = false }
        }
        let v = if ok { crate::call::value(&mut f, body.value) } else { V::default() };
        let clean = self.gaps.borrow().len() == saved.0 && !f.lent;
        self.gaps.borrow_mut().truncate(saved.0);
        *self.wants.borrow_mut() = saved.1;
        *self.cur_ns.borrow_mut() = saved.2;
        self.owner.set(saved.3);
        let mut s = v.s.trim_start_matches("move ").to_string();
        if let Some(b) = s.strip_suffix(".view_of_mut()") { s = b.to_string(); }
        if !clean || !(v.place || v.s.starts_with("move ")) || !(s.starts_with("__p") || s.starts_with("cx.")) || temp(&s) && s.contains('[') || s.contains(['\n', '{']) { return None; }
        if !f.lines.is_empty() && f.lines.iter().any(|l| l.starts_with("let ") || l.contains("return")) { return None; }
        Some(Fact::Place { tpl: s, pre: f.lines })
    }

    /// Every value the function returns is `self`, or a chain of such calls on `self`.
    fn all_self(&self, id: rustc_span::def_id::LocalDefId, body: &'tcx hir::Body<'tcx>) -> bool {
        let PatKind::Binding(_, me, _, None) = body.params[0].pat.kind else { return false };
        struct S<'b, 'tcx> { cx: &'b Cx<'tcx>, tr: &'tcx ty::TypeckResults<'tcx>, me: hir::HirId, ok: bool }
        impl<'tcx> S<'_, 'tcx> {
            fn is_me(&self, e: &'tcx hir::Expr<'tcx>) -> bool {
                match Fx::unblock(e).kind {
                    ExprKind::Path(ref q) => matches!(self.tr.qpath_res(q, Fx::unblock(e).hir_id), Res::Local(x) if x == self.me),
                    ExprKind::AddrOf(_, _, x) | ExprKind::Unary(hir::UnOp::Deref, x) => self.is_me(x),
                    ExprKind::MethodCall(_, r, _, _) => self.is_me(r) && self.tr.type_dependent_def_id(Fx::unblock(e).hir_id).is_some_and(|d| self.cx.fact(d) == Fact::Me),
                    ExprKind::Block(b, None) => b.expr.is_some_and(|x| self.is_me(x)),
                    ExprKind::If(_, a, Some(b)) => self.is_me(a) && self.is_me(b),
                    ExprKind::Match(_, arms, _) => arms.iter().all(|a| self.is_me(a.body)),
                    ExprKind::Ret(_) => true,
                    _ => false,
                }
            }
        }
        impl<'tcx> hir::intravisit::Visitor<'tcx> for S<'_, 'tcx> {
            fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
                if let ExprKind::Ret(Some(x)) = e.kind { if !self.is_me(x) { self.ok = false; } }
                if let ExprKind::Closure(_) = e.kind { return; }
                hir::intravisit::walk_expr(self, e);
            }
        }
        let mut s = S { cx: self, tr: self.tcx.typeck(id), me, ok: true };
        hir::intravisit::Visitor::visit_expr(&mut s, body.value);
        s.ok && s.is_me(body.value)
    }

    /// The arena in `cx` behind `Rc<T>` or `Rc<RefCell<T>>`.
    pub fn arena(&self, t: Ty<'tcx>, env: ty::TypingEnv<'tcx>) -> String {
        let ty::Adt(_, a) = t.peel_refs().kind() else { return "rc_unknown".into() };
        self.arena_of(self.shared_ty(a.types().nth(0).unwrap()), env)
    }

    /// Whether `fn T.m(me, mut cx, ..)` also exists as `T.m_h(h, mut cx, ..)`: `me` cannot be a view into `cx` there.
    pub fn by_handle(&self, d: DefId) -> bool {
        if self.held.is_empty() || !self.needs_cx.borrow().contains(&d) || self.tcx.inherent_impl_of_assoc(d).is_none() || !self.tcx.associated_item(d).is_method() || self.by_hand(d).is_some() || !self.generics(d).is_empty() { return false; }
        if crate::lend::mut_out(self, self.sig(d).output()).is_some() || self.fact(d) != Fact::None { return false; }
        let sig = self.sig(d);
        let ty::Ref(_, u, m) = sig.inputs()[0].kind() else { return false };
        let ty::Adt(a, g) = u.kind() else { return false };
        if m.is_mut() || !self.ours(a.did()) || g.types().next().is_some() { return false; }
        let (ns, n) = self.name(a.did());
        self.held.contains(&format!("{ns}.{n}"))
    }

    pub fn arena_of(&self, u: Ty<'tcx>, env: ty::TypingEnv<'tcx>) -> String {
        let ns = std::mem::take(&mut *self.cur_ns.borrow_mut());
        let s = self.ty(u, env);
        *self.cur_ns.borrow_mut() = ns;
        let named = s.starts_with("fns.");
        let mut n = String::from("rc_");
        // Crates named by a `prefix*` pattern leave the prefix out.
        let s2 = self.workspace_crates.iter().filter_map(|p| p.strip_suffix('*')).find_map(|p| s.strip_prefix(p)).unwrap_or(&s);
        for c in s2.chars() { if c.is_alphanumeric() { n.push(c) } else if !n.ends_with('_') { n.push('_') } }
        let n = crate::cx::cap_ident(n.trim_end_matches('_'));
        // Closures and type parameters have no arena of their own.
        let open = u.walk().any(|a| a.as_type().is_some_and(|t| matches!(t.kind(), ty::Param(_) | ty::FnPtr(..)) || matches!(t.kind(), ty::Dynamic(p, _) if p.principal_def_id().is_none_or(|d| !self.ours(d)))));
        let s = if open && !named { "rt.Opaque".to_string() } else { s };
        self.arenas.borrow_mut().insert(n.clone(), s);
        n
    }

    pub fn shared_ty(&self, u: Ty<'tcx>) -> Ty<'tcx> {
        if matches!(self.kind(u), K::Cell | K::Lock) { if let ty::Adt(_, a) = u.kind() { return a.types().nth(0).unwrap(); } }
        u
    }

    pub fn abs<T>(&self, f: impl FnOnce() -> T) -> T {
        let ns = std::mem::take(&mut *self.cur_ns.borrow_mut());
        let r = f();
        *self.cur_ns.borrow_mut() = ns;
        r
    }

    /// The trait of `dyn Trait` when it is one of ours.
    pub fn dyn_trait(&self, t: Ty<'tcx>) -> Option<DefId> { if let ty::Dynamic(p, _) = t.kind() { p.principal_def_id().filter(|d| self.ours(*d)) } else { None } }

    /// The variant that holds `t` in a `<Trait>Dyn` enum.
    pub fn dyn_variant(&self, t: Ty<'tcx>, env: ty::TypingEnv<'tcx>) -> String {
        let s = self.abs(|| self.ty(t, env));
        // Known once the function has an instance.
        if let ty::Param(p) = t.kind() { return format!("CAST_{}", p.name); }
        variant_of(&s)
    }
}

pub fn variant_of(s: &str) -> String {
    let mut o = String::new();
    for w in s.split(|c: char| "<>, []();->:".contains(c)).filter(|w| !w.is_empty()) {
        let mut segs: Vec<&str> = w.split('.').collect();
        let last = segs.pop().unwrap();
        if let Some(prev) = segs.pop() {
            let prev = prev.trim_start_matches('_');
            if !segs.is_empty() && !prev.is_empty() && prev.replace('_', "").to_lowercase() != last.replace('_', "").to_lowercase() {
                o.push_str(&prev[..1].to_uppercase());
                o.push_str(&prev[1..]);
                o.push('_');
            }
        }
        let last = last.trim_start_matches('_');
        if !last.is_empty() {
            o.push_str(&last[..1].to_uppercase());
            o.push_str(&last[1..]);
        }
    }
    crate::cx::cap_ident(&o)
}

/// Whether running the body twice could differ from running it once.
pub fn effects<'tcx>(cx: &Cx<'tcx>, tr: &'tcx ty::TypeckResults<'tcx>, e: crate::fx::E<'tcx>) -> bool {
    struct S<'b, 'tcx> { cx: &'b Cx<'tcx>, tr: &'tcx ty::TypeckResults<'tcx>, hit: bool }
    impl<'tcx> hir::intravisit::Visitor<'tcx> for S<'_, 'tcx> {
        fn visit_expr(&mut self, e: crate::fx::E<'tcx>) {
            match e.kind {
                ExprKind::Assign(..) | ExprKind::AssignOp(..) => self.hit = true,
                ExprKind::MethodCall(..) | ExprKind::Call(..) => if let Some(d) = self.cx.callee(self.tr, e) {
                    if self.cx.ours(d) { if self.cx.sig(d).inputs().iter().any(|t| t.ref_mutability().is_some_and(|m| m.is_mut())) && self.cx.fact(d) == Fact::None && crate::lend::mut_out(self.cx, self.cx.sig(d).output()).is_none() { self.hit = true; } }
                    else { let k = self.cx.short(d); let m = k.rsplit("::").next().unwrap(); if matches!(m, "push" | "insert" | "remove" | "push_back" | "push_front" | "pop" | "extend" | "clear" | "take" | "replace" | "retain" | "truncate" | "swap" | "drain") && !k.starts_with("Iterator::") { self.hit = true; } }
                },
                _ => {}
            }
            hir::intravisit::walk_expr(self, e);
        }
    }
    let mut s = S { cx, tr, hit: false };
    hir::intravisit::Visitor::visit_expr(&mut s, e);
    s.hit
}

/// Whether a place mentions one of the translator's own locals.
fn temp(s: &str) -> bool { s.split(|c: char| !c.is_alphanumeric() && c != '_').any(|w| w.rfind("_t").is_some_and(|i| w[i + 2..].chars().all(|c| c.is_ascii_digit()))) }

/// `cx.rc_x.at(h)` as a place that can be written through.
pub fn writable(s: &str) -> String {
    if !s.starts_with("cx.rc_") { return s.to_string(); }
    let Some(i) = s.find(".at(") else { return s.to_string() };
    let (arena, rest) = (&s[..i], &s[i + 4..]);
    if arena[3..].contains(['.', '[']) { return s.to_string(); }
    let mut d = 1;
    for (j, c) in rest.char_indices() {
        match c { '(' => d += 1, ')' => { d -= 1; if d == 0 { return format!("{arena}.v[{arena}.ix({})][0]{}", &rest[..j], &rest[j + 1..]); } } _ => {} }
    }
    s.to_string()
}

/// `(arena, handle)` when `s` is exactly one shared value.
pub fn handle_of(s: &str) -> Option<(String, String)> {
    let i = s.find(".v[")?;
    let a = &s[..i];
    let h = s[i..].strip_prefix(&format!(".v[{a}.ix("))?.strip_suffix(")][0]")?;
    a.starts_with("cx.rc_").then(|| (a.to_string(), h.to_string()))
}

/// Replaces whole-word `from` in `s`.
pub fn subst(s: &str, from: &str, to: &str) -> String {
    let b = s.as_bytes();
    let w = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
    let mut o = String::new();
    let mut i = 0;
    while let Some(j) = s[i..].find(from) {
        let (a, z) = (i + j, i + j + from.len());
        let whole = (a == 0 || !w(b[a - 1])) && (z >= b.len() || !w(b[z]));
        o.push_str(&s[i..a]);
        o.push_str(if whole { to } else { from });
        i = z;
    }
    o.push_str(&s[i..]);
    o
}

/// The pasted form of a call to an accessor or a self-returning method, if it is one.
pub fn call<'tcx>(f: &mut Fx<'_, 'tcx>, e: crate::fx::E<'tcx>, d: DefId) -> Option<V> {
    let fact = f.cx.fact(d);
    if fact == Fact::None { return None; }
    let args: Vec<crate::fx::E<'tcx>> = match e.kind { ExprKind::MethodCall(_, r, a, _) => std::iter::once(r).chain(a.iter()).collect(), ExprKind::Call(_, a) => a.iter().collect(), _ => return None };
    match fact {
        Fact::Me => {
            let p = crate::slot::base(f, args[0]);
            f.recv_over = Some(p.clone());
            let s = crate::call::ours(f, e, d);
            f.recv_over = None;
            f.emit(s);
            Some(V::place(p))
        }
        Fact::Place { mut tpl, pre } => {
            if !pre.is_empty() { let s = crate::call::ours(f, e, d); f.emit(s); }
            let sig = f.cx.sig(d);
            for (i, a) in args.iter().enumerate() {
                let key = format!("__p{i}");
                if !crate::stdmap::uses(&tpl, &key) { continue; }
                let by_ref = sig.inputs()[i].is_ref();
                let s = if by_ref { crate::slot::base(f, a) } else { let s = crate::call::arg(f, a, Some(sig.inputs()[i]), Some(d)); if s.chars().all(|c| c.is_alphanumeric() || c == '_') { s } else { let n = f.t("at"); f.emit(format!("let {n} = {s}")); n } };
                tpl = subst(&tpl, &key, &s);
            }
            if !f.cx.generics(d).is_empty() {
                if let Some(rest) = tpl.strip_prefix("cx.rc_") {
                    if let Some((ar, tail)) = rest.split_once(".at(") {
                        if f.cx.arenas.borrow().get(&format!("rc_{ar}")).is_some_and(|t| t == "rt.Opaque") {
                            let rt = f.ety(e);
                            let inner = match f.cx.kind(rt) {
                                K::Guard => match rt.kind() { ty::Adt(_, a) => a.types().last().unwrap_or(rt), _ => rt },
                                _ => rt.peel_refs(),
                            };
                            let concrete = f.cx.arena_of(f.cx.shared_ty(inner), f.env);
                            tpl = format!("cx.{concrete}.at({tail}");
                        }
                    }
                }
            }
            Some(V::place(tpl))
        }
        Fact::Pair => Some(f.pair_call(e, d, &args)),
        Fact::None => None,
    }
}

pub fn is_ret_me(r: &Ret<'_>) -> bool { matches!(r, Ret::Me) }

pub fn to_line(k: &str, f: &Fact) -> Option<String> {
    match f { Fact::None => None, Fact::Pair => Some(format!("pair\t{k}\n")), Fact::Me => Some(format!("me\t{k}\n")), Fact::Place { tpl, pre } => Some(format!("place\t{k}\t{tpl}\t{}\n", pre.join("\u{1}").replace('\n', "\u{2}"))) }
}
pub fn from_line(l: &[String]) -> Option<(String, Fact)> {
    match l.first()?.as_str() { "me" => Some((l.get(1)?.clone(), Fact::Me)), "pair" => Some((l.get(1)?.clone(), Fact::Pair)), "place" => Some((l.get(1)?.clone(), Fact::Place { tpl: l.get(2)?.clone(), pre: l.get(3).filter(|s| !s.is_empty()).map(|s| s.split('\u{1}').map(|x| x.replace('\u{2}', "\n")).collect()).unwrap_or_default() })), _ => None }
}
