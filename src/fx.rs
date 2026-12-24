//! Function-body translation: shared state, blocks, statements and control flow.
use crate::cx::{kw, Cx};
use crate::types::K;
use rustc_hir as hir;
use rustc_hir::{ExprKind, HirId, PatKind, StmtKind};
use rustc_middle::ty::{self, Ty, TypeVisitableExt, TypeckResults};
use rustc_span::def_id::{DefId, LocalDefId};
use std::collections::{HashMap, HashSet};

pub type E<'tcx> = &'tcx hir::Expr<'tcx>;

/// A translated expression.
#[derive(Clone, Debug, Default)]
pub struct V {
    pub s: String,
    /// Binding strength: 100 postfix, 90 prefix, 12..1 binary, 0 needs parentheses anywhere.
    pub p: u8,
    /// Its Blood type is `view T`, so `.clone()` would copy the borrow.
    pub view: bool,
    /// Names storage that outlives the expression.
    pub place: bool,
    /// Components of a tuple that was never built.
    pub parts: Vec<V>,
    /// What a place ending in an index indexes: 1 a `Vec`, 2 a slice or array, 3 a `[T]` that stands
    /// for `&mut T`. 8 and 9 mark results of `pair_call`.
    pub seq: u8,
}

impl V {
    /// A struct literal is weaker than a postfix: `if X {}.m()` would open a block.
    pub fn atom(s: impl Into<String>) -> V { let s = s.into(); let p = if s.ends_with('}') && s.starts_with(|c: char| c.is_alphabetic()) { 99 } else { 100 }; V { s, p, ..V::default() } }
    pub fn place(s: impl Into<String>) -> V { V { s: s.into(), p: 100, place: true, ..V::default() } }
    pub fn bin(s: impl Into<String>, p: u8) -> V { V { s: s.into(), p, ..V::default() } }
    pub fn viewed(mut self) -> V { self.view = true; self }
    pub fn at(&self, p: u8) -> String { if self.p < p { format!("({})", self.s) } else { self.s.clone() } }
    pub fn post(&self) -> String { self.at(100) }
}

#[derive(Clone, Debug)]
pub struct Local { pub v: V, pub iter: bool }

pub struct LoopRec { pub label: Option<HirId>, pub brk: Option<String>, pub cont: Option<String>, pub restores: usize, pub val: Option<String> }

#[derive(Clone)]
pub enum Ret<'tcx> { Fails(Ty<'tcx>), Plain, Fmt, Closure, Me, /* a pasted closure: `return` leaves this loop */ Inline(HirId) }

/// Where a block's last value goes.
#[derive(Clone, Copy, PartialEq)]
pub enum Dst { Unit, Ret, Val }

pub struct Fx<'a, 'tcx> {
    /// The enum and function type the next closure becomes a value of.
    pub lift_to: Option<(String, String)>,
    /// A payload that is about to be lent: its stand-in, the loan, and the trait type the loan has to have.
    pub lent_mark: Option<(String, String, Option<Option<(String, String)>>)>,
    pub cx: &'a Cx<'tcx>,
    pub tr: &'tcx TypeckResults<'tcx>,
    pub env: ty::TypingEnv<'tcx>,
    pub owner: DefId,
    /// Parameters `&dyn Trait` whose type is a type parameter here.
    pub dyn_names: HashMap<HirId, String>,
    pub lines: Vec<String>,
    pub locals: HashMap<HirId, Local>,
    pub loops: Vec<LoopRec>,
    pub ret: Ret<'tcx>,
    pub ret_ty: Ty<'tcx>,
    pub tmp: usize,
    pub mutated: HashSet<HirId>,
    /// Statements that put a checked-out payload back, innermost last.
    pub restores: Vec<String>,
    pub mode: String,
    /// Depth of closures whose bodies are being pasted in.
    pub inlined: usize,
    /// Lines a condition wants at the top of its true branch.
    pub then_pre: Vec<String>,
    pub closures: HashMap<HirId, &'tcx hir::Closure<'tcx>>,
    /// Set by a `for`: the loop to label and the name for its variable.
    pub next_label: Option<HirId>,
    pub hint: Option<String>,
    /// The next std call's result is dropped.
    pub unused: bool,
    /// The next std call is a source, not a chain to compile.
    pub raw_iter: bool,
    pub no_let: bool,
    /// The function answers `str` where Rust says `&'static str`.
    pub own_ret: bool,
    /// Inside a pattern whose container owns its text.
    pub kept: bool,
    /// The receiver text the next call must use.
    pub recv_over: Option<String>,
    /// Values that are out on loan, and whether any ever was.
    pub opens: Vec<crate::lend::Open>,
    pub lent: bool,
    pub choice: Option<crate::lend::Choice>,
    /// Which half of a `&mut` result this body is.
    pub half_of: Option<crate::lend::Half>,
    /// Name suffix, arguments and receiver of the half being called.
    pub half: Option<(&'static str, Vec<String>, Option<String>)>,
    /// Concrete generic arguments when translating a monomorphized instance.
    pub subst: Option<ty::GenericArgs<'tcx>>,
}

impl<'a, 'tcx> Fx<'a, 'tcx> {
    pub fn new(cx: &'a Cx<'tcx>, owner: LocalDefId) -> Self {
        let tcx = cx.tcx;
        let env = ty::TypingEnv::non_body_analysis(tcx, owner.to_def_id());
        let mode = cx.modes.get(&*cx.cur_fn.borrow()).cloned().unwrap_or_default();
        Fx { lift_to: None, lent_mark: None, cx, tr: tcx.typeck(owner), env, owner: owner.to_def_id(), dyn_names: HashMap::new(), lines: vec![], locals: HashMap::new(), loops: vec![], ret: Ret::Plain, ret_ty: tcx.types.unit, tmp: 0, mutated: HashSet::new(), restores: vec![], mode, inlined: 0, then_pre: vec![], closures: HashMap::new(), next_label: None, hint: None, unused: false, raw_iter: false, no_let: false, own_ret: false, kept: false, recv_over: None, opens: vec![], lent: false, choice: None, half_of: None, half: None, subst: None }
    }

    pub fn new_mono(cx: &'a Cx<'tcx>, owner: LocalDefId, subst: ty::GenericArgs<'tcx>) -> Self {
        let mut f = Self::new(cx, owner);
        f.subst = Some(subst);
        f.env = ty::TypingEnv::fully_monomorphized();
        f
    }

    pub fn inst_ty(&self, t: Ty<'tcx>) -> Ty<'tcx> {
        let t = if let Some(s) = self.subst {
            if t.has_param() { ty::EarlyBinder::bind(self.cx.tcx, t).instantiate(self.cx.tcx, s).skip_norm_wip() } else { t }
        } else { t };
        self.cx.norm(t, self.env)
    }

    pub fn inst_args(&self, args: ty::GenericArgs<'tcx>) -> ty::GenericArgs<'tcx> {
        let args = self.cx.tcx.erase_and_anonymize_regions(args);
        if let Some(s) = self.subst {
            if args.has_param() { return ty::EarlyBinder::bind(self.cx.tcx, args).instantiate(self.cx.tcx, s).skip_norm_wip(); }
        }
        args
    }

    pub fn ty(&self, t: Ty<'tcx>) -> String { self.cx.ty(self.inst_ty(t), self.env) }
    pub fn copy(&self, t: Ty<'tcx>) -> bool { self.cx.is_copy(self.inst_ty(t), self.env) }
    pub fn ety(&self, e: E<'tcx>) -> Ty<'tcx> { self.inst_ty(self.tr.expr_ty(e)) }
    pub fn aty(&self, e: E<'tcx>) -> Ty<'tcx> { self.inst_ty(self.tr.expr_ty_adjusted(e)) }
    pub fn k(&self, t: Ty<'tcx>) -> K { self.cx.kind(t.peel_refs()) }
    pub fn emit(&mut self, s: impl Into<String>) { self.lines.push(s.into()); }
    pub fn t(&mut self, base: &str) -> String { self.tmp += 1; if self.tmp == 1 { format!("{base}_t") } else { format!("{base}_t{}", self.tmp) } }

    /// A trapping stand-in for one expression, counted in gaps.tsv.
    pub fn todo(&mut self, cat: impl Into<String>, e: E<'tcx>) -> V {
        let r = self.cx.gap(cat, e.span);
        let t = self.aty(e);
        let ts = if t.is_never() { "()".into() } else { self.cx.strip_view(self.ty(t)) };
        V::atom(format!("rt.todo<{ts}>({})", crate::lit::str_lit(&r)))
    }

    /// Runs `f` with its own statement list; the result is a block expression when `f` needed one.
    pub fn nested(&mut self, f: impl FnOnce(&mut Self) -> V) -> V {
        let saved = std::mem::take(&mut self.lines);
        let loans = self.opens.len();
        let v = f(self);
        let ls = std::mem::replace(&mut self.lines, saved);
        if ls.is_empty() { return v; }
        // Loans outlive this expression.
        if self.opens.len() > loans { self.lines.extend(ls); return v; }
        let view = v.view;
        V { s: format!("{{\n{}\n{}\n}}", ls.join("\n"), v.s), p: 0, view, ..V::default() }
    }

    /// The statements `f` emits, as the text of a block body.
    pub fn body(&mut self, f: impl FnOnce(&mut Self)) -> String {
        let saved = std::mem::take(&mut self.lines);
        let was = std::mem::replace(&mut self.no_let, false);
        let loans = self.opens.len();
        f(self);
        self.close_all(loans.min(self.opens.len()));
        self.no_let = was;
        std::mem::replace(&mut self.lines, saved).join("\n")
    }

    pub fn op(&mut self, e: E<'tcx>, typed: bool) -> V { self.nested(|f| f.ex(e, typed)) }

    pub fn block(&mut self, b: &'tcx hir::Block<'tcx>, dst: Dst) {
        let base = self.opens.len();
        for (i, s) in b.stmts.iter().enumerate() {
            if let Some((id, c, x, y)) = self.chosen(s) {
                // `let r = if c { &mut a } else { &mut b }`: the rest of the block runs once per place.
                let c = self.cond(c);
                let arms: Vec<String> = [x, y].into_iter().map(|x| self.body(|f| {
                    let p = crate::slot::base(f, x);
                    f.bind(id, V::place(p));
                    for s in &b.stmts[i + 1..] { f.stmt(s); }
                    if let Some(e) = b.expr { f.tail(e, dst); }
                })).collect();
                self.emit(format!("if {c} {{\n{}\n}} else {{\n{}\n}}", arms[0], arms[1]));
                return;
            }
            if i + 1 == b.stmts.len() && b.expr.is_none() && dst != Dst::Unit {
                if let StmtKind::Semi(x) | StmtKind::Expr(x) = s.kind {
                    if self.ety(x).is_never() {
                        self.tail(x, dst);
                        if self.opens.len() > base { self.settle_tail(base, x, dst); }
                        return;
                    }
                }
            }
            let before = self.opens.len();
            self.stmt(s);
            if self.opens.len() > base { self.settle_stmt(base, before.min(self.opens.len()), s, &b.stmts[i + 1..], b.expr); }
        }
        if let Some(e) = b.expr { self.tail(e, dst); self.settle_tail(base, e, dst); } else if dst == Dst::Ret && b.stmts.is_empty() && self.lines.is_empty() {}
    }

    fn chosen(&self, s: &'tcx hir::Stmt<'tcx>) -> Option<(HirId, E<'tcx>, E<'tcx>, E<'tcx>)> {
        let StmtKind::Let(l) = s.kind else { return None };
        let PatKind::Binding(_, id, _, None) = l.pat.kind else { return None };
        if !self.tr.node_type_opt(id)?.ref_mutability().is_some_and(|m| m.is_mut()) { return None; }
        let ExprKind::If(c, a, Some(b)) = Self::unblock(l.init?).kind else { return None };
        if matches!(Self::unblock(c).kind, ExprKind::Let(_)) { return None; }
        let place = |x: E<'tcx>| { let x = Self::unblock(x); matches!(x.kind, ExprKind::AddrOf(..)).then_some(x) };
        Some((id, c, place(a)?, place(b)?))
    }

    pub fn block_text(&mut self, b: E<'tcx>, dst: Dst) -> String {
        self.body(|f| f.tail(b, dst))
    }

    pub fn unblock(e: E<'tcx>) -> E<'tcx> {
        match e.kind {
            ExprKind::DropTemps(x) => Self::unblock(x),
            ExprKind::Block(b, None) if b.stmts.is_empty() && b.expr.is_some() => Self::unblock(b.expr.unwrap()),
            _ => e,
        }
    }

    /// Emits `e` as the last thing in a block whose value goes to `dst`.
    pub fn tail(&mut self, e: E<'tcx>, dst: Dst) {
        let base = self.opens.len();
        self.tail_in(e, dst);
        if self.opens.len() > base { self.settle_tail(base, e, dst); }
    }

    fn tail_in(&mut self, e: E<'tcx>, dst: Dst) {
        let t = self.ety(e);
        if let Some(v) = crate::macros::expr(self, e, dst != Dst::Unit) {
            if dst == Dst::Ret && !t.is_never() { return self.finish(v, t, e); }
            if dst == Dst::Ret && t.is_never() && v.s.starts_with("rt.panic(") {
                if self.ret_ty.is_unit() || self.ret_ty.is_never() || matches!(self.ret, Ret::Fmt | Ret::Me) {
                    self.emit(v.s.replacen("rt.panic(", "rt.panic<()>(", 1));
                } else {
                    self.emit(format!("return {}", v.s));
                }
                return;
            }
            if !v.s.is_empty() && !(v.s == "()" ) { self.emit(v.s); }
            return;
        }
        match e.kind {
            ExprKind::DropTemps(x) => return self.tail(x, dst),
            ExprKind::Block(b, None) => {
                if self.lines.is_empty() || b.stmts.is_empty() { return self.block(b, dst); }
                if dst == Dst::Unit {
                    let s = self.body(|f| f.block(b, dst));
                    self.emit(format!("{{\n{s}\n}}"));
                    return;
                }
                return self.block(b, dst);
            }
            ExprKind::If(c, a, b) => { let s = self.if_text(c, a, b, dst); self.emit(s); return; }
            ExprKind::Match(s, arms, hir::MatchSource::Normal | hir::MatchSource::Postfix) => { let s = crate::pat::match_text(self, s, arms, dst, e); self.emit(s); return; }
            ExprKind::Match(s, arms, hir::MatchSource::ForLoopDesugar) => { crate::iter::for_loop(self, s, arms, e); return; }
            ExprKind::Loop(b, l, src, _) => { self.loop_(e, b, l.is_some(), src, dst); return; }
            ExprKind::Ret(x) => { self.ret_(x); return; }
            ExprKind::Break(d, x) => { self.brk(d, x, e); return; }
            ExprKind::Continue(d) => { self.cont(d, e); return; }
            _ => {}
        }
        match dst {
            Dst::Unit => {
                self.unused = matches!(e.kind, ExprKind::MethodCall(..) | ExprKind::Call(..));
                let v = self.ex(e, false);
                self.unused = false;
                if v.s.is_empty() || v.s == "()" { return; }
                let discard = !(t.is_unit() || t.is_never() || self.cx.is_fmt_result(t)) && !matches!(e.kind, ExprKind::Assign(..) | ExprKind::AssignOp(..));
                if discard && v.place { return; }
                if discard { self.emit(format!("let _ = {}", v.s)); } else { self.emit(v.s); }
            }
            Dst::Val => {
                let s = self.val(e, true);
                if t.is_never() && !s.starts_with("rt.panic") && !s.starts_with("rt.todo") && !s.starts_with("return") {
                    if !s.is_empty() && s != "()" { self.emit(s); }
                    self.emit(self.diverge());
                    return;
                }
                if s != "()" { self.emit(s); } else { self.emit("()"); }
            }
            Dst::Ret => self.ret_tail(e, false),
        }
    }

    /// A diverging expression (`!`) after a `-> !` call so Blood unifies it with any expected type.
    pub fn diverge(&self) -> String {
        if !matches!(self.ret, Ret::Closure | Ret::Inline(_)) && self.restores.is_empty() && self.opens.is_empty() {
            if let Ret::Fails(_) = self.ret {
                if self.cx.fails_of(self.ret_ty).is_some_and(|(ok, _)| ok.is_unit()) { return "return".into(); }
                return "return rt.panic(\"diverged\")".into();
            }
            let unit_ret = self.ret_ty.is_unit() || self.ret_ty.is_never() || matches!(self.ret, Ret::Fmt | Ret::Me);
            if unit_ret { return "return".into(); }
            let rts = self.ty(self.ret_ty);
            if !rts.starts_with("view ") && !rts.starts_with('[') && !rts.is_empty() {
                return format!("return rt.panic<{rts}>(\"diverged\")");
            }
            return "return rt.panic(\"diverged\")".into();
        }
        "rt.panic(\"diverged\")".into()
    }

    /// A value already translated leaves the function.
    fn finish(&mut self, v: V, t: Ty<'tcx>, _e: E<'tcx>) {
        if let Ret::Fails(_) = self.ret { if self.cx.fails_of(t).is_some() { let s = self.unwrap_res(&v.s, t); self.emit(s); return; } }
        if matches!(self.ret, Ret::Fmt) || t.is_unit() { if !v.s.is_empty() && v.s != "()" { self.emit(v.s); } return; }
        self.emit(v.s);
    }

    /// `Result` value to `fails`.
    pub fn unwrap_res(&mut self, s: &str, t: Ty<'tcx>) -> String {
        let unit = self.cx.fails_of(t).is_some_and(|(t, _)| t.is_unit());
        let ok = if unit { "_" } else { "v" };
        format!("match {} {{\n.Ok({ok}) => {}\n.Err(e) => fail e\n}}", V::bin(s, if s.starts_with("try ") { 0 } else { 100 }).at(1), if unit { "()" } else { "v" })
    }

    /// Emits the function result `e`; `early` adds `return`.
    pub fn ret_tail(&mut self, e: E<'tcx>, early: bool) {
        if let Some(h) = self.half_of { if !matches!(self.ret, Ret::Closure | Ret::Inline(_)) { return self.half_tail(h, e); } }
        let e = Self::unblock(e);
        let t = self.ety(e);
        if !early && !self.restores.is_empty() && !matches!(e.kind, ExprKind::If(..) | ExprKind::Match(_, _, hir::MatchSource::Normal) | ExprKind::Block(..) | ExprKind::Loop(..)) { return self.ret_(Some(e)); }
        let kw = if early { "return " } else { "" };
        let unit_ok = |f: &mut Self| if early { f.emit("return"); } else if f.lines.is_empty() { f.emit("()"); };
        if t.is_never() {
            let unit_ret = self.ret_ty.is_unit() || self.ret_ty.is_never() || matches!(self.ret, Ret::Fmt | Ret::Me);
            let ctrl = matches!(e.kind, ExprKind::Ret(..) | ExprKind::Break(..) | ExprKind::Continue(..) | ExprKind::Loop(..) | ExprKind::If(..) | ExprKind::Match(..));
            self.tail(e, if unit_ret || ctrl { Dst::Unit } else { Dst::Val });
            return;
        }
        if !early { match e.kind {
            ExprKind::If(..) | ExprKind::Match(_, _, hir::MatchSource::Normal) | ExprKind::Block(..) | ExprKind::Loop(..) => return self.tail(e, Dst::Ret),
            _ => {}
        } }
        match self.ret.clone() {
            Ret::Fmt => {
                let v = if self.res_ctor(e).is_some() { V::default() } else { self.ex(e, true) };
                if !v.s.is_empty() && v.s != "()" {
                    if v.s.starts_with("rt.todo<") {
                        self.emit(format!("let _ = {}", v.s));
                    } else {
                        self.emit(v.s);
                    }
                }
                unit_ok(self);
            }
            Ret::Me => {
                let v = self.ex(e, true);
                if !v.place && !v.s.is_empty() && v.s != "()" { self.emit(v.s); }
                unit_ok(self);
            }
            Ret::Fails(_) => {
                match self.res_ctor(e) {
                    Some(("Ok", x)) => {
                        if self.ety(x).is_unit() {
                            if !matches!(x.kind, ExprKind::Tup(_)) { self.tail(x, Dst::Unit); }
                            return unit_ok(self);
                        }
                        let s = if self.own_ret { self.own_tail(x) } else { self.val(x, true) };
                        self.emit(format!("{kw}{s}"));
                    }
                    Some((_, x)) => { let s = self.val(x, true); self.emit(format!("fail {s}")); }
                    None => {
                        if let Some(s) = crate::call::fails_call(self, e) {
                            let s = match s.strip_prefix(crate::call::DONE) { Some(n) => format!("(move {n})"), None => s };
                            if self.cx.fails_of(t).is_some_and(|x| x.0.is_unit()) { self.emit(format!("{s}?")); return unit_ok(self); }
                            self.emit(format!("{kw}{s}?"));
                            return;
                        }
                        let v = self.ex(e, true);
                        let v = crate::stdmap::named(self, v, t);
                        let s = self.unwrap_res(&v.s, t);
                        self.emit(format!("{kw}{s}"));
                    }
                }
            }
            _ => {
                if t.is_unit() { self.tail(e, Dst::Unit); if early { self.emit("return"); } return; }
                let s = if self.own_ret { self.own_tail(e) } else { self.val(e, true) };
                self.emit(format!("{kw}{s}"));
            }
        }
    }

    /// A borrowed result as a copy the caller keeps.
    fn own_tail(&mut self, e: E<'tcx>) -> String {
        let e = Self::unblock(e);
        let t = self.ety(e);
        if let ty::Ref(_, u, _) = t.kind() {
            let v = self.ex(e, true);
            if self.k(u) == K::Str { return crate::call::own_str(&v); }
            if matches!(u.kind(), ty::Slice(_)) { return if v.s.starts_with('[') { v.s } else { format!("{}.to_vec()", v.post()) }; }
            return if v.place || v.view { crate::call::own(&v) } else { v.s };
        }
        let pay = match t.kind() { ty::Adt(_, a) if self.k(t) == K::Opt => a.types().next(), _ => None };
        let Some(ty::Ref(_, u, _)) = pay.map(|p| p.kind()) else { return self.val(e, true) };
        if let ExprKind::Call(f, [x]) = e.kind { if let ExprKind::Path(q) = &f.kind { if self.tr.qpath_res(q, f.hir_id).opt_def_id().is_some_and(|d| self.cx.raw_path(d).starts_with("core::option::Option::Some")) { return format!(".Some({})", self.own_tail(x)); } } }
        let v = self.ex(e, true);
        if v.s.ends_with(".None") { return v.s; }
        let own_call = self.cx.callee(self.tr, e).is_some_and(|d| self.cx.gives_own(d));
        if own_call { return v.s; }
        let h = if self.k(u) == K::Str { "rs.opt_own" } else if matches!(u.kind(), ty::Slice(_)) { "rs.opt_list" } else { "rs.cloned" };
        format!("{h}({})", v.at(1))
    }

    /// `Ok(x)` / `Err(x)` written out.
    pub fn res_ctor(&self, e: E<'tcx>) -> Option<(&'static str, E<'tcx>)> {
        if let ExprKind::Call(f, [x]) = e.kind {
            if let ExprKind::Path(q) = &f.kind {
                if let Some(d) = self.tr.qpath_res(q, f.hir_id).opt_def_id() {
                    let p = self.cx.raw_path(d);
                    if p.starts_with("core::result::Result::Ok") { return Some(("Ok", x)); }
                    if p.starts_with("core::result::Result::Err") { return Some(("Err", x)); }
                }
            }
        }
        None
    }

    pub fn exit(&mut self, from: usize, s: String) {
        let r: Vec<String> = self.restores[from..].iter().rev().cloned().collect();
        for x in r { self.emit(x); }
        self.emit(s);
    }

    fn ret_(&mut self, x: Option<E<'tcx>>) {
        if let Ret::Inline(l) = self.ret {
            if self.loops.last().is_some_and(|x| x.label == Some(l)) {
                let from = self.loops.last().unwrap().restores;
                let s = match x { Some(x) if !self.ety(x).is_unit() => format!("break {}", self.val(x, true)), Some(x) => { self.tail(x, Dst::Unit); "break".into() } None => "break".into() };
                return self.exit(from, s);
            }
        }
        if self.inlined > 0 {
            // An inlined closure body cannot return to its caller.
            if let Some(x) = x { let v = self.todo("return inside an inlined closure", x); self.emit(format!("let _ = {}", v.s)); }
            return;
        }
        if self.restores.is_empty() || self.half_of.is_some() {
            match x { None => self.emit("return"), Some(x) => self.ret_tail(x, true) }
            return;
        }
        match x {
            None => self.exit(0, "return".into()),
            Some(x) => {
                let mut b = std::mem::take(&mut self.lines);
                self.ret_tail(x, true);
                let ls = std::mem::take(&mut self.lines);
                std::mem::swap(&mut self.lines, &mut b);
                let mut ls = ls;
                let last = ls.pop().unwrap_or_default();
                for l in ls { self.emit(l); }
                match last.strip_prefix("return ").map(|s| ("return", s)).or_else(|| last.strip_prefix("fail ").map(|s| ("fail", s))) {
                    Some((k, v)) => { let r = self.t("out");
                        let ts = if k == "return" && (v.starts_with('.') || v.starts_with("(match") || v.starts_with("(if")) { format!(": {}", self.ty(self.cx.fails_of(self.ret_ty).map_or(self.ret_ty, |x| x.0))) } else { String::new() };
                        self.emit(format!("let {r}{ts} = {v}")); self.exit(0, format!("{k} {r}")); }
                    None => self.exit(0, last),
                }
            }
        }
    }

    fn target(&mut self, d: hir::Destination) -> usize {
        let id = d.target_id.ok();
        self.loops.iter().rposition(|l| l.label.is_some() && l.label == id).unwrap_or(self.loops.len().saturating_sub(1))
    }

    fn brk(&mut self, d: hir::Destination, x: Option<E<'tcx>>, e: E<'tcx>) {
        if self.loops.is_empty() { let v = self.todo("break out of a labelled block", e); self.emit(format!("let _ = {}", v.s)); return; }
        let i = self.target(d);
        let from = self.loops[i].restores;
        if let Some(x) = x {
            let s = self.val(x, true);
            match self.loops[i].val.clone() {
                Some(v) if i + 1 != self.loops.len() => self.emit(format!("{v} = {s}")),
                _ => { self.exit(from, format!("break {s}")); return; }
            }
        }
        if i + 1 == self.loops.len() { return self.exit(from, "break".into()); }
        let flag = match &self.loops[i].brk { Some(f) => f.clone(), None => { let f = self.t("stop"); self.loops[i].brk = Some(f.clone()); f } };
        self.emit(format!("{flag} = true"));
        self.exit(from, "break".into());
    }

    fn cont(&mut self, d: hir::Destination, _e: E<'tcx>) {
        let i = self.target(d);
        let from = self.loops[i].restores;
        if i + 1 == self.loops.len() { return self.exit(from, "continue".into()); }
        let flag = match &self.loops[i].cont { Some(f) => f.clone(), None => { let f = self.t("next"); self.loops[i].cont = Some(f.clone()); f } };
        self.emit(format!("{flag} = true"));
        self.exit(from, "break".into());
    }

    /// Emits one Blood loop. Flags stand in for labels: `break 'outer` sets one and each loop in
    /// between passes it on.
    pub fn in_loop(&mut self, label: Option<HirId>, head: String, f: impl FnOnce(&mut Self)) {
        let restores = self.restores.len();
        self.loops.push(LoopRec { label, brk: None, cont: None, restores, val: None });
        let mut b = self.body(f);
        let r = self.loops.pop().unwrap();
        let _ = &mut b;
        for (flag, outer) in [(&r.brk, true), (&r.cont, false)] {
            if let Some(f) = flag { self.emit(format!("let {f} = false")); let _ = outer; }
        }
        if let Some(c) = &r.cont { b = format!("{c} = false\n{b}"); }
        self.emit(format!("{head} {{\n{b}\n}}"));
        // Pass outer jumps on.
        let n = self.loops.len();
        for i in 0..n {
            let last = i + 1 == n;
            if let Some(f) = self.loops[i].brk.clone() { self.emit(format!("if {f} {{\nbreak\n}}")); }
            if let Some(f) = self.loops[i].cont.clone() { self.emit(format!("if {f} {{\n{}\n}}", if last { "continue" } else { "break" })); }
        }
    }

    fn loop_(&mut self, e: E<'tcx>, b: &'tcx hir::Block<'tcx>, _l: bool, src: hir::LoopSource, dst: Dst) {
        if src == hir::LoopSource::While {
            // loop { if cond { body } else { break } }
            if let Some(i) = b.expr.or_else(|| b.stmts.first().and_then(|s| match s.kind { StmtKind::Expr(e) | StmtKind::Semi(e) => Some(e), _ => None })) {
                if let ExprKind::If(c, body, _) = Self::unblock(i).kind {
                    let pre0 = std::mem::take(&mut self.then_pre);
                    let saved = std::mem::take(&mut self.lines);
                    let (n, r0) = (self.opens.len(), self.restores.len());
                    let cond = V::bin(self.cond(c), 1);
                    let head = std::mem::replace(&mut self.lines, saved);
                    let pre = std::mem::replace(&mut self.then_pre, pre0);
                    if !head.is_empty() {
                        self.in_loop(Some(e.hir_id), "loop".into(), |f| {
                            f.loops.last_mut().unwrap().restores = r0;
                            f.lines.extend(head);
                            let b = f.body(|f| { f.lines.extend(pre); f.tail(body, Dst::Unit) });
                            let e = f.body(|f| { f.undo(n); f.emit("break") });
                            f.emit(format!("if {} {{\n{b}\n}} else {{\n{e}\n}}", cond.at(1)));
                            f.close_all(n);
                        });
                        return;
                    }
                    self.in_loop(Some(e.hir_id), format!("while {}", cond.at(1)), |f| { f.lines.extend(pre); f.tail(body, Dst::Unit) });
                    return;
                }
            }
        }
        if dst == Dst::Unit || self.ety(e).is_unit() || self.ety(e).is_never() {
            self.in_loop(Some(e.hir_id), "loop".into(), |f| f.block(b, Dst::Unit));
        } else {
            let kw = match (&self.ret, dst) { (Ret::Fails(_), Dst::Ret) => None, _ => Some("loop") };
            match kw {
                Some(h) => self.in_loop(Some(e.hir_id), h.into(), |f| f.block(b, Dst::Unit)),
                None => {
                    let v = self.nested(|f| { f.in_loop(Some(e.hir_id), "loop".into(), |f| f.block(b, Dst::Unit)); let s = f.lines.pop().unwrap(); V::bin(s, 0) });
                    let t = self.ety(e);
                    let s = self.unwrap_res(&format!("({})", v.s), t);
                    self.emit(s);
                }
            }
        }
    }

    /// Condition text; `let` conditions bind their names for the true branch.
    pub fn cond(&mut self, c: E<'tcx>) -> String {
        let c = Self::unblock(c);
        match c.kind {
            ExprKind::Let(l) => crate::pat::is_text(self, l.init, l.pat),
            ExprKind::Binary(o, a, b) if o.node == hir::BinOpKind::And => {
                let a = self.cond(a);
                let was = std::mem::replace(&mut self.no_let, true);
                let b = self.nested(|f| V::bin(f.cond(b), 3));
                self.no_let = was;
                format!("{a} && {}", b.at(3))
            }
            _ => { let v = self.ex(c, true); v.at(3) }
        }
    }

    pub fn if_text(&mut self, c: E<'tcx>, a: E<'tcx>, b: Option<E<'tcx>>, dst: Dst) -> String {
        // `a && let Some(x) = place_mut()`: the loan may only start once `a` holds, so the rest is an `if` of its own.
        let mut cs = vec![];
        fn flat<'t>(c: E<'t>, out: &mut Vec<E<'t>>) { let c = Fx::unblock(c); match c.kind { ExprKind::Binary(o, a, b) if o.node == hir::BinOpKind::And => { flat(a, out); flat(b, out); } _ => out.push(c) } }
        flat(c, &mut cs);
        if (1..cs.len()).any(|k| crate::pat::lends(self, cs[k])) { return self.if_chain(&cs, a, b, dst); }
        self.if_one(c, a, b, dst)
    }

    fn if_chain(&mut self, cs: &[E<'tcx>], a: E<'tcx>, b: Option<E<'tcx>>, dst: Dst) -> String {
        let k = (1..cs.len()).find(|k| crate::pat::lends(self, cs[*k])).unwrap_or(cs.len());
        if k == cs.len() && cs.len() == 1 { return self.if_one(cs[0], a, b, dst); }
        let pre0 = std::mem::take(&mut self.then_pre);
        let n = self.opens.len();
        let first = self.cond(cs[0]);
        let mut parts = vec![first];
        for c in &cs[1..k] { let was = std::mem::replace(&mut self.no_let, true); let p = self.nested(|f| V::bin(f.cond(c), 3)); self.no_let = was; parts.push(p.at(3)); }
        let pre = std::mem::replace(&mut self.then_pre, pre0);
        let t = self.body(|f| { f.lines.extend(pre); if k == cs.len() { f.tail(a, dst) } else { let s = f.if_chain(&cs[k..], a, b, dst); f.emit(s); } });
        let mut s = format!("if {} {{\n{t}\n}}", parts.join(" && "));
        if let Some(b) = b { let e = self.body(|f| { f.undo(n); f.tail(b, dst) }); if !e.is_empty() { s.push_str(&format!(" else {{\n{e}\n}}")); } }
        s
    }

    fn if_one(&mut self, c: E<'tcx>, a: E<'tcx>, b: Option<E<'tcx>>, dst: Dst) -> String {
        if let Some(s) = crate::pat::mut_if(self, c, a, b, dst) { return s; }
        let pre0 = std::mem::take(&mut self.then_pre);
        let n = self.opens.len();
        let cond = self.cond(c);
        let pre = std::mem::replace(&mut self.then_pre, pre0);
        let undo = self.opens[n..].iter().any(|o| o.maybe);
        let t = self.body(|f| { f.lines.extend(pre); f.tail(a, dst) });
        if cond == "true" && !undo && b.is_none() { return t; }
        if cond == "false" && !undo {
            if let Some(b) = b { return self.body(|f| { f.undo(n); f.tail(b, dst) }); }
            return String::new();
        }
        let mut s = format!("if {cond} {{\n{t}\n}}");
        if let Some(b) = b {
            let bb = Self::unblock(b);
            let e = self.body(|f| { f.undo(n); f.tail(b, dst) });
            if !undo && matches!(bb.kind, ExprKind::If(..)) && e.starts_with("if ") && self.single(&e) { s.push_str(&format!(" else {e}")); }
            else if !e.is_empty() { s.push_str(&format!(" else {{\n{e}\n}}")); }
        }
        s
    }

    /// Whether a block text is one statement: the first brace group closes at the end or in `else`.
    fn single(&self, s: &str) -> bool {
        let mut d = 0i32;
        let mut done = false;
        for l in s.lines() {
            if done && !l.starts_with("} else") && d == 0 && !l.is_empty() { return false; }
            d += crate::out::depth(l);
            if d == 0 { done = true; }
        }
        true
    }

    pub fn stmt_pub(&mut self, s: &'tcx hir::Stmt<'tcx>) { self.stmt(s) }

    fn stmt(&mut self, s: &'tcx hir::Stmt<'tcx>) {
        match s.kind {
            StmtKind::Let(l) => self.let_(l),
            StmtKind::Item(_) => {}
            StmtKind::Expr(e) | StmtKind::Semi(e) => self.tail(e, Dst::Unit),
        }
    }

    pub fn bind(&mut self, id: HirId, v: V) { self.locals.insert(id, Local { v, iter: false }); }

    /// Declares a local called after the Rust one.
    pub fn own_local(&self, id: HirId) -> bool {
        self.mode.contains("text") && self.k(self.tr.node_type(id)) == K::Str && matches!(self.cx.tcx.hir_node(id), hir::Node::Pat(hir::Pat { kind: hir::PatKind::Binding(hir::BindingMode(_, hir::Mutability::Mut), ..), .. }))
    }

    pub fn declare(&mut self, id: HirId, name: &str, view: bool) -> String {
        // Destructuring assignment names every part `lhs`.
        // Blood treats Uppercase identifiers as types/variants, never locals.
        let n = if name == "lhs" {
            self.t("lhs")
        } else if name.as_bytes().first().is_some_and(|b| b.is_ascii_uppercase()) {
            kw(&format!("v_{name}"))
        } else {
            self.cx.var_name(name)
        };
        self.bind(id, V { s: n.clone(), p: 100, place: true, view, ..V::default() });
        n
    }

    fn zero_val(&mut self, t: Ty<'tcx>, depth: u8) -> Option<String> {
        if depth > 4 { return None; }
        let t = self.inst_ty(t);
        match t.kind() {
            ty::Bool => Some("false".into()),
            ty::Int(_) | ty::Uint(_) | ty::Char => Some("0".into()),
            ty::Float(_) => Some("0.0".into()),
            ty::Tuple(ts) if ts.is_empty() => Some("()".into()),
            ty::Tuple(ts) => {
                let zs: Option<Vec<_>> = ts.iter().map(|u| self.zero_val(u, depth + 1)).collect();
                Some(format!("({})", zs?.join(", ")))
            }
            _ if self.k(t) == K::Str => Some("\"\"".into()),
            _ if self.k(t) == K::Vec => Some("[]".into()),
            _ if self.k(t) == K::Opt => Some(".None".into()),
            ty::Adt(a, args) if self.cx.ours(a.did()) => {
                if a.is_enum() {
                    let v = a.variants().iter().find(|v| v.fields.is_empty())?;
                    Some(format!("{}.{}", self.cx.qual(a.did()), kw(v.name.as_str())))
                } else if self.cx.tcx.get_diagnostic_item(rustc_span::sym::Default).is_some_and(|tr| self.cx.tcx.all_impls(tr).any(|i| matches!(self.cx.tcx.type_of(i).skip_binder().kind(), ty::Adt(b, _) if a == b))) {
                    Some(crate::stdmap::default_of(self, t))
                } else if a.is_struct() {
                    let v = a.non_enum_variant();
                    let mut fs = Vec::new();
                    for f in &v.fields {
                        let ft = self.cx.norm(f.ty(self.cx.tcx, args).skip_norm_wip(), self.env);
                        if self.cx.kind(ft) == K::Phantom { continue; }
                        let z = self.zero_val(ft, depth + 1)?;
                        fs.push(format!("{}: {z}", crate::cx::field(f.name.as_str())));
                    }
                    let q = self.cx.qual(a.did());
                    if fs.is_empty() { Some(format!("{q} {{}}")) } else { Some(format!("{q} {{ {} }}", fs.join(", "))) }
                } else { None }
            }
            _ => None,
        }
    }

    fn let_(&mut self, l: &'tcx hir::LetStmt<'tcx>) {
        let Some(init) = l.init else {
            if let PatKind::Binding(_, id, name, _) = l.pat.kind {
                let t = self.inst_ty(self.tr.pat_ty(l.pat));
                let ts = self.ty(t);
                let zero = self.zero_val(t, 0).unwrap_or_else(|| {
                    let r = self.cx.gap("let without a value", l.span);
                    format!("rt.todo({})", crate::lit::str_lit(&r))
                });
                let n = self.declare(id, name.as_str(), ts.starts_with("view "));
                self.emit(format!("let {n}: {ts} = {zero}"));
            }
            return;
        };
        if let Some(els) = l.els { crate::pat::let_else(self, l.pat, init, els); return; }
        crate::pat::let_pat(self, l.pat, init);
    }
}
