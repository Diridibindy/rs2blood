//! Expressions.
use crate::cx::{field, kw};
use crate::fx::{Dst, Fx, Ret, E, V};
use crate::types::K;
use rustc_hir as hir;
use rustc_hir::def::{CtorKind, CtorOf, DefKind, Res};
use rustc_hir::{BinOpKind, ExprKind, HirId, QPath, UnOp};
use rustc_middle::ty::{self, adjustment::Adjust, Ty, TypeVisitableExt};
use rustc_span::def_id::DefId;

/// `&mut T` as the payload of an enum: a `Vec` with the one value, since an enum with a slice inside cannot be lent `mut`.
pub fn enum_owns(t: Ty<'_>) -> bool { matches!(t.kind(), ty::Ref(_, u, m) if m.is_mut() && !matches!(u.kind(), ty::Slice(_) | ty::Str)) }

pub fn variant_path_opt(f: &Fx<'_, '_>, variant: DefId) -> Option<String> {
    let tcx = f.cx.tcx;
    let e = tcx.parent(variant);
    let n = kw(tcx.item_name(variant).as_str());
    if f.cx.ours(e) { return Some(format!("{}.{n}", f.cx.qual(e))); }
    match tcx.item_name(e).as_str() {
        "Option" | "Result" | "Ordering" => Some(format!("{}.{n}", tcx.item_name(e))),
        "Bound" => Some(format!("std.Bound.{n}")),
        "ErrorKind" => Some(format!("std.sys.IoKind.{}", match n.as_str() { "PermissionDenied" => "Denied", "AlreadyExists" => "Exists", "InvalidInput" | "InvalidData" => "Invalid", "NotADirectory" => "NotDir", "IsADirectory" => "IsDir", "DirectoryNotEmpty" => "NotEmpty", "NotFound" | "TimedOut" | "BrokenPipe" | "UnexpectedEof" | "WouldBlock" => n.as_str(), _ => "Invalid" })),
        x if f.cx.rt.contains(&format!("type {x}")) => Some(format!("rt.{x}.{n}")),
        _ => None,
    }
}

pub fn variant_path(f: &Fx<'_, '_>, variant: DefId) -> String {
    variant_path_opt(f, variant).unwrap_or_else(|| {
        let tcx = f.cx.tcx;
        let e = tcx.parent(variant);
        format!("rt.{}.{}", tcx.item_name(e), kw(tcx.item_name(variant).as_str()))
    })
}

/// Whether `e` is already represented as a `Vec<T>` in Blood (including `&[T]` struct fields and `Vec::as_slice`).
pub fn is_blood_vec<'tcx>(f: &Fx<'_, 'tcx>, e: E<'tcx>) -> bool {
    let x = crate::pat::strip(f, e);
    if f.k(f.ety(x).peel_refs()) == K::Vec { return true; }
    match x.kind {
        ExprKind::Field(base, _) => {
            matches!(f.aty(base).peel_refs().kind(), ty::Adt(a, _) if f.cx.ours(a.did()))
                && matches!(f.ety(x).kind(), ty::Ref(_, u, m) if !m.is_mut() && matches!(u.kind(), ty::Slice(_)))
        }
        ExprKind::MethodCall(_, r, [], _) => {
            f.tr.type_dependent_def_id(x.hir_id).is_some_and(|d| matches!(f.cx.short(d).as_str(), "Vec::as_slice" | "Vec::as_mut_slice" | "AsRef::as_ref" | "Deref::deref"))
                && is_blood_vec(f, r)
        }
        _ => false,
    }
}

/// Mutable statics live in the context; the rest are constants.
pub fn static_text(f: &Fx<'_, '_>, d: DefId) -> String {
    if !crate::items::in_cx(f.cx, d) { return f.cx.qual(d); }
    let (ns, n) = f.cx.name(d);
    format!("cx.{}.{}", crate::cx::cap_ident(&ns.replace('.', "_")), n.replace('.', "_").to_lowercase())
}

pub fn path_text(f: &Fx<'_, '_>, q: &QPath<'_>, id: HirId) -> String {
    let tcx = f.cx.tcx;
    match f.tr.qpath_res(q, id) {
        Res::Def(DefKind::Const | DefKind::AssocConst, d) => {
            if f.cx.ours(d) {
                if crate::items::in_cx(f.cx, d) { return static_text(f, d); }
                if let Some(tr) = tcx.trait_of_assoc(d) {
                    let args = f.inst_args(f.tr.node_args(id));
                    if !args.has_param() && f.cx.trait_needs_mono(tr) {
                        if let Ok(Some(inst)) = ty::Instance::try_resolve(tcx, ty::TypingEnv::fully_monomorphized(), d, args) {
                            if let Some(m) = f.cx.request_mono(inst.def_id(), inst.args) {
                                return format!("{m}()");
                            }
                        }
                    }
                    if let Some(t) = args.types().next() {
                        let t = f.inst_ty(t);
                        let n = f.cx.name(d).1;
                        if matches!(t.kind(), ty::Param(p) if p.name.as_str() == "Self") {
                            return format!("Self.{}()", n.rsplit('.').next().unwrap());
                        }
                        if matches!(t.kind(), ty::Adt(a, _) if f.cx.ours(a.did())) {
                            return format!("{}.{}()", f.ty(t), n.rsplit('.').next().unwrap());
                        }
                        return format!("{}<{}>()", f.cx.qual(d), f.ty(t));
                    }
                }
                if matches!(tcx.def_kind(d), DefKind::AssocConst) && !f.cx.generics(d).is_empty() {
                    let na = f.tr.node_args(id);
                    let g = tcx.generics_of(d);
                    let mut params = vec![];
                    if let Some(p) = g.parent { params.extend(tcx.generics_of(p).own_params.iter()); }
                    params.extend(g.own_params.iter());
                    let ts: Vec<String> = params.into_iter()
                        .filter(|p| p.name.as_str() != "Self" && matches!(p.kind, ty::GenericParamDefKind::Type { .. }))
                        .filter(|p| { let pt = ty::Ty::new_param(tcx, p.index, p.name); f.cx.fn_bound(pt, d).is_none() && f.cx.conv_bound(pt, d).is_none() })
                        .filter_map(|p| na.get(p.index as usize).and_then(|a| a.as_type()))
                        .map(|t| f.ty(t))
                        .collect();
                    return if ts.is_empty() { format!("{}()", f.cx.qual(d)) } else { format!("{}<{}>()", f.cx.qual(d), ts.join(", ")) };
                }
                return f.cx.qual(d);
            }
            let k = f.cx.short(d);
            let (a, b) = k.split_once("::").unwrap_or(("", &k));
            let a = match a { "usize" | "u128" => "u64", "isize" | "i128" => "i64", a => a };
            match (a, b) {
                ("f32" | "f64", "NAN" | "INFINITY" | "NEG_INFINITY" | "EPSILON" | "MAX" | "MIN" | "MIN_POSITIVE" | "PI" | "TAU" | "FRAC_PI_2" | "FRAC_PI_4" | "E" | "SQRT_2") => format!("rs.{}_{b}", a.to_uppercase()),
                (_, "UNIX_EPOCH" | "ZERO") if !f.cx.raw_path(d).contains("glam") => "0i64".into(),
                (_, "MAIN_SEPARATOR_STR") => "\"/\"".into(), (_, "MAIN_SEPARATOR") => "47u32".into(),
                ("consts", "OS") => "rs.text(\"linux\")".into(), ("consts", "ARCH") => "rs.text(\"x86_64\")".into(), ("consts", "FAMILY") => "rs.text(\"unix\")".into(),
                ("consts", _) => { let w = if f.cx.raw_path(d).contains("f64") { "F64" } else { "F32" }; format!("rs.{w}_{b}") }
                ("u8" | "u16" | "u32" | "u64" | "i8" | "i16" | "i32" | "i64" | "f32" | "f64", "MAX" | "MIN" | "BITS") => match b { "MAX" => format!("std.{a}.MAX"), "MIN" if a.starts_with('u') => format!("0{a}"), "MIN" => format!("std.{a}.MIN"), _ => format!("{}u32", a[1..].to_string()) },
                _ if f.cx.raw_path(d).contains("glam") && glam_const(f, a, b).is_some() => glam_const(f, a, b).unwrap(),
                _ => {
                    f.cx.gap(format!("std const {k}"), q.span());
                    let ts = f.ty(f.tr.node_type(id));
                    if !ts.is_empty() && ts != "()" && !ts.starts_with("view ") && !ts.starts_with('[') { format!("rt.todo<{ts}>(\"{k}\")") } else { format!("rt.todo(\"{k}\")") }
                }
            }
        }
        Res::Def(DefKind::Static { .. }, d) => static_text(f, d),
        _ => "?".into(),
    }
}

/// glam's constants: calls in `rt`, or a unit axis spelled out.
fn glam_const(f: &Fx, a: &str, b: &str) -> Option<String> {
    let call = format!("{a}.{}", b.to_lowercase());
    if f.cx.rt.contains(&call) { return Some(format!("rt.{call}()")); }
    let n: usize = a.strip_prefix("Vec")?.parse().ok()?;
    let (sign, axis) = match b.strip_prefix("NEG_") { Some(x) => ("-", x), None => ("", b) };
    let at = ["X", "Y", "Z", "W"].iter().position(|x| *x == axis).filter(|i| *i < n)?;
    let xs: Vec<String> = (0..n).map(|i| if i == at { format!("{sign}1.0") } else { "0.0".into() }).collect();
    Some(format!("rt.{a}.new({})", xs.join(", ")))
}

fn prec(o: BinOpKind) -> (u8, &'static str) {
    use BinOpKind::*;
    match o { Mul => (12, "*"), Div => (12, "/"), Rem => (12, "%"), Add => (11, "+"), Sub => (11, "-"), Shl => (10, "<<"), Shr => (10, ">>"), BitAnd => (9, "&"), BitXor => (8, "^"), BitOr => (7, "|"), Lt => (6, "<"), Le => (6, "<="), Gt => (6, ">"), Ge => (6, ">="), Eq => (5, "=="), Ne => (5, "!="), And => (3, "&&"), Or => (2, "||") }
}

fn is_lit(e: E<'_>) -> bool {
    match Fx::unblock(e).kind { ExprKind::Lit(_) => true, ExprKind::Unary(UnOp::Neg | UnOp::Not, x) => is_lit(x), ExprKind::Binary(o, a, b) => !o.node.is_comparison() && is_lit(a) && is_lit(b), _ => false }
}

/// 128-bit integers are kept in 64 bits. Plain arithmetic traps when a result does not fit; what would
/// lose bits without a trap has to be refused.
pub fn wide(t: Ty<'_>) -> bool { matches!(t.kind(), ty::Int(ty::IntTy::I128) | ty::Uint(ty::UintTy::U128)) }

pub fn cast(s: &V, from: Ty<'_>, to: Ty<'_>) -> V {
    if wide(to) && !s.s.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        if matches!(from.kind(), ty::Int(_)) && matches!(to.kind(), ty::Uint(_)) { return V::atom(format!("rs.fit_u64({}.to_i64())", s.post())); }
        if matches!(from.kind(), ty::Uint(ty::UintTy::U64 | ty::UintTy::Usize | ty::UintTy::U128)) && matches!(to.kind(), ty::Int(_)) { return V::atom(format!("rs.fit_i64({})", s.at(1))); }
    }
    let (a, b) = (crate::lit::suffix(from), crate::lit::suffix(to));
    if a == b || b.is_empty() { return s.clone(); }
    if matches!(from.kind(), ty::Bool) { return V::bin(format!("if {} {{ 1{b} }} else {{ 0{b} }}", s.at(1)), 0); }
    let digits = s.s.strip_suffix(a).unwrap_or(&s.s);
    if matches!(from.kind(), ty::Uint(_) | ty::Int(_)) && !digits.is_empty() && digits.chars().all(|c| c.is_ascii_digit()) {
        let n: u128 = digits.parse().unwrap_or(0);
        let max = match b { "i8" => 127, "i16" => 32767, "i32" => i32::MAX as u128, "i64" => i64::MAX as u128, "u8" => 255, "u16" => 65535, "u32" => u32::MAX as u128, "u64" => u64::MAX as u128, _ => u128::MAX };
        if n > max {
            let w = match b { "i8" | "u8" => 8, "i16" | "u16" => 16, "i32" | "u32" => 32, _ => 64 };
            let m = n & ((1u128 << w) - 1);
            return if b.starts_with('i') && m >> (w - 1) == 1 { V::bin(format!("-{}{b}", (1u128 << w) - m), 90) } else { V::atom(format!("{m}{b}")) };
        }
        return V::atom(format!("{digits}{}{b}", if to.is_floating_point() { ".0" } else { "" }));
    }
    V::atom(format!("{}.to_{b}()", s.post()))
}

/// Whether a place goes through a call outside its indices.
fn computed(s: &str) -> bool { let mut d = 0; s.chars().any(|c| { match c { '[' => d += 1, ']' => d -= 1, _ => {} } d == 0 && c == '(' }) }

impl<'a, 'tcx> Fx<'a, 'tcx> {
    /// `e` as an owned value ready to store, pass by `move` or return.
    pub fn val(&mut self, e: E<'tcx>, typed: bool) -> String {
        let e = Self::unblock(e);
        let t = self.aty(e);
        if let ty::Ref(_, u, m) = t.kind() {
            if m.is_mut() {
                if !matches!(u.kind(), ty::Slice(_) | ty::Str) { return self.mut_val(e, u, typed); }
                let x = crate::pat::strip(self, e);
                if let ExprKind::Path(_) = x.kind { let v = self.ex(x, typed); if let Some(b) = v.s.strip_suffix("[0]") { return b.to_string(); } if matches!(u.kind(), ty::Slice(_)) { return v.s; } }
                let p = match crate::slot::place_mut(self, x) { Some(p) => p, None => { let v = self.ex(x, typed); if !v.place { return v.s; } v.s } };
                if matches!(u.kind(), ty::Slice(_)) { return if self.k(self.ety(x)) == K::Vec { format!("{p}.view_of_mut()") } else { p }; }
                if let Some(b) = p.strip_suffix("[0]") { if b.contains("slot") || b.contains("vals") { return b.to_string(); } }
                if p.ends_with(']') { let i = open(&p); let (b, ix) = (&p[..i], &p[i + 1..p.len() - 1]); return format!("{b}.slice_mut({ix}, {ix} + 1)"); }
                return self.todo("reference to a field as a value", e).s;
            }
            if matches!(u.kind(), ty::Slice(_)) { let x = self.ex(e, typed); let st = crate::pat::strip(self, e); if self.k(self.ety(st)) == K::Vec && x.place { return format!("{}.view_of()", x.post()); } return x.at(1); }
            return self.ex(e, typed).at(1);
        }
        let v = self.ex(e, typed);
        if v.seq == 9 { return format!("rs.opt_slice(mut {})", v.s); }
        if v.seq == 8 { return self.todo("mutable reference in a Result", e).s; }
        let slice_idx = matches!(Self::unblock(e).kind, ExprKind::Index(b, _, _) if self.k(self.ety(b)) == K::Slice && matches!(Self::unblock(b).kind, ExprKind::Path(hir::QPath::Resolved(_, p)) if matches!(p.res, Res::Local(_))));
        if matches!(t.kind(), ty::Param(_)) && v.place && v.s.contains(['[', '.']) && !(self.copy(t) && slice_idx) { return format!("{}.clone()", v.post()); }
        if self.copy(t) || !v.place || t.is_never() { return v.at(1); }
        if v.view && self.ty(t).starts_with("fn(") || self.ty(t).starts_with("fn(") && v.s.chars().all(|c| c.is_alphanumeric() || c == '_') { return v.s; }
        if v.view || self.cx.rust_copy(t, self.env) { return crate::call::own(&v); }
        if self.cx.fn_bound(t, self.owner).is_some() { return v.s; }
        // Out of a box: Blood moves no element out of a `Vec`, but it can empty one.
        if let ExprKind::Unary(hir::UnOp::Deref, b) = Self::unblock(e).kind { if self.k(self.ety(b)) == K::Box { if let Some(l) = v.s.strip_suffix("[0]").filter(|l| l.chars().all(|c| c.is_alphanumeric() || c == '_')) { return format!("rs.back(move {l})"); } } }
        format!("move {}", v.s)
    }

    /// `e` for a field or element, which keep borrowed text as their own copy.
    pub fn stored(&mut self, e: E<'tcx>, typed: bool) -> String {
        // `&mut closure` as `&mut dyn FnMut`: a one-item list of the function.
        if let ExprKind::AddrOf(_, m, x) = Self::unblock(e).kind { if m.is_mut() { if let ExprKind::Path(ref q) = Self::unblock(x).kind { if let Res::Local(id) = self.tr.qpath_res(q, Self::unblock(x).hir_id) { if self.closures.contains_key(&id) {
            let to = self.aty(e);
            let own = matches!(self.cx.tcx.upvars_mentioned(self.closures[&id].def_id), None) || self.cx.tcx.upvars_mentioned(self.closures[&id].def_id).is_some_and(|u| u.is_empty());
            let c = if own { self.fn_value(x, to.peel_refs()).unwrap_or_else(|| self.op(x, false)) } else { self.todo("closure that borrows, in a field", e) };
            let ts = self.ty(to.peel_refs());
            let n = self.t("lent");
            self.emit(format!("let {n}: Vec<{ts}> = [{}]", c.s));
            self.opened(n.clone(), "()".into());
            return format!("{n}.slice_mut(0, 1)");
        } } } } }
        let t = self.aty(e);
        if matches!(t.kind(), ty::Ref(_, _, m) if !m.is_mut()) && self.k(t) == K::Str { let v = self.ex(e, true); return crate::call::own_str(&v); }
        if let ty::Ref(r, u, m) = t.kind() { if r.is_static() && !m.is_mut() && matches!(u.kind(), ty::Adt(..)) && !self.copy(u) { let v = self.ex(e, true); return crate::call::own(&v); } }
        if let (ty::Ref(_, u, m), ExprKind::Path(_) | ExprKind::Field(..) | ExprKind::Index(..) | ExprKind::MethodCall(..)) = (t.kind(), &crate::pat::strip(self, e).kind) { if !m.is_mut() && matches!(u.kind(), ty::Slice(_)) { let x = crate::pat::strip(self, e); let v = self.ex(x, true); return if is_blood_vec(self, x) { crate::call::own(&v) } else { format!("{}.to_vec()", v.post()) }; } }
        // `Some(text)` keeps its own text too.
        if self.cx.kind(t) == K::Opt { if let ExprKind::Call(c, [x]) = Self::unblock(e).kind { if matches!(c.kind, ExprKind::Path(QPath::Resolved(_, p)) if matches!(p.res, Res::Def(DefKind::Ctor(..), _))) && self.ety(c).is_fn() && self.aty(x).is_ref() && matches!(self.k(self.aty(x)), K::Str | K::Slice) { return format!(".Some({})", self.stored(x, typed)); } } }
        if self.cx.kind(t) == K::Opt && self.ty(t) == "Option<view str>" { let v = self.ex(e, true); return if v.s == ".None" || v.s.ends_with(".next()") { v.s } else { format!("rs.opt_own({})", v.s) }; }
        let s = self.val(e, typed);
        if matches!(t.kind(), ty::Param(_)) && self.copy(t) && self.cx.conv_bound(t, self.owner).is_none() && self.cx.fn_bound(t, self.owner).is_none() && !s.is_empty() && s.chars().all(|c| c.is_alphanumeric() || c == '_') && !s.chars().next().unwrap().is_ascii_digit() {
            return format!("{s}.clone()");
        }
        s
    }

    /// The expression with its automatic dereferences applied.
    pub fn ex(&mut self, e: E<'tcx>, typed: bool) -> V {
        let mut t = self.ety(e);
        let adj = self.tr.expr_adjustments(e);
        if let Some(a) = adj.last() { if let Adjust::Pointer(p) = &a.kind {
            let to = self.cx.norm(a.target, self.env);
            let x = match p {
                ty::adjustment::PointerCoercion::Unsize if self.cx.kind(to) == K::Box => match Self::unblock(e).kind { ExprKind::Call(_, [x]) => Some(x), _ => None },
                ty::adjustment::PointerCoercion::Unsize => None,
                _ => Some(e),
            };
            if let (Some(x), Some(c)) = (x, self.cx.callable(to)) { if let Some(v) = self.fn_value(x, c) { return v; } }
        } }
        if let Some(a) = adj.last() { if let (Adjust::Pointer(ty::adjustment::PointerCoercion::Unsize), K::Rc) = (&a.kind, self.cx.kind(self.cx.norm(a.target, self.env))) { let had = adj.len() == 1 && matches!(t.kind(), ty::Adt(_, a) if matches!(a.types().next().map(|t| t.kind()), Some(ty::Dynamic(..)))); if !had { let to = self.cx.norm(a.target, self.env); if let Some(v) = self.rc_dyn(e, t, to) { return v; } } } }
        let mut v = self.raw(e, typed);
        for a in self.tr.expr_adjustments(e) {
            if let Adjust::Deref(_) = a.kind { v = self.deref(v, t, e); }
            let to = self.cx.norm(a.target, self.env);
            if let Adjust::Pointer(ty::adjustment::PointerCoercion::Unsize) = a.kind { v = self.unsize(v, t, to); }
            t = to;
        }
        v
    }

    /// The function `x` as a value of the enum its type `to` becomes.
    pub fn fn_value(&mut self, x: E<'tcx>, to: Ty<'tcx>) -> Option<V> {
        let en = self.cx.stored_fn(to, self.env)?;
        let mut x = Self::unblock(x);
        while let ExprKind::Cast(y, _) = x.kind { x = Self::unblock(y); }
        let c = match x.kind {
            ExprKind::Closure(c) => Some(c),
            ExprKind::Path(ref q) => match self.tr.qpath_res(q, x.hir_id) {
                Res::Local(id) => self.closures.get(&id).copied(),
                Res::Def(DefKind::Fn | DefKind::AssocFn, d) => { let d = self.landed(d, x.hir_id); return Some(crate::call::lift_fn(self, x, d, en)); }
                _ => None,
            },
            _ => None,
        }?;
        self.lift_to = Some(en);
        let s = crate::call::closure_lit(self, c);
        self.lift_to = None;
        Some(V::atom(s))
    }

    /// The impl's function when a path names a trait's.
    fn landed(&self, d: DefId, at: hir::HirId) -> DefId {
        if self.cx.tcx.trait_of_assoc(d).is_none() { return d; }
        let a = self.inst_args(self.tr.node_args(at));
        match ty::Instance::try_resolve(self.cx.tcx, self.env, d, a) { Ok(Some(i)) => i.def_id(), _ => d }
    }

    /// `Box<T>` to `Box<dyn Trait>`: the box moves into the enum.
    fn unsize(&mut self, v: V, from: Ty<'tcx>, to: Ty<'tcx>) -> V {
        let (ty::Adt(_, a), ty::Adt(_, b), K::Box) = (from.kind(), to.kind(), self.cx.kind(to)) else { return v };
        let (s, d) = (a.types().nth(0).unwrap(), b.types().nth(0).unwrap());
        if self.cx.dyn_trait(d).is_none() || matches!(s.kind(), ty::Dynamic(..)) { return v; }
        if matches!(s.kind(), ty::Param(_)) { let r = self.cx.gap("generic value as dyn Trait", rustc_span::DUMMY_SP); return V::atom(format!("rt.todo<{}>({})", self.ty(to), crate::lit::str_lit(&r))); }
        let dt = self.ty(d);
        if dt == "rt.Opaque" { let r = self.cx.gap("dyn generic trait", rustc_span::DUMMY_SP); return V::atom(format!("rt.todo<rt.Opaque>({})", crate::lit::str_lit(&r))); }
        let x = if v.place { format!("move {}", v.s) } else { v.at(1) };
        V::atom(format!("{dt}.{}({x})", self.cx.dyn_variant(s, self.env)))
    }

    /// `Rc::new(x)` where `Rc<dyn Trait>` is wanted.
    fn rc_dyn(&mut self, e: E<'tcx>, _from: Ty<'tcx>, to: Ty<'tcx>) -> Option<V> {
        let ty::Adt(_, b) = to.kind() else { return None };
        let d = self.cx.shared_ty(b.types().nth(0).unwrap());
        if matches!(d.kind(), ty::Dynamic(..)) && self.cx.dyn_trait(d).is_none() {
            // A shared closure becomes a value of the enum its type is lifted to.
            let ExprKind::Call(_, [x]) = Self::unblock(e).kind else { return None };
            let v = self.fn_value(x, d)?;
            let a = self.cx.arena(to, self.env);
            return Some(V::atom(format!("cx.{a}.insert({})", v.at(1))));
        }
        self.cx.dyn_trait(d)?;
        if let ty::Adt(_, a) = _from.kind() { if matches!(self.cx.shared_ty(a.types().next()?).kind(), ty::Dynamic(..)) { return None; } }
        let ExprKind::Call(_, [x]) = Self::unblock(e).kind else { return Some(self.todo(format!("Rc<T> to Rc<dyn Trait>: {_from}"), e)) };
        if !matches!(self.cx.short(self.cx.callee(self.tr, Self::unblock(e))?).as_str(), "Rc::new" | "Arc::new") { return Some(self.todo(format!("Rc<T> to Rc<dyn Trait>: {_from}"), e)); }
        let s = self.cx.shared_ty(self.ety(x));
        if matches!(s.kind(), ty::Closure(..)) { return Some(self.todo("closure as dyn Trait", e)); }
        let v = self.val(x, false);
        let a = self.cx.arena(to, self.env);
        Some(V::atom(format!("cx.{a}.insert({}.{}([{v}]))", self.ty(d), self.cx.dyn_variant(s, self.env))))
    }

    fn deref(&mut self, v: V, t: Ty<'tcx>, e: E<'tcx>) -> V {
        match self.cx.kind(t) {
            K::Box if crate::types::is_writer(self.cx, t) => v,
            K::Box if !matches!(self.ty(t.peel_refs()).as_str(), "str") && self.ty(t.peel_refs()).starts_with("Vec<") => V { seq: 1, ..V::place(format!("{}[0]", v.post())) },
            K::Rc | K::Weak => { let _ = e; let a = self.cx.arena(t, self.env); V::place(format!("cx.{a}.at({})", v.s)).viewed() }
            K::Other if matches!(t.kind(), ty::Adt(a, _) if self.cx.ours(a.did())) => {
                if let Some(n) = self.cx.deref_field(t) {
                    if let Some(fld) = n.strip_prefix("@rc:") {
                        let mut ft = self.inst_ty(t);
                        for seg in fld.split('.') {
                            if let ty::Adt(a, args) = ft.peel_refs().kind() {
                                if let Some(fd) = a.all_fields().find(|f| crate::cx::field(f.name.as_str()) == seg) {
                                    ft = self.cx.norm(fd.ty(self.cx.tcx, args).skip_norm_wip(), self.env);
                                }
                            }
                        }
                        let ar = self.cx.arena(ft, self.env);
                        return V::place(format!("cx.{ar}.at({}.{fld})", v.post())).viewed();
                    }
                    return V { view: v.view, ..V::place(format!("{}.{n}", v.post())) };
                }
                let cx_arg = if self.cx.deref_impl(t).is_some_and(|dd| self.cx.needs_cx.borrow().contains(&dd)) { "mut cx" } else { "" };
                V { place: true, ..V::atom(format!("{}.deref({cx_arg})", v.post())) }.viewed()
            }
            _ => v,
        }
    }

    fn raw(&mut self, e: E<'tcx>, typed: bool) -> V {
        let n = self.opens.len();
        let v = self.raw_in(e, typed);
        if self.opens.len() <= n || matches!(e.kind, ExprKind::Path(_) | ExprKind::Field(..) | ExprKind::Index(..) | ExprKind::Unary(UnOp::Deref, _) | ExprKind::AddrOf(..) | ExprKind::DropTemps(_)) { return v; }
        let t = self.ety(e);
        if self.borrowy(t) || v.seq > 7 { return v; }
        self.close_into(n, v, t)
    }

    fn raw_in(&mut self, e: E<'tcx>, typed: bool) -> V {
        if !matches!(e.kind, ExprKind::Call(..) | ExprKind::MethodCall(..)) { self.unused = false; }
        let unused = std::mem::take(&mut self.unused);
        if let Some(v) = crate::macros::expr(self, e, !unused) { return v; }
        self.unused = unused;
        match e.kind {
            ExprKind::DropTemps(x) | ExprKind::Type(x, _) | ExprKind::Use(x, _) => self.ex(x, typed),
            ExprKind::Lit(l) => { let t = self.ety(e); V::atom(crate::lit::lit(&l.node, t.peel_refs(), typed)) }
            ExprKind::Path(ref q) => self.path(q, e, typed),
            ExprKind::Field(b, n) => {
                let v = self.ex(b, false);
                // A call that answers `&mut T` answers `[T]`: name it to reach the item.
                let v = if !v.place && matches!(crate::pat::strip(self, b).kind, ExprKind::MethodCall(..) | ExprKind::Call(..)) && matches!(self.ety(b).kind(), ty::Ref(_, u, m) if m.is_mut() && !matches!(u.kind(), ty::Slice(_) | ty::Str)) && !v.s.ends_with(']') { let n = self.t("slot"); self.emit(format!("let {n} = {}", v.at(1))); V { seq: 3, ..V::place(format!("{n}[0]")) } } else { v };
                let bt = self.aty(b).peel_refs();
                let n = if bt.is_adt() { field(n.as_str()) } else { n.to_string() };
                if !v.parts.is_empty() { return v.parts[n.trim_start_matches('f').parse::<usize>().unwrap_or(0)].clone(); }
                if let ty::Adt(a, _) = bt.kind() { if !self.cx.ours(a.did()) { return self.std_field(v, bt, &n, e); } }
                let view = self.cx.elem(self.ety(e), self.env).starts_with("view ") && self.ety(e).is_ref();
                // A field that holds `&mut T` holds `[T]`.
                if let ty::Ref(_, u, m) = self.ety(e).kind() { if m.is_mut() && !matches!(u.kind(), ty::Slice(_) | ty::Str) { return V { seq: 3, ..V::place(format!("{}.{n}[0]", v.post())) }; } }
                V { s: format!("{}.{n}", v.post()), p: 100, view, place: true, ..V::default() }
            }
            ExprKind::Index(b, i, _) => self.index(b, i, e),
            ExprKind::Unary(o, x) => self.unary(o, x, e, typed),
            ExprKind::Binary(o, a, b) => self.binary(o.node, a, b, e, typed),
            ExprKind::Assign(a, b, _) => {
                if let ExprKind::Call(g, xs) = crate::pat::strip(self, a).kind { if self.cx.setter(self.ety(g)) {
                    let n = self.val(b, true);
                    let v = self.op(g, false);
                    let mut ats: Vec<String> = xs.iter().map(|x| crate::call::arg(self, x, Some(self.ety(x)), None)).collect();
                    ats.push(n);
                    return V::bin(format!("{}({})", v.post(), ats.join(", ")), 0);
                } }
                let v = if matches!(crate::pat::strip(self, a).kind, ExprKind::Field(..) | ExprKind::Index(..)) || matches!(a.kind, ExprKind::Path(QPath::Resolved(_, p)) if matches!(p.res, Res::Local(id) if self.own_local(id))) { self.stored(b, true) } else { self.val(b, true) };
                let l = self.lhs(a);
                if l.starts_with("rt.todo") { return V::bin(format!("let _ = {v}\n{l}"), 0); }
                V::bin(format!("{l} = {v}"), 0)
            }
            ExprKind::AssignOp(o, a, b) => self.assign_op(o.node.into(), a, b, e),
            ExprKind::Cast(x, _) => {
                // `Rc::as_ptr(x) as .. as u64` only serves as an identity.
                if self.ety(e).is_integral() { let mut b = x; while let ExprKind::Cast(y, _) | ExprKind::DropTemps(y) = b.kind { b = y; } if let ExprKind::Call(_, [r]) = b.kind { if self.cx.callee(self.tr, b).is_some_and(|d| matches!(self.cx.short(d).as_str(), "Rc::as_ptr" | "Arc::as_ptr")) { let v = self.ex(crate::pat::strip(self, r), false); let v = V::atom(format!("{}.bits()", v.post())); let u = self.cx.tcx.types.u64; return cast(&v, u, self.ety(e)); } } }
                let (from, to) = (self.aty(x), self.ety(e));
                if self.cx.kind(to) == K::Rc { return match self.rc_dyn(x, from, to) { Some(v) => v, None => self.ex(x, typed) }; }
                if self.cx.kind(to) == K::Box { let v = self.ex(x, typed); return self.unsize(v, from, to); }
                if self.cx.kind(from) == K::Ordering { let v = self.ex(x, false); return cast(&V::atom(format!("rs.cmp_int({})", v.at(1))), self.cx.tcx.types.i32, to); }
                if from.is_enum() && matches!(from.kind(), ty::Adt(a, _) if self.cx.ours(a.did())) { let v = self.ex(x, false); return cast(&V::atom(format!("{}.discr()", v.post())), self.cx.tcx.types.i64, to); }
                if matches!(to.kind(), ty::FnPtr(..)) { if let Some(v) = self.fn_value(x, to) { return v; } }
                if matches!(from.kind(), ty::FnDef(..) | ty::Closure(..) | ty::FnPtr(..)) || from.is_raw_ptr() || to.is_raw_ptr() { return if from.is_raw_ptr() || to.is_raw_ptr() { self.todo("raw pointer cast", e) } else { self.ex(x, typed) }; }
                let v = self.ex(x, false);
                cast(&v, from, to)
            }
            ExprKind::Tup([]) => V::atom("()"),
            ExprKind::Tup(es) => { let ps: Vec<String> = es.iter().map(|x| self.nested(|f| V::bin(f.stored(x, typed), 1)).s).collect(); V::atom(format!("({})", ps.join(", "))) }
            ExprKind::Array(es) => { let ps: Vec<String> = es.iter().enumerate().map(|(i, x)| self.nested(|f| V::bin(f.stored(x, typed || i > 0), 1)).s).collect(); V::atom(format!("[{}]", ps.join(", "))) }
            ExprKind::Repeat(x, _) => {
                let n = match self.ety(e).kind() { ty::Array(_, n) => n.try_to_target_usize(self.cx.tcx).unwrap_or(0), _ => 0 };
                let v = self.val(x, typed);
                let t = self.ety(x);
                if n > 0 && n <= 64 && !self.copy(t) { return V::atom(format!("[{}]", vec![v; n as usize].join(", "))); }
                V::atom(if n == 0 { "[]".into() } else { format!("[{v}; {n}]") })
            }
            ExprKind::Struct(q, fs, tail) => self.struct_(q, fs, tail, e),
            ExprKind::Call(c, args) => self.call(c, args, e, typed),
            ExprKind::MethodCall(_, r, args, _) => self.method(r, args, e, typed),
            ExprKind::AddrOf(_, _, x) => {
                let x = Self::unblock(x);
                if let (ExprKind::Array(es), ty::Array(..)) = (&x.kind, self.ety(x).kind()) { if es.is_empty() { return V::atom("[]"); } }
                self.ex(x, typed)
            }
            ExprKind::Let(..) => { let s = self.cond(e); V::bin(s, 3) }
            ExprKind::If(c, a, b) => { let d = if self.ety(e).is_unit() { Dst::Unit } else { Dst::Val }; let s = self.if_text(c, a, b, d); V::bin(s, 0) }
            ExprKind::Match(s, arms, hir::MatchSource::TryDesugar(_)) => self.try_(s, arms, e),
            ExprKind::Match(s, arms, hir::MatchSource::Normal | hir::MatchSource::Postfix) => { let s = crate::pat::match_text(self, s, arms, if self.ety(e).is_unit() { Dst::Unit } else { Dst::Val }, e); V::bin(s, 0) }
            ExprKind::Block(b, None) => {
                if b.stmts.is_empty() { if let Some(x) = b.expr { return self.ex(x, typed); } }
                let d = if self.ety(e).is_unit() { Dst::Unit } else { Dst::Val };
                let s = self.body(|f| f.block(b, d));
                V::bin(format!("{{\n{s}\n}}"), 0)
            }
            ExprKind::Loop(..) | ExprKind::Match(..) => {
                if self.ety(e).is_unit() || self.ety(e).is_never() { self.tail(e, Dst::Unit); return V::atom("()"); }
                let s = self.body(|f| f.tail(e, Dst::Val));
                if s.contains("\nlet ") || s.starts_with("let ") { V::bin(format!("{{\n{s}\n}}"), 0) } else { V::bin(s, 0) }
            }
            ExprKind::Ret(_) | ExprKind::Break(..) | ExprKind::Continue(_) => {
                let s = self.body(|f| f.tail(e, Dst::Unit));
                if s.contains('\n') { V::bin(format!("{{\n{s}\n}}"), 0) } else { V::bin(s, 0) }
            }
            ExprKind::Closure(c) => {
                // Captures stay names: closure conversion runs over the output.
                V::atom(crate::call::closure_lit(self, c))
            }
            ExprKind::Block(_, Some(_)) => self.todo("labelled block", e),
            ExprKind::ConstBlock(b) => { let b = self.cx.tcx.hir_body(b.body); self.ex(b.value, typed) }
            _ => self.todo("expression kind", e),
        }
    }

    pub fn lhs(&mut self, a: E<'tcx>) -> String {
        let x = crate::pat::strip(self, a);
        if let ExprKind::Tup(_) | ExprKind::Struct(..) = x.kind { return self.todo("destructuring assignment", a).s; }
        if let ExprKind::Path(ref q) = x.kind { if matches!(self.tr.qpath_res(q, x.hir_id), Res::Err) { return "_".into(); } }
        if let Some(p) = crate::slot::place_mut(self, x) { return p; }
        let v = self.ex(x, false);
        if !v.place && self.ety(x).ref_mutability().is_some_and(|m| m.is_mut()) { let n = self.t("slot"); self.emit(format!("let {n} = {}", v.at(1))); return format!("{n}[0]"); }
        if !v.place { return self.todo("assignment to a computed place", a).s; }
        let s = crate::facts::writable(&v.s);
        // A call that answers a slice needs a name before its item can be written.
        if s.starts_with("cx.rc_") || !computed(&s) { return s; }
        let mut d = 0;
        let mut at = None;
        for (i, c) in s.char_indices() { match c { '[' | '(' | '{' => d += 1, ']' | '}' => d -= 1, ')' => { d -= 1; if d == 0 { at = Some(i + 1); } } _ => {} } }
        match at { Some(i) if s[i..].starts_with('[') => { let n = self.t("slot"); self.emit(format!("let {n} = {}", &s[..i])); format!("{n}{}", &s[i..]) } _ => s }
    }

    fn std_field(&mut self, v: V, t: Ty<'tcx>, n: &str, e: E<'tcx>) -> V {
        match self.cx.kind(t) { K::Range => V::place(format!("{}.{}", v.post(), n)), _ if matches!(self.cx.tcx.crate_name(t.ty_adt_def().unwrap().did().krate).as_str(), "glam") => V::place(format!("{}.{n}", v.post())), _ => self.todo(format!("field of std type {t}"), e) }
    }

    fn path(&mut self, q: &QPath<'tcx>, e: E<'tcx>, typed: bool) -> V {
        let tcx = self.cx.tcx;
        match self.tr.qpath_res(q, e.hir_id) {
            Res::Local(id) => match self.locals.get(&id) {
                Some(l) => l.v.clone(),
                None => if let Some(c) = self.closures.get(&id).copied() { let u = tcx.upvars_mentioned(c.def_id).is_none_or(|u| u.is_empty()); if u { V::atom(crate::call::closure_lit(self, c)) } else { self.todo("closure variable as a value", e) } } else { self.todo("unbound local", e) },
            },
            Res::Def(DefKind::Ctor(CtorOf::Variant, CtorKind::Const), d) => {
                let v = tcx.parent(d);
                if self.k(self.ety(e)) == K::Opt { return V::atom(if typed { ".None".to_string() } else { format!("{}.None", self.ty(self.ety(e))) }); }
                match variant_path_opt(self, v) {
                    Some(p) => V::atom(p),
                    None => self.todo(format!("foreign enum {}::{}", tcx.item_name(tcx.parent(v)), tcx.item_name(v)), e),
                }
            }
            Res::Def(DefKind::Ctor(CtorOf::Struct, CtorKind::Const), d) => { if !self.cx.ours(d) { return V::atom("()"); } V::atom(format!("{} {{}}", self.cx.qual(tcx.parent(d)))) }
            Res::SelfCtor(_) => { let t = self.ety(e); V::atom(format!("{} {{}}", self.ty(t))) }
            Res::Def(DefKind::Const | DefKind::AssocConst, _) => { let s = path_text(self, q, e.hir_id); V { place: !s.ends_with(')') && !self.copy(self.ety(e)), ..V::atom(s) } }
            Res::Def(DefKind::Static { .. }, d) => { let s = static_text(self, d); let v = V::place(s); if self.k(self.ety(e)) == K::Once { return v; } v }
            Res::Def(DefKind::Fn | DefKind::AssocFn, d) if self.cx.ours(d) => V::atom(self.cx.qual(d)),
            Res::Def(DefKind::Fn | DefKind::AssocFn, d) => { let k = self.cx.short(d); if self.cx.sig(d).inputs().len() == 1 { if let Some(v) = crate::stdmap::by_value(self, &k, &[V::place("x".to_string()).viewed()]) { return V::atom(format!("{{ x => {} }}", v.at(0))); } } self.todo(format!("std function as value: {k}"), e) }
            Res::Def(DefKind::ConstParam, _) => self.todo("const generic as a value", e),
            r => self.todo(format!("path {}", r.descr()), e),
        }
    }

    fn index(&mut self, b: E<'tcx>, i: E<'tcx>, e: E<'tcx>) -> V {
        if let Some(d) = self.tr.type_dependent_def_id(e.hir_id) {
            let bt = self.aty(b).peel_refs();
            if let ty::Adt(a, _) = bt.kind() { if self.cx.ours(a.did()) {
                let v = self.ex(b, false);
                let it = self.aty(i);
                let iv = self.op(i, false);
                let mut meth = None;
                let args = self.cx.tcx.erase_and_anonymize_regions(self.tr.node_args(e.hir_id));
                if let Ok(Some(inst)) = ty::Instance::try_resolve(self.cx.tcx, self.env, d, args) {
                    if self.cx.ours(inst.def_id()) {
                        meth = Some(self.cx.name(inst.def_id()).1.rsplit('.').next().unwrap().to_string());
                    }
                }
                let call_name = meth.unwrap_or_else(|| format!("index_{}", self.cx.type_tag(it)));
                return V { place: true, ..V::atom(format!("{}.{call_name}({})", v.post(), iv.s)) }.viewed();
            } }
        }
        // Collapse `arr[lo..hi][idx]` into `arr[lo + idx]` (or `arr[idx]`) so it stays a direct place.
        let bx = crate::pat::strip(self, b);
        if let ExprKind::Index(inner_b, inner_i, _) = bx.kind {
            if self.tr.type_dependent_def_id(bx.hir_id).is_none() && self.cx.kind(self.ety(i)) != K::Range {
                if let Some((lo, _hi)) = self.range(inner_i) {
                    let v = { let x = crate::pat::strip(self, inner_b); self.ex(x, false) };
                    let k = self.k(self.aty(inner_b));
                    let iv = self.op(i, true);
                    let idx = if lo.is_empty() || lo == "0" {
                        if iv.p == 0 { format!("({})", iv.s) } else { iv.s }
                    } else {
                        format!("{lo} + {}", iv.at(12))
                    };
                    if let ty::Ref(_, u, m) = self.ety(e).kind() { if m.is_mut() && !matches!(u.kind(), ty::Slice(_) | ty::Str) { return V { seq: 3, ..V::place(format!("{}[{idx}][0]", v.post())) }; } }
                    return V { seq: match k { K::Vec if self.ty(self.aty(inner_b).peel_refs()).starts_with("Vec<") => 1, K::Slice | K::Array => 2, _ => 0 }, ..V::place(format!("{}[{idx}]", v.post())) };
                }
            }
        }
        let v = self.ex(bx, false);
        let k = self.k(self.aty(b));
        if matches!(k, K::Map | K::BMap) { let i = crate::call::arg_ref(self, i); return V { place: true, ..V::atom(format!("rs.{}({}, {i})", if k == K::Map { "at" } else { "bat" }, v.s)) }.viewed(); }
        if self.ty(self.aty(b).peel_refs()) == "rt.Opaque" { return self.todo("index into foreign type", e); }
        if let Some((lo, hi)) = self.range(i) { return V { place: true, ..V::atom(format!("{}[{lo}..{hi}]", v.post())) }; }
        if self.k(self.aty(i)) == K::Range {
            let rv = self.op(i, false);
            let rn = if rv.place { rv.s } else { let n = self.t("rng"); self.emit(format!("let {n} = {}", rv.at(1))); n };
            return V { place: true, ..V::atom(format!("{}[{rn}.start..{rn}.end]", v.post())) };
        }
        // A constant is its own place.
        let v = if !v.place && matches!(crate::pat::strip(self, b).kind, ExprKind::Path(_)) && v.s.rsplit('.').next().is_some_and(|n| n.starts_with(|c: char| c.is_ascii_uppercase()) && n.chars().all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_')) { V { place: true, ..v } } else { v };
        let v = if !v.place && !v.view && v.parts.is_empty() && matches!(k, K::Vec | K::Slice) && !self.no_let { let n = self.t("xs"); self.emit(format!("let {n} = {}", v.at(1))); V::place(n) } else { v };
        let i = self.op(i, true);
        let i = if i.p == 0 { format!("({})", i.s) } else { i.s };
        if let ty::Ref(_, u, m) = self.ety(e).kind() { if m.is_mut() && !matches!(u.kind(), ty::Slice(_) | ty::Str) { return V { seq: 3, ..V::place(format!("{}[{i}][0]", v.post())) }; } }
        V { seq: match k { K::Vec if self.ty(self.aty(b).peel_refs()).starts_with("Vec<") => 1, K::Slice | K::Array => 2, _ => 0 }, ..V::place(format!("{}[{i}]", v.post())) }
    }

    /// The ends of a range as written, for tests against a value.
    pub fn bounds(&mut self, r: E<'tcx>) -> Option<(Option<V>, Option<V>)> {
        match r.kind {
            ExprKind::Struct(_, fs, _) => { let mut g = |f: &mut Self, n: &[&str]| fs.iter().find(|x| n.contains(&x.ident.as_str())).map(|x| f.op(x.expr, true)); let a = g(self, &["start"]); Some((a, g(self, &["end", "last"]))) }
            ExprKind::Call(_, [a, b]) => { let a = self.op(a, true); Some((Some(a), Some(self.op(b, true)))) }
            _ => { let v = self.op(r, false); Some((Some(V::place(format!("{}.start", v.post()))), Some(V::place(format!("{}.end", v.post()))))) }
        }
    }

    /// Half-open bounds of a range literal.
    pub fn range(&mut self, i: E<'tcx>) -> Option<(String, String)> {
        let i = Self::unblock(i);
        let t = self.ety(i);
        if self.cx.kind(t) != K::Range { return None; }
        let ty::Adt(a, _) = t.kind() else { return None };
        let n = self.cx.tcx.item_name(a.did()).to_string();
        match i.kind {
            ExprKind::Struct(_, fs, _) => {
                let mut g = |f: &mut Self, n: &str| fs.iter().find(|x| x.ident.as_str() == n).map(|x| { let ty = !is_lit(x.expr) || f.copy(f.ety(x.expr)); f.op(x.expr, ty).at(11) }).unwrap_or_default();
                let (lo, hi) = (g(self, "start"), g(self, "end"));
                let hi = if n == "RangeToInclusive" { let e = if !hi.is_empty() { hi } else { g(self, "last") }; format!("{e} + 1") } else { hi };
                Some((lo, hi))
            }
            ExprKind::Call(_, [a, b]) if n == "RangeInclusive" => { let (a, b) = (self.op(a, true), self.op(b, true)); Some((a.at(11), format!("{} + 1", b.at(11)))) }
            ExprKind::Path(_) if n == "RangeFull" => Some((String::new(), String::new())),
            _ => { let v = self.ex(i, false); if !v.place { return None; } Some((format!("{}.start", v.post()), format!("{}.end{}", v.post(), if n == "RangeInclusive" { " + 1" } else { "" }))) }
        }
    }

    fn unary(&mut self, o: UnOp, x: E<'tcx>, e: E<'tcx>, typed: bool) -> V {
        match o {
            UnOp::Deref => {
                let v = self.ex(x, typed);
                let t = self.aty(x);
                self.deref(v, t, x)
            }
            UnOp::Neg | UnOp::Not => {
                if matches!(o, UnOp::Not) && wide(self.ety(e)) { return self.todo("128-bit complement", e); }
                if let Some(d) = self.tr.type_dependent_def_id(e.hir_id) { if !self.ety(x).peel_refs().is_numeric() && !self.ety(x).peel_refs().is_bool() { let v = self.ex(x, false); let n = self.cx.tcx.item_name(d); return V::atom(format!("{}.{n}()", v.post())); } }
                let v = self.op(x, typed);
                let s = if o == UnOp::Neg { "-" } else if self.ety(e).is_bool() { "!" } else { "~" };
                V::bin(format!("{s}{}", v.at(90)), 90)
            }
        }
    }

    fn seq(&self, t: Ty<'tcx>) -> bool { matches!(self.k(t), K::Vec | K::Slice | K::Array) }

    fn binary(&mut self, o: BinOpKind, a: E<'tcx>, b: E<'tcx>, e: E<'tcx>, typed: bool) -> V {
        if o == BinOpKind::Shl && wide(self.ety(a).peel_refs()) { return self.todo("128-bit shift", e); }
        let (p, s) = prec(o);
        let (ta, tb) = (self.ety(a).peel_refs(), self.ety(b).peel_refs());
        if o.is_comparison() {
            let (x, y) = (crate::pat::strip(self, a), crate::pat::strip(self, b));
            let (la, lb) = (is_lit(x), is_lit(y));
            // `opt == Some(text)`
            if let (true, ExprKind::Call(c, [p])) = (matches!(o, BinOpKind::Eq | BinOpKind::Ne) && self.k(ta) == K::Opt, y.kind) {
                if matches!(self.ety(p).kind(), ty::Ref(..)) && self.ety(c).is_fn() {
                    let va = self.ex(x, false);
                    let p = crate::pat::strip(self, p);
                    let vb = self.op(p, true);
                    let n = self.t("x");
                    let va = if va.p == 0 { V::atom(format!("rs.typed<{}>({})", self.ty(ta), va.s)) } else { va };
                    let s = format!("{} is .Some({n}) && {n} == {}", va.at(5), vb.at(6));
                    return if o == BinOpKind::Ne { V::bin(format!("!({s})"), 90) } else { V::bin(s, 3) };
                }
            }
            if matches!(o, BinOpKind::Eq | BinOpKind::Ne) && self.k(ta) == K::Opt && [ta, tb].iter().any(|t| self.ty(*t) == "Option<view str>") {
                let mut side = |x: E<'tcx>, t: Ty<'tcx>| { let v = self.op(x, true); if v.s == ".None" { return v.s; } if self.ty(t) == "Option<str>" || matches!(x.kind, ExprKind::Field(..)) { format!("rs.asr({})", v.s) } else { v.s } };
                let (va, vb) = (side(x, ta), side(y, tb));
                let s = format!("rs.opt_text_eq({va}, {vb})");
                return if o == BinOpKind::Ne { V::bin(format!("!{s}"), 90) } else { V::atom(s) };
            }
            let va = self.ex(x, la && !lb);
            let vb = self.op(y, !lb || !la);
            if matches!(o, BinOpKind::Eq | BinOpKind::Ne) && ta != tb {
                if let (Some(d), ty::Adt(a, _)) = (self.tr.type_dependent_def_id(e.hir_id), ta.kind()) {
                    if self.cx.ours(a.did()) {
                        let args = self.inst_args(self.tr.node_args(e.hir_id));
                        if let Ok(Some(inst)) = ty::Instance::try_resolve(self.cx.tcx, self.env, d, args) {
                            if self.cx.ours(inst.def_id()) {
                                let meth = self.cx.name(inst.def_id()).1.rsplit('.').next().unwrap().to_string();
                                let call = format!("{}.{meth}({})", va.post(), vb.s);
                                return if o == BinOpKind::Ne { V::bin(format!("!{call}"), 90) } else { V::atom(call) };
                            }
                        }
                    }
                }
            }
            if self.seq(ta) && self.seq(tb) && self.k(ta) != self.k(tb) {
                let s = format!("std.slice.eq({}, {})", va.s, vb.s);
                return if o == BinOpKind::Ne { V::bin(format!("!{s}"), 90) } else { V::atom(s) };
            }
            // A bare struct literal would open the block of an `if`.
            let side = |x: E<'tcx>, v: &V| if matches!(x.kind, ExprKind::Struct(..)) || v.s.ends_with('}') && !v.s.starts_with(['(', '{', '"', '[']) { format!("({})", v.s) } else { v.at(p + 1) };
            return V::bin(format!("{} {s} {}", side(x, &va), side(y, &vb)), p);
        }
        if matches!(o, BinOpKind::And | BinOpKind::Or) {
            if o == BinOpKind::And { let s = self.cond(e_and(e)); return V::bin(s, 3); }
            let va = self.ex(a, true);
            let vb = self.nested(|f| V::bin(f.cond(b), 3));
            return V::bin(format!("{} || {}", va.at(2), vb.at(3)), 2);
        }
        if self.k(ta) == K::Str && o == BinOpKind::Add { let x = self.val(a, true); let y = crate::call::arg_ref(self, b); return V::atom(format!("rs.cat({x}, {y})")); }
        let nanos = (self.k(ta) == K::Nanos, self.k(tb) == K::Nanos);
        if nanos.0 || nanos.1 {
            let (va, vb) = (self.ex(a, true), self.op(b, true));
            let i64t = self.cx.tcx.types.i64;
            let (va, vb) = (if nanos.0 { va } else { cast(&va, ta, i64t) }, if nanos.1 { vb } else { cast(&vb, tb, i64t) });
            return V::bin(format!("{} {s} {}", va.at(p), vb.at(p + 1)), p);
        }
        if !(ta.is_numeric() || ta.is_bool() || ta.is_char()) || !(tb.is_numeric() || tb.is_bool()) {
            let d = self.tr.type_dependent_def_id(e.hir_id);
            let n = d.map(|d| self.cx.tcx.item_name(d).to_string()).unwrap_or("op".into());
            let ours = matches!(ta.kind(), ty::Adt(x, _) if self.cx.ours(x.did()));
            let va = self.ex(a, false);
            let vb = self.op(b, false);
            if let Some(m) = self.glam_op(o, ta, tb) { return if m.starts_with('~') { V::atom(format!("{}.{}({})", vb.post(), &m[1..], va.s)) } else { V::atom(format!("{}.{m}({})", va.post(), vb.s)) }; }
            if ours {
                let mut meth = None;
                if let Some(d) = d {
                    let args = self.cx.tcx.erase_and_anonymize_regions(self.tr.node_args(e.hir_id));
                    if let Ok(Some(inst)) = ty::Instance::try_resolve(self.cx.tcx, self.env, d, args) {
                        if self.cx.ours(inst.def_id()) {
                            meth = Some(self.cx.name(inst.def_id()).1.rsplit('.').next().unwrap().to_string());
                        }
                    }
                }
                let call_name = meth.unwrap_or_else(|| {
                    let sfx = if ta == tb { String::new() } else { format!("_{}", self.cx.type_tag(tb)) };
                    format!("{n}{sfx}")
                });
                return V::atom(format!("{}.{call_name}({})", va.post(), vb.s));
            }
            let k = format!("op_{}_{}_{}", self.k_name(ta), n, self.k_name(tb));
            return self.want(&k, vec![va.s, vb.s], &[self.aty(a), self.aty(b)], self.ety(e), e);
        }
        if ta.is_bool() && tb.is_bool() && matches!(o, BinOpKind::BitXor | BinOpKind::BitAnd | BinOpKind::BitOr) {
            let va = self.ex(a, true);
            let vb = self.op(b, true);
            return match o {
                BinOpKind::BitXor => V::bin(format!("{} != {}", va.at(6), vb.at(6)), 5),
                BinOpKind::BitAnd => V::bin(format!("{} && {}", va.at(4), vb.at(4)), 3),
                _ => V::bin(format!("{} || {}", va.at(3), vb.at(3)), 2),
            };
        }
        let (la, lb) = (is_lit(a), is_lit(b));
        if matches!(o, BinOpKind::Shl | BinOpKind::Shr) {
            let va = self.ex(a, typed);
            let vb = self.shift_rhs(b, ta, tb);
            return V::bin(format!("{} {s} {}", va.at(p), vb.at(p + 1)), p);
        }
        let va = self.ex(a, if la { typed || !lb } else { typed });
        let vb = self.op(b, true);
        V::bin(format!("{} {s} {}", va.at(p), vb.at(p + 1)), p)
    }

    pub fn is_glam(&self, t: Ty<'tcx>) -> bool { matches!(t.peel_refs().kind(), ty::Adt(a, _) if self.cx.tcx.crate_name(a.did().krate).as_str() == "glam") }

    /// The `rt` method behind an operator on glam types; `~` swaps the sides.
    fn glam_op(&self, o: BinOpKind, ta: Ty<'tcx>, tb: Ty<'tcx>) -> Option<String> {
        let (ga, gb) = (self.is_glam(ta), self.is_glam(tb));
        if !ga && !gb { return None; }
        let n = match o { BinOpKind::Add => "add", BinOpKind::Sub => "sub", BinOpKind::Mul => "mul", BinOpKind::Div => "div", _ => return None };
        let (own, m) = match (ga, gb) {
            (true, true) if ta == tb => (ta, n.to_string()),
            (true, true) => (ta, format!("{n}_{}", self.k_name(tb))),
            (true, false) => (ta, format!("{n}_f32")),
            _ if matches!(o, BinOpKind::Add | BinOpKind::Mul) => (tb, format!("{n}_f32")),
            _ => return None,
        };
        let ty::Adt(d, _) = own.kind() else { return None };
        if !self.cx.rt.contains(&format!("{}.{m}", self.cx.tcx.item_name(d.did()))) { return None; }
        Some(if ga { m } else { format!("~{m}") })
    }

    fn shift_rhs(&mut self, b: E<'tcx>, ta: Ty<'tcx>, tb: Ty<'tcx>) -> V {
        if is_lit(b) { return self.op(b, true); }
        let v = self.op(b, false);
        if ta == tb { v } else { cast(&v, tb, ta) }
    }

    pub fn k_name(&self, t: Ty<'tcx>) -> String {
        match t.peel_refs().kind() { ty::Adt(a, _) => self.cx.tcx.item_name(a.did()).to_string().to_lowercase(), ty::Slice(_) => "slice".into(), ty::Array(..) => "array".into(), ty::Str => "str".into(), _ => t.peel_refs().to_string().replace(|c: char| !c.is_alphanumeric(), "") }
    }

    /// Calls an `rt` function by derived name, or leaves a stub and a request.
    pub fn want(&mut self, name: &str, args: Vec<String>, ats: &[Ty<'tcx>], ret: Ty<'tcx>, e: E<'tcx>) -> V {
        let cx = self.cx;
        let env = self.env;
        let sig = || {
            let ps: Vec<String> = ats.iter().enumerate().map(|(i, t)| { let p = cx.param(*t, None, env); format!("{}{}: {}", if p.mode.is_empty() { String::new() } else { format!("{} ", p.mode) }, (b'a' + i as u8) as char, p.ty) }).collect();
            format!("({}) -> {}", ps.join(", "), cx.ret(ret, env))
        };
        match cx.rt_fn(name, sig) {
            Some(n) => V { view: self.ty(ret).starts_with("view "), ..V::atom(format!("{n}({})", args.join(", "))) },
            None => self.todo(format!("std: {name}"), e),
        }
    }

    fn assign_op(&mut self, o: BinOpKind, a: E<'tcx>, b: E<'tcx>, e: E<'tcx>) -> V {
        let (ta, tb) = (self.ety(a).peel_refs(), self.ety(b).peel_refs());
        let (_, s) = prec(o);
        if self.k(ta) == K::Str { let y = crate::call::arg_ref(self, b); let l = self.lhs(a); return V::bin(format!("{l}.push({y})"), 0); }
        if !ta.is_numeric() && !ta.is_bool() && self.k(ta) != K::Nanos {
            let r = self.op(b, false);
            let l = self.lhs(a);
            let n = self.tr.type_dependent_def_id(e.hir_id).map(|d| self.cx.tcx.item_name(d).to_string()).unwrap_or("op".into());
            if matches!(ta.kind(), ty::Adt(x, _) if self.cx.ours(x.did())) { return V::bin(format!("{l}.{n}({})", r.s), 0); }
            if let Some(m) = self.glam_op(o, ta, tb) { if !computed(&l) { return V::bin(format!("{l} = {}.{m}({})", V::place(l.clone()).post(), r.s), 0); } }
            return self.todo(format!("std operator {n} on {ta}"), e);
        }
        let r = if matches!(o, BinOpKind::Shl | BinOpKind::Shr) { self.shift_rhs(b, ta, tb) } else { self.op(b, true) };
        let l = collapse_subslice_index(&self.lhs(a));
        if computed(&l) { return self.todo("compound assignment to a computed place", e); }
        if ta.is_bool() {
            return match o {
                BinOpKind::BitAnd => V::bin(format!("{l} = {l} && {}", r.at(4)), 0),
                BinOpKind::BitOr => V::bin(format!("{l} = {l} || {}", r.at(3)), 0),
                BinOpKind::BitXor => V::bin(format!("{l} = {l} != {}", r.at(6)), 0),
                _ => V::bin(format!("{l} {s}= {}", r.at(1)), 0),
            };
        }
        V::bin(format!("{l} {s}= {}", r.at(1)), 0)
    }

    fn struct_(&mut self, q: &QPath<'tcx>, fs: &'tcx [hir::ExprField<'tcx>], tail: hir::StructTailExpr<'tcx>, e: E<'tcx>) -> V {
        let t = self.ety(e);
        let ty::Adt(a, _) = t.kind() else { return self.todo("struct literal", e) };
        if !self.cx.ours(a.did()) {
            return if self.cx.kind(t) == K::Range {
                let r = self.range(e);
                match r {
                    Some((a, b)) => {
                        let a = if a.is_empty() { "0".into() } else { a };
                        let b = if b.is_empty() { "std.u64.MAX".into() } else { b };
                        V::atom(format!("rs.Range {{ start: {a}, end: {b} }}"))
                    }
                    None => self.todo("range value", e),
                }
            } else {
                self.todo(format!("std struct literal {t}"), e)
            };
        }
        let tcx = self.cx.tcx;
        // `Io { 0: x }`, as derive macros write it.
        if a.is_enum() && fs.first().is_some_and(|x| x.ident.as_str() == "0") {
            let Some(d) = self.tr.qpath_res(q, e.hir_id).opt_def_id() else { return self.todo("enum struct literal", e) };
            let d = if matches!(tcx.def_kind(d), DefKind::Ctor(..)) { tcx.parent(d) } else { d };
            let vs: Vec<String> = fs.iter().map(|x| self.stored(x.expr, true)).collect();
            return V::atom(format!("{}({})", variant_path(self, d), vs.join(", ")));
        }
        let name = if a.is_enum() { let d = self.tr.qpath_res(q, e.hir_id).opt_def_id().map(|d| if matches!(tcx.def_kind(d), DefKind::Ctor(..)) { tcx.parent(d) } else { d }); match d { Some(d) if matches!(tcx.def_kind(d), DefKind::Variant) => variant_path(self, d), _ => return self.todo("enum struct literal", e) } } else { self.cx.qual(a.did()) };
        let mut out = vec![];
        for x in fs {
            if self.cx.kind(self.ety(x.expr)) == K::Phantom { continue; }
            let n = field(x.ident.as_str());
            let s = self.nested(|f| V::bin(f.stored(x.expr, true), 1)).s;
            let copied = a.all_fields().any(|f| f.name == x.ident.name && self.cx.static_field(f.did).is_some_and(|t| !self.cx.is_copy(t, self.env)));
            let s = if copied && !s.ends_with(".to_owned()") && !s.starts_with("rs.own(") && !s.starts_with("move ") && !s.starts_with('"') { format!("rs.own({s})") } else { s };
            out.push(if s == n { n } else { format!("{n}: {s}") });
        }
        if let hir::StructTailExpr::Base(b) = tail { let s = self.val(b, true); out.push(format!("..{s}")); }
        let long = out.iter().map(|s| s.len()).sum::<usize>() > 90 || out.iter().any(|s| s.contains('\n'));
        V::atom(if out.is_empty() { format!("{name} {{}}") } else if long { format!("{name} {{\n{},\n}}", out.join(",\n")) } else { format!("{name} {{ {} }}", out.join(", ")) })
    }

    fn call(&mut self, c: E<'tcx>, args: &'tcx [hir::Expr<'tcx>], e: E<'tcx>, typed: bool) -> V {
        let unused = std::mem::take(&mut self.unused);
        let tcx = self.cx.tcx;
        if let ExprKind::Path(ref q) = c.kind {
            match self.tr.qpath_res(q, c.hir_id) {
                Res::Def(DefKind::Ctor(of, _), d) => {
                    let p = tcx.parent(d);
                    if of == CtorOf::Struct && !self.cx.ours(d) { if let [x] = args { if matches!(tcx.item_name(p).as_str(), "Reverse" | "Wrapping") { let s = self.val(x, false); return V::atom(format!("rs.{} {{ f0: {s} }}", tcx.item_name(p))); } } return self.todo(format!("std constructor {}", tcx.item_name(p)), e); }
                    // `Cow` is always the owned form.
                    if of == CtorOf::Variant && matches!(self.ety(e).kind(), ty::Adt(a, _) if tcx.item_name(a.did()).as_str() == "Cow" && !self.cx.ours(a.did())) {
                        if tcx.item_name(p).as_str() == "Owned" { let s = self.val(&args[0], typed); return V::bin(s, 1); }
                        let v = self.ex(&args[0], typed);
                        return if matches!(self.aty(&args[0]).peel_refs().kind(), ty::Slice(_)) { V::atom(format!("{}.to_vec()", v.post())) } else { V::atom(crate::call::own_str(&v)) };
                    }
                    let k = self.k(self.ety(e));
                    let vs: Vec<String> = args.iter().map(|x| self.nested(|f| V::bin(if matches!(k, K::Opt | K::Res) { f.val(x, typed) } else { f.stored(x, true) }, 1)).s).collect();
                    if of == CtorOf::Struct { return V::atom(format!("{} {{ {} }}", self.cx.qual(p), vs.iter().enumerate().map(|(i, s)| format!("f{i}: {s}")).collect::<Vec<_>>().join(", "))); }
                    let n = if matches!(k, K::Opt | K::Res) { if typed { format!(".{}", tcx.item_name(p)) } else { format!("{}.{}", self.ty(self.ety(e)), tcx.item_name(p)) } } else { match variant_path_opt(self, p) { Some(vp) => vp, None => return self.todo(format!("foreign enum {}::{}", tcx.item_name(tcx.parent(p)), tcx.item_name(p)), e) } };
                    // An enum owns what a `&mut` payload names while it lives.
                    if let ([x], [s]) = (args, vs.as_slice()) { if of == CtorOf::Variant && self.cx.ours(p) && enum_owns(self.aty(x)) {
                        let l = s.strip_suffix(".slice_mut(0, 1)").map(|l| l.to_string());
                        let Some(l) = l else { return V::atom(format!("{n}([{}])", self.todo("`&mut` payload that is no loan", x).s)) };
                        let ts = self.ty(self.ety(e));
                        let h = self.t("held");
                        self.emit(format!("let {h}: {ts} = {n}(move {l})"));
                        let v = n.rsplit('.').next().unwrap();
                        self.opened(h.clone(), format!("match std.mem.replace(mut {h}, {}) {{\n.{v}(v) => {l} = v\n_ => rt.panic<()>(\"payload\")\n}}", self.cx.hole(self.ety(e), self.env).unwrap_or_default()));
                        return V::place(h);
                    } }
                    return V::atom(format!("{n}({})", vs.join(", ")));
                }
                Res::SelfCtor(_) => {
                    let vs: Vec<String> = args.iter().enumerate().map(|(i, x)| { let s = self.stored(x, true); format!("f{i}: {s}") }).collect();
                    let ty::Adt(a, _) = self.ety(e).kind() else { return self.todo("Self constructor", e) };
                    return V::atom(format!("{} {{ {} }}", self.cx.qual(a.did()), vs.join(", ")));
                }
                Res::Def(DefKind::Fn | DefKind::AssocFn, d) => {
                    if self.cx.ours(d) { return self.ours_v(e, d); }
                    let k = self.cx.short(d);
                    self.unused = unused;
                    return crate::stdmap::call(self, e, d, &k, None, args, typed);
                }
                Res::Local(id) => {
                    if let Some(cl) = self.closures.get(&id).copied() {
                        let ps = self.cx.tcx.hir_body(cl.body).params;
                        let vs: Vec<V> = args.iter().enumerate().map(|(i, a)| {
                            if let (ExprKind::Closure(c2), Some(pid)) = (Self::unblock(a).kind, ps.get(i).and_then(|p| crate::lend::simple(p.pat))) { self.closures.insert(pid, c2); return V::atom("()"); }
                            self.ex(a, false)
                        }).collect();
                        return self.nested(|f| crate::call::apply(f, cl, vs));
                    }
                }
                _ => {}
            }
        }
        if let ExprKind::Closure(cl) = Self::unblock(c).kind {
            let vs: Vec<V> = args.iter().map(|a| self.ex(a, false)).collect();
            return self.nested(|f| crate::call::apply(f, cl, vs));
        }
        let sig = self.cx.fn_bound(self.ety(c).peel_refs(), self.owner);
        let sig = sig.or_else(|| match self.ety(c).peel_refs().kind() { ty::Adt(_, a) if matches!(self.k(self.ety(c)), K::Box | K::Rc) => self.cx.fn_bound(a.types().nth(0).unwrap(), self.owner), _ => None });
        let v = self.ex(c, false);
        if v.s.starts_with("rt.todo") { return self.todo("call of stubbed callable", e); }
        // Shared closures are enum values; native Lua functions are run by the VM.
        let ct = self.ety(c).peel_refs();
        if self.k(ct) == K::Rc { if let ty::Adt(_, a) = ct.kind() { if matches!(a.types().next().unwrap().kind(), ty::Dynamic(..)) {
            let ats: Vec<String> = args.iter().enumerate().map(|(i, a)| crate::call::arg(self, a, sig.as_ref().and_then(|s| s.0.get(i).copied()), None)).collect();
            let sep = if ats.is_empty() { "" } else { ", " };
            let full = self.cx.abs(|| self.ty(ct));
            let ar = self.cx.arena(ct, self.env);
            let v = match v.s.strip_prefix(&format!("cx.{ar}.at(")).and_then(|s| s.strip_suffix(')')) { Some(h) => V::atom(h.to_string()), None => v };
            if self.cx.alias.iter().any(|l| l.1 == full) { return V::atom(format!("{}.call(mut cx{sep}{})", v.post(), ats.join(", "))); }
            let g = self.t("g");
            self.emit(format!("let {g} = cx.{ar}.at({}).clone()", v.s));
            return V::atom(format!("{g}.call(mut cx{sep}{})", ats.join(", ")));
        } } }
        if let Some(u) = self.cx.callable(ct).or_else(|| (matches!(ct.kind(), ty::Dynamic(..)) && !v.s.starts_with('{') && v.s.contains(['.', '['])).then_some(ct)) { if self.cx.stored_fn(u, self.env).is_some() {
            let ats: Vec<String> = args.iter().enumerate().map(|(i, a)| crate::call::arg(self, a, sig.as_ref().and_then(|s| s.0.get(i).copied()), None)).collect();
            let g = self.t("g");
            self.emit(format!("let {g} = {}", crate::call::own(&v)));
            return V::atom(format!("{g}.call(mut cx{}{})", if ats.is_empty() { "" } else { ", " }, ats.join(", ")));
        } }
        // Blood's closures live only as parameters.
        if v.s.contains(['[', '.']) || matches!(self.ety(c).peel_refs().kind(), ty::Dynamic(..)) && v.view { return self.todo("call of a stored closure", e); }
        let ats: Vec<String> = args.iter().enumerate().map(|(i, a)| crate::call::arg(self, a, sig.as_ref().and_then(|s| s.0.get(i).copied()), None)).collect();
        if v.s.contains('.') || v.s.contains('(') || v.s.starts_with('{') { let n = self.t("g"); self.emit(format!("let {n} = {}", v.s)); return V::atom(format!("{n}({})", ats.join(", "))); }
        V::atom(format!("{}({})", v.post(), ats.join(", ")))
    }

    fn ours_v(&mut self, e: E<'tcx>, d: DefId) -> V {
        if let Some(v) = crate::facts::call(self, e, d) { return v; }
        let out = self.cx.fn_out(d);
        let s = crate::call::ours(self, e, d);
        if let Some(n) = s.strip_prefix(crate::call::DONE) { return V::place(n.to_string()); }
        if self.cx.fails_of(out).is_some() { return V::bin(format!("try {s}"), 0); }
        let view = self.ty(self.ety(e)).starts_with("view ") && !self.cx.gives_text(d) && !self.cx.gives_own(d);
        // A generic `Option<&T>` answers `Option<view T>` even when this `T` is `Copy`.
        if let (ty::Adt(_, a), ty::Adt(_, g)) = (self.ety(e).kind(), out.kind()) { if self.cx.kind(out) == K::Opt { if let (ty::Ref(_, u, _), ty::Ref(_, gu, _)) = (a.types().nth(0).unwrap().kind(), g.types().nth(0).unwrap().kind()) { if self.copy(u) && !self.ty(u).starts_with("view ") && matches!(gu.kind(), ty::Param(_)) { return V::atom(format!("rs.copied({s})")); } } } }
        // A generic `&T` answers `view T` even when this `T` is `Copy`.
        if let (ty::Ref(_, u, _), ty::Ref(_, gu, _)) = (self.ety(e).kind(), out.kind()) { if self.copy(u) && !self.ty(u).starts_with("view ") && matches!(gu.kind(), ty::Param(_)) { return V::atom(format!("rs.own({s})")); } }
        V { view, ..V::atom(s) }
    }

    fn method(&mut self, r: E<'tcx>, args: &'tcx [hir::Expr<'tcx>], e: E<'tcx>, typed: bool) -> V {
        let unused = std::mem::take(&mut self.unused);
        let Some(d) = self.tr.type_dependent_def_id(e.hir_id) else { return self.todo("unresolved method", e) };
        if self.cx.ours(d) {
            let rtk = self.aty(r).peel_refs().kind();
            if self.cx.tcx.trait_of_assoc(d).is_some() && (matches!(rtk, ty::Param(_)) && crate::items::poly(self.cx, d) || matches!(rtk, ty::Dynamic(..)) && !crate::items::own_generics(self.cx, d).is_empty()) {
                return self.todo(format!("poly trait method {}", self.cx.tcx.def_path_str(d)), e);
            }
            return self.ours_v(e, d);
        }
        let k = self.cx.short(d);
        if let "downcast_ref" | "downcast_mut" | "is" = self.cx.tcx.item_name(d).as_str() { if let Some(v) = self.downcast(r, e, d) { return v; } }
        // A std trait implemented by one of our types is a companion function there.
        let rt = self.aty(r).peel_refs();
        if let (Some(tr), ty::Adt(a, _)) = (self.cx.tcx.trait_of_assoc(d), self.ety(r).peel_refs().kind()) {
            let _ = rt;
            if self.cx.ours(a.did()) {
                let n = self.cx.tcx.item_name(d).to_string();
                let tn = self.cx.tcx.item_name(tr).to_string();
                match tn.as_str() {
                    "Clone" => { let v = self.ex(crate::pat::strip(self, r), false); return V::atom(crate::call::own(&v)); }
                    "ToString" => { let v = self.ex(crate::pat::strip(self, r), false); return V::atom(format!("{}.to_text({})", v.post(), if self.cx.display_needs_cx(a.did()) { "mut cx" } else { "" })); }
                    "Into" | "TryInto" | "ToOwned" | "Borrow" | "PartialEq" | "PartialOrd" | "Ord" | "Hash" | "Any" => {}
                    _ => {
                        let v = self.ex(crate::pat::strip(self, r), false);
                        let mut ats: Vec<String> = args.iter().map(|a| self.val(a, false)).collect();
                        let mut meth = n;
                        let mut fails = false;
                        let nargs = self.cx.tcx.erase_and_anonymize_regions(self.tr.node_args(e.hir_id));
                        if let Ok(Some(inst)) = ty::Instance::try_resolve(self.cx.tcx, self.env, d, nargs) {
                            if self.cx.ours(inst.def_id()) {
                                meth = self.cx.name(inst.def_id()).1.rsplit('.').next().unwrap().to_string();
                                if self.cx.needs_cx.borrow().contains(&inst.def_id()) { ats.insert(0, "mut cx".into()); }
                                fails = self.cx.fails_of(self.cx.fn_out(inst.def_id())).is_some();
                            }
                        }
                        let s = format!("{}.{meth}({})", v.post(), ats.join(", "));
                        return if fails { V::bin(format!("try {s}"), 0) } else { V::atom(s) };
                    }
                }
            }
        }
        self.unused = unused;
        crate::stdmap::call(self, e, d, &k, Some(r), args, typed)
    }

    /// `x.as_any().downcast_ref::<T>()` on a `<Trait>Dyn` value.
    fn downcast(&mut self, r: E<'tcx>, e: E<'tcx>, d: DefId) -> Option<V> {
        let ExprKind::MethodCall(_, x, [], _) = crate::pat::strip(self, r).kind else { return None };
        let any = self.tr.type_dependent_def_id(crate::pat::strip(self, r).hir_id)?;
        if !is_any(self.cx, any) { return None; }
        let t = self.cx.norm(self.tr.node_args(e.hir_id).types().last()?, self.env);
        let name = self.cx.tcx.item_name(d).to_string();
        let (v, xt) = if name == "downcast_mut" { (self.mut_place(x, true).0, self.aty(x).peel_refs()) } else { let v = self.ex(x, true); (v, self.aty(x).peel_refs()) };
        let xt = if let ty::Adt(_, a) = xt.kind() { if self.cx.kind(xt) == K::Box { a.types().next()? } else { xt } } else { xt };
        let dy = self.cx.dyn_trait(xt)?;
        let q = self.ty(xt);
        let var = self.cx.dyn_variant(t, self.env);
        let tq = self.cx.abs(|| self.cx.qual(dy));
        self.cx.dyns.borrow_mut().insert(format!("cast\t{tq}\t{var}"));
        if name == "is" { return Some(V::atom(format!("{q}.of_{var}({}).is_some()", v.s))); }
        if name == "downcast_ref" { return Some(V::atom(format!("{q}.of_{var}({})", v.s))); }
        if !v.place { return Some(self.todo(format!("downcast_mut place {}", v.s), e)); }
        let l = self.t("lent");
        let ts = self.ty(t);
        self.emit(format!("let {l}: Vec<{ts}> = {q}.out_{var}(mut {})", v.s));
        self.opened(l.clone(), format!("if {l}.len() > 0 {{\n{} = .{var}([rs.pop(mut {l})])\n}}", v.s));
        Some(V { seq: 9, ..V::atom(l) })
    }

    /// `x?`
    fn try_(&mut self, s: E<'tcx>, _arms: &'tcx [hir::Arm<'tcx>], e: E<'tcx>) -> V {
        let ExprKind::Call(_, [inner]) = s.kind else { return self.todo("try shape", e) };
        let inner = Self::unblock(inner);
        let t = self.ety(inner);
        if self.cx.is_fmt_result(t) { let v = self.ex(inner, true); if !v.s.is_empty() && v.s != "()" { self.emit(v.s); } return V::default(); }
        let inline = match self.ret { Ret::Inline(l) if self.loops.last().is_some_and(|x| x.label == Some(l)) => Some(self.loops.last().unwrap().restores), _ => None };
        if self.inlined > 0 && inline.is_none() { return self.todo("? inside an inlined closure", e); }
        let (from_r, ret) = match inline { Some(r) => (r, "break"), None => (0, "return") };
        let named = |f: &mut Self, v: V| crate::stdmap::named(f, v, t);
        if let ExprKind::MethodCall(_, r, [fun], _) = inner.kind {
            if self.tr.type_dependent_def_id(inner.hir_id).is_some_and(|d| self.cx.short(d) == "Result::map_err") && crate::slot::slot_probe(self, r) {
                if let (Some(sl), ty::Adt(_, a)) = (crate::slot::slot(self, r), t.kind()) {
                    if let crate::pat::Test::Bool(b) = &sl.test {
                        let (from, to) = (a.types().nth(1).unwrap(), match (&self.ret, self.ret_ty.kind()) { (Ret::Fails(x), _) => *x, (_, ty::Adt(_, b)) if b.types().count() > 1 => b.types().nth(1).unwrap(), _ => a.types().nth(1).unwrap() });
                        let fails = matches!(self.ret, Ret::Fails(_)) && inline.is_none();
                        let ts = self.ty(self.ret_ty);
                        let r = self.body(|f| { let x = crate::call::call_fn(f, fun, vec![V::atom("()")]); let x = if f.cx.norm(from, f.env) == f.cx.norm(to, f.env) { x.at(1) } else { crate::stdmap::convert(f, &x.s, from, to, e) }; f.exit(from_r, if fails { format!("fail {x}") } else if ret == "break" { format!("break {ts}.Err({x})") } else { format!("return .Err({x})") }) });
                        self.emit(format!("if !({b}) {{\n{r}\n}}"));
                        return V { seq: sl.seq, ..V::place(sl.place) };
                    }
                }
            }
        }
        if self.cx.kind(t) == K::Opt {
            if inline.is_some() && crate::slot::is_tried(self, inner) {
                if let Some(sl) = crate::slot::slot(self, inner) { if let crate::pat::Test::Bool(b) = &sl.test {
                    let none_val = format!("{}.None", self.ty(self.ret_ty));
                    let r = self.body(|f| f.exit(from_r, format!("{ret} {none_val}")));
                    self.emit(format!("if !({b}) {{\n{r}\n}}"));
                    return V { seq: sl.seq, ..V::place(sl.place) };
                } }
            }
            if let Some(sl) = if inline.is_none() { crate::slot::slot(self, inner) } else { None } {
                let x = match sl.test { crate::pat::Test::Bool(b) => { let r = self.body(|f| f.exit(0, "return .None".into())); format!("if !({b}) {{\n{r}\n}}") }, crate::pat::Test::Some(x, i) if self.restores.is_empty() => format!("let {i} = {}?", V::bin(x, 0).post()), crate::pat::Test::Some(x, i) => { let r = self.body(|f| f.exit(0, "return .None".into())); format!("let .Some({i}) = {x} else {{\n{r}\n}}") } };
                self.emit(x);
                self.lines.extend(sl.pre);
                return V { seq: sl.seq, ..V::place(sl.place) };
            }
            let mut v = self.ex(inner, false);
            if v.s.starts_with("rs.own(") {
                let ts = self.ty(t);
                if !ts.contains("view ") && !ts.starts_with('[') { v.s = v.s.replacen("rs.own(", &format!("rs.own<{ts}>("), 1); }
            }
            let v = named(self, v);
            let mv = v.place && !self.copy(t);
            let view = self.ty(self.ety(e)).starts_with("view ");
            if inline.is_none() && self.restores.is_empty() { return V { view, ..V::atom(format!("{}?", if mv { format!("(move {})", v.s) } else { q(v.post()) })) }; }
            let none_val = if ret == "break" { format!("{}.None", self.ty(self.ret_ty)) } else { ".None".into() };
            let b = self.body(|f| f.exit(from_r, format!("{ret} {none_val}")));
            return V::bin(format!("match {} {{\n.Some(v) => v\n.None => {{\n{b}\n}}\n}}", v.at(1)), 0);
        }
        let ty::Adt(_, a) = t.kind() else { return self.todo("? on a custom type", e) };
        let from = a.types().nth(1).unwrap();
        let (to, fails) = match (&self.ret, self.ret_ty.kind()) { (Ret::Fails(x), _) => (*x, true), (_, ty::Adt(_, b)) if b.types().count() > 1 => (b.types().nth(1).unwrap(), false), _ => (from, false) };
        let same = self.cx.norm(from, self.env) == self.cx.norm(to, self.env);
        if same && inline.is_none() && self.restores.is_empty() {
            if crate::lend::mut_out(self.cx, t).is_some() { }
            else if fails { if let Some(s) = crate::call::fails_call(self, inner) { if let Some(n) = s.strip_prefix(crate::call::DONE) { return V::atom(format!("(move {n})?")); } return V::atom(format!("{}?", q(s))); } }
            else {
                let mut v = self.ex(inner, false);
                if v.s.starts_with("rs.own(") {
                    let ts = self.ty(t);
                    if !ts.contains("view ") && !ts.starts_with('[') { v.s = v.s.replacen("rs.own(", &format!("rs.own<{ts}>("), 1); }
                }
                let v = named(self, v);
                return V::atom(format!("{}?", if v.place && !self.copy(t) { format!("(move {})", v.s) } else { q(v.post()) }));
            }
        }
        let v = self.ex(inner, false);
        if v.seq == 8 {
            // `self.item_mut(id)?`: the loan starts once the call has succeeded.
            let (l, take) = (v.s.clone(), v.parts[0].s.clone());
            let i = self.opens.iter().position(|o| o.name == l).unwrap();
            let put = self.opens[i].restore.clone();
            self.forget(i);
            let c = if same { "e".to_string() } else { crate::stdmap::convert(self, "e", from, to, e) };
            let ex = if fails { format!("fail {c}") } else if ret == "break" { format!("{ret} {}.Err({c})", self.ty(self.ret_ty)) } else { format!("{ret} .Err({c})") };
            let b = self.body(|f| f.exit(from_r, ex));
            let Some((_, u)) = crate::lend::mut_out(self.cx, t) else { return self.todo("? on a custom type", e) };
            let ts = self.ty(u);
            self.emit(format!("let {l}: Vec<{ts}> = match (try {take}) {{\n.Ok(v) => [v]\n.Err(e) => {{\n{b}\n}}\n}}"));
            self.opened(l.clone(), put);
            return V { seq: 1, ..V::place(format!("{l}[0]")) };
        }
        let v = named(self, v);
        let c = if same { "e".to_string() } else { crate::stdmap::convert(self, "e", from, to, e) };
        let ex = if fails { format!("fail {c}") } else if ret == "break" { format!("{ret} {}.Err({c})", self.ty(self.ret_ty)) } else { format!("{ret} .Err({c})") };
        let b = self.body(|f| f.exit(from_r, ex));
        let b = if b.contains('\n') { format!("{{\n{b}\n}}") } else { b };
        let et = self.ety(e);
        let unit = et.is_unit();
        let ok = if unit { "()" } else if self.copy(et) || et.is_ref() || self.ty(et).contains("view ") { "v" } else { "move v" };
        let m = V::bin(format!("match {} {{\n.Ok({}) => {ok}\n.Err(e) => {b}\n}}", if v.place { format!("move {}", v.s) } else { v.at(1) }, if unit { "_" } else { "v" }), 0);
        if crate::lend::mut_out(self.cx, t).is_some() { let n = self.t("m"); self.emit(format!("let {n} = {}", m.s)); return V { seq: 3, ..V::place(format!("{n}[0]")) }; }
        m
    }
}

/// `fn as_any(&self) -> &dyn Any`: the dyn enum answers for it.
pub fn is_any(cx: &crate::cx::Cx<'_>, d: DefId) -> bool {
    matches!(cx.tcx.def_kind(d), DefKind::AssocFn) && matches!(cx.tcx.fn_sig(d).skip_binder().skip_binder().output().kind(), ty::Ref(_, u, _) if matches!(u.kind(), ty::Dynamic(p, _) if p.principal_def_id().is_some_and(|d| cx.tcx.item_name(d).as_str() == "Any" && !cx.ours(d))))
}

fn e_and<'tcx>(e: E<'tcx>) -> E<'tcx> { e }

pub fn open(p: &str) -> usize {
    let b = p.as_bytes();
    let mut d = 0;
    for i in (0..b.len()).rev() { match b[i] { b']' => d += 1, b'[' => { d -= 1; if d == 0 { return i; } } _ => {} } }
    0
}

/// `f()??` is not a way to unwrap twice.
fn q(s: String) -> String { if s.ends_with('?') { format!("({s})") } else { s } }

/// Collapses `base[lo..hi][idx]` into `base[lo + idx]` (or `base[idx]`) so compound assignment targets a direct place.
fn collapse_subslice_index(s: &str) -> String {
    if !s.ends_with(']') { return s.to_string(); }
    let i2 = open(s);
    if i2 == 0 || !s[..i2].ends_with(']') { return s.to_string(); }
    let prefix = &s[..i2];
    let i1 = open(prefix);
    let inner = &prefix[i1 + 1..prefix.len() - 1];
    let Some((lo, _hi)) = inner.split_once("..") else { return s.to_string() };
    let idx = &s[i2 + 1..s.len() - 1];
    let base = &prefix[..i1];
    let lo = lo.trim();
    if lo.is_empty() || lo == "0" {
        format!("{base}[{idx}]")
    } else {
        format!("{base}[{lo} + {idx}]")
    }
}
