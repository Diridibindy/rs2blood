//! Patterns, `match`, `let` and writes through borrowed enum payloads.
use crate::cx::{field, kw};
use crate::fx::{Dst, Fx, E, V};
use crate::types::K;
use rustc_hir as hir;
use rustc_hir::def::DefKind;
use rustc_hir::{ExprKind, HirId, Pat, PatExprKind, PatKind};
use rustc_middle::ty::{self, Ty};
use rustc_span::def_id::DefId;

type P<'tcx> = &'tcx Pat<'tcx>;

/// A mutable element reached through an `Option<&mut T>` lookup.
pub struct Slot { pub test: Test, pub pre: Vec<String>, pub place: String, pub seq: u8 }
pub enum Test { Bool(String), Some(String, String) }

pub fn bindings<'tcx>(p: P<'tcx>, out: &mut Vec<(HirId, P<'tcx>)>) {
    match p.kind {
        PatKind::Binding(_, id, _, sub) => { if !out.iter().any(|x| x.0 == id) { out.push((id, p)); } if let Some(s) = sub { bindings(s, out); } }
        PatKind::Struct(_, fs, _) => for x in fs { bindings(x.pat, out) },
        PatKind::TupleStruct(_, ps, _) | PatKind::Tuple(ps, _) | PatKind::Or(ps) => for p in ps { bindings(p, out) },
        PatKind::Deref(q) | PatKind::Ref(q, ..) => bindings(q, out),
        PatKind::Slice(a, m, b) => { for p in a { bindings(p, out) } if let Some(m) = m { bindings(m, out) } for p in b { bindings(p, out) } }
        PatKind::Guard(q, _) => bindings(q, out),
        _ => {}
    }
}

fn ctor(f: &Fx<'_, '_>, q: &hir::QPath<'_>, id: HirId) -> (Option<DefId>, String, bool) {
    // (definition, spelling, is enum variant)
    let tcx = f.cx.tcx;
    let r = f.tr.qpath_res(q, id);
    let hir::def::Res::Def(k, d) = r else {
        if let ty::Adt(a, _) = f.tr.node_type(id).kind() { if a.is_struct() { return (Some(a.non_enum_variant().def_id), f.cx.qual(a.did()), false); } }
        return (None, "_".into(), false);
    };
    let (k, d) = if let DefKind::Ctor(..) = k { let p = tcx.parent(d); (tcx.def_kind(p), p) } else { (k, d) };
    match k {
        DefKind::Variant => (Some(d), format!(".{}", kw(tcx.item_name(d).as_str())), true),
        DefKind::Struct if !f.cx.ours(d) => {
            let n = tcx.item_name(d);
            if matches!(n.as_str(), "Reverse" | "Wrapping" | "Range") { (Some(d), format!("rs.{n}"), false) } else { (None, "_".into(), false) }
        }
        DefKind::Struct => (Some(d), f.cx.qual(d), false),
        _ => (None, f.cx.qual(d), false),
    }
}

pub fn variant<'tcx>(f: &Fx<'_, 'tcx>, d: DefId) -> &'tcx ty::VariantDef {
    let tcx = f.cx.tcx;
    let a = if matches!(tcx.def_kind(d), DefKind::Variant) { tcx.adt_def(tcx.parent(d)) } else { tcx.adt_def(d) };
    if a.is_enum() { a.variant_with_id(d) } else { a.non_enum_variant() }
}

pub fn pat_lit(f: &Fx<'_, '_>, e: &hir::PatExpr<'_>) -> String {
    match &e.kind {
        PatExprKind::Lit { lit, negated } => { let t = f.tr.node_type(e.hir_id); format!("{}{}", if *negated { "-" } else { "" }, crate::lit::lit(&lit.node, t.peel_refs(), true)) }
        PatExprKind::Path(q) => {
            let (d, s, var) = ctor(f, q, e.hir_id);
            if var || d.is_some() || s == "_" { s } else { crate::expr::path_text(f, q, e.hir_id) }
        }
    }
}

fn range_cond(f: &Fx<'_, '_>, x: &str, a: Option<&hir::PatExpr<'_>>, b: Option<&hir::PatExpr<'_>>, end: hir::RangeEnd) -> String {
    let mut c = vec![];
    if let Some(a) = a { c.push(format!("{x} >= {}", pat_lit(f, a))); }
    if let Some(b) = b { c.push(format!("{x} {} {}", if end == hir::RangeEnd::Included { "<=" } else { "<" }, pat_lit(f, b))); }
    if c.is_empty() { "true".into() } else { c.join(" && ") }
}

/// The binding's Blood value is itself a view (its field has a reference type).
fn view_binding<'tcx>(f: &Fx<'_, 'tcx>, p: P<'tcx>, id: HirId) -> bool {
    if f.kept && f.cx.kind(f.cx.norm(f.tr.node_type(id), f.env).peel_refs()) == K::Str { return false; }
    let t = f.cx.norm(f.tr.node_type(id), f.env);
    let byref = f.tr.pat_binding_modes().get(p.hir_id).is_some_and(|m| matches!(m.0, hir::ByRef::Yes(..)));
    if byref { if let ty::Ref(_, u, _) = t.kind() { return f.ty(u).starts_with("view "); } }
    f.ty(t).starts_with("view ")
}

/// Pattern text for `match` and `is`. Tests the syntax lacks go to `extra`.
pub fn pat<'tcx>(f: &mut Fx<'_, 'tcx>, p: P<'tcx>, extra: &mut Vec<String>) -> String {
    let was = f.kept;
    if keeps(f, p) { f.kept = true; }
    let s = pat_in(f, p, extra);
    f.kept = was;
    s
}

/// Tuples and our own types hold text as `str`, whatever Rust borrowed.
fn keeps<'tcx>(f: &Fx<'_, 'tcx>, p: P<'tcx>) -> bool {
    match p.kind { PatKind::Tuple(..) => true, PatKind::TupleStruct(..) | PatKind::Struct(..) => matches!(f.tr.pat_ty(p).peel_refs().kind(), ty::Adt(a, _) if f.cx.ours(a.did())), _ => false }
}

fn pat_in<'tcx>(f: &mut Fx<'_, 'tcx>, p: P<'tcx>, extra: &mut Vec<String>) -> String {
    match p.kind {
        PatKind::Wild | PatKind::Missing | PatKind::Never => "_".into(),
        PatKind::Binding(_, id, name, sub) => {
            let view = view_binding(f, p, id);
            if let Some(s) = sub {
                let n = f.declare(id, name.as_str(), view);
                let v = V::place(n.clone());
                let c = conds(f, s, &v);
                extra.extend(c);
                return n;
            }
            let n = f.declare(id, name.as_str(), view);
            if let ty::Ref(_, u, m) = f.tr.node_type(id).kind() { if m.is_mut() && !matches!(u.kind(), ty::Slice(_)) && f.ty(f.tr.node_type(id)).starts_with('[') && !byref(f, p) { let v = V { seq: 3, ..V::place(format!("{n}[0]")) }; f.bind(id, v); } }
            n
        }
        PatKind::Expr(e) => {
            let s = pat_lit(f, e);
            if s.contains("rs.") || s.starts_with('[') || is_const_pat(f, e) {
                let n = f.t("x");
                extra.push(format!("{n} == {s}"));
                return n;
            }
            s
        }
        PatKind::Range(a, b, end) => { let n = f.t("n"); let c = range_cond(f, &n, a, b, end); extra.push(c); n }
        PatKind::Or(ps) => {
            if ps.iter().any(|p| has_range(p) || lent_tuple(f, p) || has_slice(p) || has_const(f, p)) {
                let n = f.t("n");
                let v = V::place(n.clone());
                let c: Vec<String> = ps.iter().map(|p| { let c = conds(f, p, &v); if c.is_empty() { "true".into() } else { c.join(" && ") } }).collect();
                extra.push(format!("({})", c.join(" || ")));
                return n;
            }
            ps.iter().map(|p| pat(f, p, extra)).collect::<Vec<_>>().join(" | ")
        }
        // A borrowed tuple is not taken apart by a pattern.
        PatKind::Tuple(..) if f.tr.pat_adjustments().get(p.hir_id).is_some_and(|a| !a.is_empty()) && !f.copy(f.tr.pat_ty(p)) => {
            let n = f.t("p");
            let c = conds(f, p, &V::place(n.clone()));
            extra.extend(c);
            n
        }
        PatKind::Tuple(ps, dd) => {
            let n = match f.inst_ty(f.tr.pat_ty(p)).peel_refs().kind() { ty::Tuple(ts) => ts.len(), _ => ps.len() };
            let subs = expand(ps, dd, n);
            format!("({})", subs.iter().map(|s| s.map_or("_".into(), |s| pat(f, s, extra))).collect::<Vec<_>>().join(", "))
        }
        PatKind::Deref(p) | PatKind::Ref(p, ..) => pat(f, p, extra),
        PatKind::TupleStruct(ref q, ps, dd) => {
            let (d, s, var) = ctor(f, q, p.hir_id);
            let n = d.map_or(ps.len(), |d| variant(f, d).fields.len());
            let subs = expand(ps, dd, n);
            let t: Vec<String> = subs.iter().map(|s| s.map_or("_".into(), |s| pat(f, s, extra))).collect();
            if var { format!("{s}({})", t.join(", ")) } else { format!("{s} {{ {} }}", t.iter().enumerate().map(|(i, t)| format!("f{i}: {t}")).collect::<Vec<_>>().join(", ")) }
        }
        PatKind::Struct(ref q, fs, rest) => {
            let (d, s, _) = ctor(f, q, p.hir_id);
            let vfields: Vec<String> = d.map(|d| variant(f, d).fields.iter().map(|x| x.name.to_string()).collect()).unwrap_or_default();
            if vfields.iter().any(|x| x.as_bytes()[0].is_ascii_digit()) {
                let t: Vec<String> = vfields.iter().map(|n| fs.iter().find(|x| x.ident.as_str() == n).map_or("_".into(), |x| pat(f, x.pat, extra))).collect();
                return format!("{s}({})", t.join(", "));
            }
            let mut t: Vec<String> = fs.iter().map(|x| { let n = field(x.ident.as_str()); let s = pat(f, x.pat, extra); if s == n { n } else { format!("{n}: {s}") } }).collect();
            if rest.is_some() { t.push("..".into()); }
            if t.is_empty() { s } else { format!("{s} {{ {} }}", t.join(", ")) }
        }
        PatKind::Slice(..) => {
            let n = f.t("sl");
            let c = conds(f, p, &V::place(n.clone()));
            extra.extend(c);
            n
        }
        PatKind::Guard(..) | PatKind::Err(_) => { f.cx.gap("guard pattern in match", p.span); "_".into() }
    }
}

fn byref<'tcx>(f: &Fx<'_, 'tcx>, p: P<'tcx>) -> bool { f.tr.pat_binding_modes().get(p.hir_id).is_some_and(|m| matches!(m.0, hir::ByRef::Yes(..))) }

fn is_const_pat(f: &Fx<'_, '_>, e: &hir::PatExpr<'_>) -> bool {
    matches!(&e.kind, PatExprKind::Path(q) if matches!(f.tr.qpath_res(q, e.hir_id), hir::def::Res::Def(DefKind::Const | DefKind::AssocConst, _)))
}

fn has_const(f: &Fx<'_, '_>, p: &Pat<'_>) -> bool {
    let mut r = false;
    p.walk(|p| { if let PatKind::Expr(e) = p.kind { if is_const_pat(f, e) { r = true; } } true });
    r
}

fn has_range(p: &Pat<'_>) -> bool { let mut r = false; p.walk(|p| { if matches!(p.kind, PatKind::Range(..)) { r = true; } true }); r }

fn lent_tuple<'tcx>(f: &Fx<'_, 'tcx>, p: P<'tcx>) -> bool { let mut r = false; p.walk(|p| { if matches!(p.kind, PatKind::Tuple(..)) && f.tr.pat_adjustments().get(p.hir_id).is_some_and(|a| !a.is_empty()) { r = true; } true }); r }

fn expand<'tcx>(ps: &'tcx [Pat<'tcx>], dd: hir::DotDotPos, n: usize) -> Vec<Option<P<'tcx>>> {
    match dd.as_opt_usize() {
        None => ps.iter().map(Some).collect(),
        Some(i) => { let tail = ps.len() - i; (0..n).map(|k| if k < i { Some(&ps[k]) } else if k >= n - tail { Some(&ps[k + ps.len() - n]) } else { None }).collect() }
    }
}

/// Matches `p` against a named place with plain conditions; bindings become aliases of the place.
pub fn conds<'tcx>(f: &mut Fx<'_, 'tcx>, p: P<'tcx>, v: &V) -> Vec<String> {
    let was = f.kept;
    if keeps(f, p) { f.kept = true; }
    let c = conds_in(f, p, v);
    f.kept = was;
    c
}

fn conds_in<'tcx>(f: &mut Fx<'_, 'tcx>, p: P<'tcx>, v: &V) -> Vec<String> {
    match p.kind {
        PatKind::Wild | PatKind::Missing | PatKind::Never => vec![],
        PatKind::Binding(_, id, _, sub) => {
            let mut c = vec![];
            if let Some(s) = sub { c = conds(f, s, v); }
            let mut v = v.clone();
            if v.parts.is_empty() { v.view = v.view || view_binding(f, p, id); }
            f.bind(id, v);
            c
        }
        PatKind::Expr(e) => { let s = pat_lit(f, e); if s.starts_with('.') { vec![format!("{} is {s}", v.at(5))] } else { vec![format!("{} == {s}", v.at(6))] } }
        PatKind::Range(a, b, end) => vec![range_cond(f, &v.at(7), a, b, end)],
        PatKind::Or(ps) => {
            let mut nb = vec![];
            bindings(p, &mut nb);
            if nb.is_empty() {
                let c: Vec<String> = ps.iter().map(|p| { let c = conds(f, p, v); if c.is_empty() { "true".into() } else { c.join(" && ") } }).collect();
                return vec![format!("({})", c.join(" || "))];
            }
            let mut extra = vec![];
            let s = pat(f, p, &mut extra);
            let mut c = vec![format!("{} is {s}", v.at(5))];
            c.extend(extra);
            c
        }
        PatKind::Tuple(ps, dd) => {
            let n = match f.inst_ty(f.tr.pat_ty(p)).peel_refs().kind() { ty::Tuple(ts) => ts.len(), _ => ps.len() };
            let mut c = vec![];
            for (i, s) in expand(ps, dd, n).into_iter().enumerate() {
                if let Some(s) = s { let x = if v.parts.is_empty() { V::place(format!("{}.{i}", v.post())) } else { v.parts[i].clone() }; c.extend(conds(f, s, &x)); }
            }
            c
        }
        PatKind::Deref(p) | PatKind::Ref(p, ..) => conds(f, p, v),
        PatKind::TupleStruct(ref q, ps, dd) => {
            let (d, _, var) = ctor(f, q, p.hir_id);
            if !var {
                let n = d.map_or(ps.len(), |d| variant(f, d).fields.len());
                return expand(ps, dd, n).into_iter().enumerate().filter_map(|(i, s)| Some((i, s?))).flat_map(|(i, s)| { let x = V::place(format!("{}.f{i}", v.post())); conds(f, s, &x) }).collect();
            }
            variant_cond(f, p, v)
        }
        PatKind::Struct(ref q, fs, _) => {
            let (_, _, var) = ctor(f, q, p.hir_id);
            if !var { return fs.iter().flat_map(|x| { let y = V::place(format!("{}.{}", v.post(), field(x.ident.as_str()))); conds(f, x.pat, &y) }).collect(); }
            variant_cond(f, p, v)
        }
        PatKind::Slice(a, mid, b) => {
            let n = a.len() + b.len();
            let x = v.post();
            let mut c = vec![format!("{x}.len() {} {n}", if mid.is_some() { ">=" } else { "==" })];
            for (i, s) in a.iter().enumerate() { c.extend(conds(f, s, &V::place(format!("{x}[{i}]")))); }
            for (i, s) in b.iter().enumerate() { c.extend(conds(f, s, &V::place(format!("{x}[{x}.len() - {}]", b.len() - i)))); }
            if let Some(m) = mid { if !matches!(m.kind, PatKind::Wild) { let hi = if b.is_empty() { String::new() } else { format!("{x}.len() - {}", b.len()) }; c.extend(conds(f, m, &V::place(format!("{x}[{}..{hi}]", a.len())))); } }
            c
        }
        PatKind::Guard(..) | PatKind::Err(_) => { f.cx.gap("guard pattern", p.span); vec!["false".into()] }
    }
}

fn variant_cond<'tcx>(f: &mut Fx<'_, 'tcx>, p: P<'tcx>, v: &V) -> Vec<String> {
    // `Some(Some(x))` over `Option<&Option<T>>`: a name for what is between, or `x` is tied to nothing.
    if let (Some(q), false) = (some_pat(f, p), v.s.starts_with("move ")) {
        let through = matches!(f.cx.norm(f.inst_ty(f.tr.pat_ty(p)), f.env).peel_refs().kind(), ty::Adt(_, a) if a.types().next().is_some_and(|t| matches!(t.kind(), ty::Ref(_, _, m) if !m.is_mut())));
        let mut nb = vec![];
        bindings(q, &mut nb);
        if through && !nb.is_empty() && some_pat(f, q).is_some() {
            let n = f.t("some");
            let mut c = vec![format!("{} is .Some({n})", v.at(5))];
            c.extend(conds(f, q, &V::place(n)));
            return c;
        }
    }
    let mut extra = vec![];
    let s = pat(f, p, &mut extra);
    let mut c = vec![format!("{} is {s}", v.at(5))];
    c.extend(extra);
    c
}

fn irrefutable<'tcx>(f: &Fx<'_, 'tcx>, p: P<'tcx>) -> bool {
    match p.kind {
        PatKind::Wild | PatKind::Binding(_, _, _, None) => true,
        PatKind::Binding(_, _, _, Some(s)) => irrefutable(f, s),
        PatKind::Tuple(ps, _) => ps.iter().all(|p| irrefutable(f, p)),
        PatKind::Ref(p, ..) | PatKind::Deref(p) => irrefutable(f, p),
        PatKind::TupleStruct(ref q, ps, _) => !ctor(f, q, p.hir_id).2 && ps.iter().all(|p| irrefutable(f, p)),
        PatKind::Struct(ref q, fs, _) => !ctor(f, q, p.hir_id).2 && fs.iter().all(|x| irrefutable(f, x.pat)),
        _ => false,
    }
}

/// A guard that does more than read: Blood wants those outside the pattern.
fn busy<'tcx>(f: &Fx<'_, 'tcx>, g: E<'tcx>) -> bool {
    struct S<'b, 'a, 'tcx> { f: &'b Fx<'a, 'tcx>, hit: bool }
    impl<'tcx> hir::intravisit::Visitor<'tcx> for S<'_, '_, 'tcx> {
        fn visit_expr(&mut self, e: E<'tcx>) {
            match e.kind { ExprKind::Match(..) | ExprKind::If(..) | ExprKind::Closure(_) => self.hit = true, ExprKind::MethodCall(..) | ExprKind::Call(..) => if let Some(d) = self.f.cx.callee(self.f.tr, e) { if self.f.cx.sig(d).inputs().iter().any(|t| t.ref_mutability().is_some_and(|m| m.is_mut()) || self.f.cx.ours(d) && !t.is_ref() && !self.f.copy(*t)) || self.f.cx.needs_cx.borrow().contains(&d) || self.f.cx.needs_io.borrow().contains(&d) { self.hit = true; } }, _ => {} }
            hir::intravisit::walk_expr(self, e);
        }
    }
    let mut s = S { f, hit: false };
    hir::intravisit::Visitor::visit_expr(&mut s, g);
    s.hit
}

fn has_slice(p: &Pat<'_>) -> bool { let mut r = false; p.walk(|p| { if matches!(p.kind, PatKind::Slice(..)) || matches!(p.kind, PatKind::Expr(e) if matches!(e.kind, hir::PatExprKind::Lit { lit, .. } if matches!(lit.node, rustc_ast::LitKind::ByteStr(..)))) { r = true; } true }); r }

/// `&rc` where a `&T` is wanted.
fn through_rc<'tcx>(f: &Fx<'_, 'tcx>, e: E<'tcx>) -> bool {
    let mut t = f.ety(e);
    for a in f.tr.expr_adjustments(e) { if matches!(a.kind, ty::adjustment::Adjust::Deref(_)) && f.k(t) == K::Rc { return true; } t = a.target; }
    false
}

/// Removes the borrow and `as_ref`-style wrappers a scrutinee does not need in Blood.
pub fn strip<'tcx>(f: &Fx<'_, 'tcx>, e: E<'tcx>) -> E<'tcx> {
    let e = Fx::unblock(e);
    if matches!(e.kind, ExprKind::AddrOf(..)) && through_rc(f, e) { return e; }
    match e.kind {
        ExprKind::AddrOf(_, _, x) => strip(f, x),
        ExprKind::Unary(hir::UnOp::Deref, x) if f.k(f.ety(x)) != K::Rc => strip(f, x),
        ExprKind::MethodCall(_, r, [], _) => {
            let Some(d) = f.tr.type_dependent_def_id(e.hir_id) else { return e };
            match f.cx.short(d).as_str() {
                "Option::as_deref" => {
                    let is_box = matches!(f.ety(r).peel_refs().kind(), ty::Adt(_, a) if a.types().next().is_some_and(|u| f.k(u.peel_refs()) == K::Box && f.ty(u.peel_refs()).starts_with("Vec<")));
                    if is_box { e } else { strip(f, r) }
                }
                "Option::as_ref" | "Option::as_mut" | "Option::as_deref_mut" | "Result::as_ref" | "Result::as_mut" => strip(f, r),
                _ => e,
            }
        }
        _ => e,
    }
}

/// Moves a payload out of the scrutinee.
fn moves<'tcx>(f: &Fx<'_, 'tcx>, ps: &[P<'tcx>]) -> bool {
    let mut b = vec![];
    for p in ps { bindings(p, &mut b); }
    b.iter().any(|(id, p)| { let t = f.cx.norm(f.tr.node_type(*id), f.env); !byref(f, p) && !t.is_ref() && !f.copy(t) })
}

/// Binds a `&mut T` that is written through.
pub fn names_mut<'tcx>(f: &Fx<'_, 'tcx>, p: P<'tcx>) -> bool { let mut b = vec![]; bindings(p, &mut b); b.iter().any(|(id, _)| f.tr.node_type(*id).ref_mutability().is_some_and(|m| m.is_mut()) && f.mutated.contains(id)) }

pub fn mutating<'tcx>(f: &Fx<'_, 'tcx>, p: P<'tcx>) -> bool {
    let mut b = vec![];
    bindings(p, &mut b);
    b.iter().any(|(id, p)| byref(f, p) && f.tr.node_type(*id).ref_mutability().is_some_and(|m| m.is_mut()) && f.mutated.contains(id))
}

fn is_opt_mut_ref<'tcx>(f: &Fx<'_, 'tcx>, x: E<'tcx>) -> bool {
    matches!(f.ety(x).peel_refs().kind(), ty::Adt(_, a) if f.k(f.ety(x)) == K::Opt && a.types().next().is_some_and(|u| u.ref_mutability().is_some_and(|m| m.is_mut())))
}

/// Whether testing this `let` condition takes a value out of its place first.
pub fn lends<'tcx>(f: &Fx<'_, 'tcx>, c: E<'tcx>) -> bool {
    let ExprKind::Let(l) = c.kind else { return false };
    if is_opt_mut_ref(f, strip(f, l.init)) && !crate::slot::slot_probe(f, l.init) { return matches!(strip(f, l.init).kind, ExprKind::MethodCall(..) | ExprKind::Call(..)); }
    if crate::slot::slot_probe(f, l.init) { return !crate::slot::is_tried(f, l.init); }
    mutating(f, l.pat) || as_mut(f, l.init, l.pat)
}

pub fn is_text<'tcx>(f: &mut Fx<'_, 'tcx>, init: E<'tcx>, p: P<'tcx>) -> String {
    if let Some(s) = some_pat(f, p) {
        if !mutating(f, s) {
            if let Some(sl) = crate::slot::slot(f, init) {
                let c = conds(f, s, &V { seq: sl.seq, ..V::place(sl.place) });
                f.then_pre.extend(sl.pre);
                let mut all = vec![match sl.test { Test::Bool(b) => b, Test::Some(x, i) => format!("{x} is .Some({i})") }];
                all.extend(c);
                return all.join(" && ");
            }
        } else if irrefutable(f, s) {
            if let Some(sl) = crate::slot::slot(f, init) {
                conds_ref(f, s, &sl);
                f.then_pre.extend(sl.pre);
                return match sl.test { Test::Bool(b) => b, Test::Some(x, i) => format!("{x} is .Some({i})") };
            }
        }
    }
    let x = strip(f, init);
    if !is_opt_mut_ref(f, x) && (mutating(f, p) || as_mut(f, init, p)) {
        let (v, t) = f.mut_place(init, true);
        if v.place { if let Some(c) = f.payload(p, &v, t) { return if c.is_empty() { "true".into() } else { c.join(" && ") }; } }
        let r = f.cx.gap("mutable payload in a condition chain", init.span);
        let mut bs = vec![];
        bindings(p, &mut bs);
        for (id, bp) in bs {
            if let PatKind::Binding(_, _, name, _) = bp.kind {
                let n = f.declare(id, name.as_str(), false);
                f.then_pre.push(format!("let {n} = rt.todo({})", crate::lit::str_lit(&r)));
            }
        }
        return format!("rt.todo<bool>({})", crate::lit::str_lit(&r));
    }
    let v = f.op(x, true);
    let xt = f.ety(x);
    if v.seq == 8 {
        let (l, take) = (v.s.clone(), v.parts[0].s.clone());
        let i = f.opens.iter().position(|o| o.name == l).unwrap();
        let put = f.opens[i].restore.clone();
        f.forget(i);
        if let Some((_, u)) = crate::lend::mut_out(f.cx, xt) {
            let ts = f.ty(u);
            f.emit(format!("let {l}: Vec<{ts}> = match (try {take}) {{\n.Ok(v) => [v]\n.Err(_) => []\n}}"));
            f.opened(l.clone(), format!("if {l}.len() > 0 {{\n{put}\n}}"));
            if let PatKind::TupleStruct(ref q, [inner], _) = p.kind {
                if ctor(f, q, p.hir_id).1 == ".Ok" {
                    let c = conds(f, inner, &V { seq: 1, ..V::place(format!("{l}[0]")) });
                    let mut all = vec![format!("{l}.len() > 0")];
                    all.extend(c);
                    return all.join(" && ");
                }
            }
            return format!("{l}.len() > 0");
        }
    }
    let v = crate::stdmap::named(f, v, xt);
    if let ExprKind::Tup(es) = x.kind {
        let parts: Vec<V> = es.iter().map(|e| { let e = strip(f, e); f.op(e, false) }).collect();
        let c = conds(f, p, &V { parts, ..V::default() });
        return if c.is_empty() { "true".into() } else { c.join(" && ") };
    }
    let mv = moves(f, &[p]) && v.place;
    let v = if mv { V::bin(format!("move {}", v.s), 5) } else { v };
    let c = conds(f, p, &v);
    let mut bs = vec![];
    bindings(p, &mut bs);
    for (bid, bp) in bs {
        if let PatKind::Binding(m, _, _, _) = bp.kind {
            if (m.1.is_mut() || f.mutated.contains(&bid)) && !byref(f, bp) {
                if let Some(loc) = f.locals.get(&bid) {
                    if !loc.v.s.contains(['[', '.']) {
                        let bt = f.cx.norm(f.tr.node_type(bid), f.env);
                        if !bt.is_ref() {
                            let rhs = if mv && !f.copy(bt) { format!("move {}", loc.v.s) } else { loc.v.s.clone() };
                            f.then_pre.push(format!("let {} = {rhs}", loc.v.s));
                        }
                    }
                }
            }
        }
    }
    if c.is_empty() { "true".into() } else { c.join(" && ") }
}

fn conds_ref<'tcx>(f: &mut Fx<'_, 'tcx>, p: P<'tcx>, sl: &Slot) { let _ = conds(f, p, &V { seq: sl.seq, ..V::place(sl.place.clone()) }); }

/// The payload pattern of `Some(p)`.
pub fn some_pat<'tcx>(f: &Fx<'_, 'tcx>, p: P<'tcx>) -> Option<P<'tcx>> {
    if let PatKind::TupleStruct(ref q, [x], _) = p.kind { let c = ctor(f, q, p.hir_id).1; if c == ".Some" || c == ".Ok" && matches!(f.inst_ty(f.tr.pat_ty(p)).peel_refs().kind(), ty::Adt(_, a) if a.types().nth(1).is_some_and(|t| matches!(t.kind(), ty::Adt(d, _) if f.cx.tcx.item_name(d.did()).as_str().starts_with("Borrow")))) { return Some(x); } }
    None
}

/// Definition, spelling, whether it is an enum variant, and one sub-pattern per field.
pub fn parts<'tcx>(f: &mut Fx<'_, 'tcx>, p: P<'tcx>) -> Option<(DefId, String, bool, Vec<Option<P<'tcx>>>)> {
    let (q, subs): (_, Vec<Option<P<'tcx>>>) = match p.kind {
        PatKind::TupleStruct(ref q, ps, dd) => { let d = ctor(f, q, p.hir_id).0?; (q, expand(ps, dd, variant(f, d).fields.len())) }
        PatKind::Struct(ref q, fs, _) => { let d = ctor(f, q, p.hir_id).0?; (q, variant(f, d).fields.iter().map(|x| fs.iter().find(|y| y.ident.name == x.name).map(|y| y.pat)).collect()) }
        _ => return None,
    };
    let (d, name, var) = ctor(f, q, p.hir_id);
    Some((d?, name, var, subs))
}

/// A match arm that writes through its bindings: the payload is checked out, edited and put back.
/// Returns the arm's pattern and body.
fn checkout<'tcx>(f: &mut Fx<'_, 'tcx>, place: &str, t: Ty<'tcx>, p: P<'tcx>, dst: Dst, body: impl FnOnce(&mut Fx<'_, 'tcx>)) -> Option<(String, String)> {
    let p = { let mut p = p; while let PatKind::Ref(q, ..) | PatKind::Deref(q) = p.kind { p = q; } p };
    let (q, subs): (_, Vec<Option<P<'tcx>>>) = match p.kind {
        PatKind::TupleStruct(ref q, ps, dd) => { let d = ctor(f, q, p.hir_id).0?; (q, expand(ps, dd, variant(f, d).fields.len())) }
        PatKind::Struct(ref q, fs, _) => { let d = ctor(f, q, p.hir_id).0?; (q, variant(f, d).fields.iter().map(|x| fs.iter().find(|y| y.ident.name == x.name).map(|y| y.pat)).collect()) }
        _ => return None,
    };
    let (d, name, var) = ctor(f, q, p.hir_id);
    if !var { return None; }
    let vd = variant(f, d?);
    let ty::Adt(adt, args) = t.peel_refs().kind() else { return None };
    let named = vd.ctor.is_none();
    let (mut names, mut copy) = (vec![], true);
    for (fd, s) in vd.fields.iter().zip(&subs) {
        let ft = f.cx.norm(fd.ty(f.cx.tcx, args).skip_norm_wip(), f.env);
        copy &= f.copy(ft);
        let n = match s {
            Some(Pat { kind: PatKind::Binding(_, id, n, None), .. }) => f.declare(*id, n.as_str(), f.ty(ft).starts_with("view ")),
            None | Some(Pat { kind: PatKind::Wild, .. }) => f.t("keep"),
            Some(s) if irrefutable(f, s) => { let n = f.t("in"); conds(f, s, &V::place(n.clone())); n }
            _ => return None,
        };
        names.push((field(fd.name.as_str()), n));
    }
    let build = |mv: &str, pre: &str| if named { format!("{name} {{ {} }}", names.iter().map(|(a, b)| if mv.is_empty() && a == b { a.clone() } else { format!("{a}: {pre}{b}") }).collect::<Vec<_>>().join(", ")) } else { format!("{name}({})", names.iter().map(|(_, b)| format!("{pre}{b}")).collect::<Vec<_>>().join(", ")) };
    let full = build("", "");
    let put = format!("{place} = {}", build("m", if copy { "" } else { "move " }));
    let mut lines = vec![];
    let test;
    if copy {
        test = full;
        for (_, n) in &names { lines.push(format!("let {n} = {n}")); }
    } else {
        let gone = if f.k(t) == K::Opt { Some(".None".to_string()) } else { adt.variants().iter().find(|v| v.fields.is_empty()).map(|v| format!(".{}", kw(v.name.as_str()))).or_else(|| f.cx.hole(t.peel_refs(), f.env)) };
        let take = match gone { Some(g) => format!("std.mem.replace(mut {place}, {g})"), None if !place.contains('[') => format!("move {place}"), None => { f.cx.gap("write through an element's enum payload, no empty variant", p.span); return None; } };
        lines.push(format!("let {full} = {take} else {{\nreturn rt.panic(\"payload\")\n}}"));
        test = if named { format!("{name} {{ .. }}") } else { format!("{name}({})", vec!["_"; names.len()].join(", ")) };
    }
    f.restores.push(put.clone());
    let b = f.body(body);
    f.restores.pop();
    let ends = b.lines().last().is_some_and(|l| ["return", "break", "continue", "fail "].iter().any(|k| l.starts_with(k)));
    if ends { lines.push(b); } else if dst == Dst::Val { let o = f.t("out"); lines.push(format!("let {o} = {{\n{b}\n}}\n{put}\n{o}")); } else { lines.push(b); lines.push(put); }
    Some((test, lines.join("\n")))
}

/// `Some(x)` over `place.as_mut()`: the payload has to step out before it can be written.
fn as_mut<'tcx>(f: &Fx<'_, 'tcx>, init: E<'tcx>, p: P<'tcx>) -> bool {
    let x = strip(f, init);
    if is_opt_mut_ref(f, x) { return false; }
    crate::slot::opt_mut(f, init) && !std::ptr::eq(x, Fx::unblock(init)) && { let mut b = vec![]; bindings(p, &mut b); b.iter().any(|(id, _)| f.mutated.contains(id)) }
}

/// `if let Some(x) = &mut place { .. }` whose body writes `x`.
pub fn mut_if<'tcx>(f: &mut Fx<'_, 'tcx>, c: E<'tcx>, a: E<'tcx>, b: Option<E<'tcx>>, dst: Dst) -> Option<String> {
    let ExprKind::Let(l) = Fx::unblock(c).kind else { return None };
    if !mutating(f, l.pat) || is_opt_mut_ref(f, strip(f, l.init)) { return None; }
    if let Some(s) = some_pat(f, l.pat) {
        if crate::slot::slot_probe(f, l.init) {
            if irrefutable(f, s) || b.is_some() { return None; }
            let sl = crate::slot::slot(f, l.init)?;
            let et = f.inst_ty(f.tr.pat_ty(s));
            let (p, body) = checkout(f, &sl.place, et, s, dst, |f| f.tail(a, dst))?;
            let test = match sl.test { Test::Bool(b) => b, Test::Some(x, i) => format!("{x} is .Some({i})") };
            let pre = if sl.pre.is_empty() { String::new() } else { format!("{}\n", sl.pre.join("\n")) };
            return Some(format!("if {test} {{\n{pre}if {} is {p} {{\n{body}\n}}\n}}", sl.place));
        }
    }
    let x = strip(f, l.init);
    let v = f.ex(x, true);
    if !v.place { return None; }
    let t = f.ety(x);
    let (p, body) = match checkout(f, &v.s, t, l.pat, dst, |f| f.tail(a, dst)) {
        Some(x) => x,
        None => return None,
    };
    let mut s = format!("if {} is {p} {{\n{body}\n}}", v.at(5));
    if let Some(b) = b { let e = f.block_text(b, dst); if !e.is_empty() { s.push_str(&format!(" else {{\n{e}\n}}")); } }
    Some(s)
}

fn opaque_variant_pat<'tcx>(f: &Fx<'_, 'tcx>, p: &'tcx hir::Pat<'tcx>) -> bool {
    use rustc_hir::def::{CtorOf, DefKind, Res};
    match p.kind {
        PatKind::Or(ps) | PatKind::Tuple(ps, _) => ps.iter().any(|q| opaque_variant_pat(f, q)),
        PatKind::Ref(q, ..) | PatKind::Deref(q) | PatKind::Binding(_, _, _, Some(q)) => opaque_variant_pat(f, q),
        PatKind::TupleStruct(ref q, ps, _) => {
            let is_opaque = matches!(f.tr.qpath_res(q, p.hir_id), Res::Def(DefKind::Variant | DefKind::Ctor(CtorOf::Variant, _), _)) && f.ty(f.inst_ty(f.tr.pat_ty(p)).peel_refs()) == "rt.Opaque";
            is_opaque || ps.iter().any(|q| opaque_variant_pat(f, q))
        }
        PatKind::Struct(ref q, fs, _) => {
            let is_opaque = matches!(f.tr.qpath_res(q, p.hir_id), Res::Def(DefKind::Variant | DefKind::Ctor(CtorOf::Variant, _), _)) && f.ty(f.inst_ty(f.tr.pat_ty(p)).peel_refs()) == "rt.Opaque";
            is_opaque || fs.iter().any(|x| opaque_variant_pat(f, x.pat))
        }
        PatKind::Expr(e) => match e.kind {
            hir::PatExprKind::Path(ref q) => matches!(f.tr.qpath_res(q, p.hir_id), Res::Def(DefKind::Variant | DefKind::Ctor(CtorOf::Variant, _), _)) && f.ty(f.inst_ty(f.tr.pat_ty(p)).peel_refs()) == "rt.Opaque",
            _ => false,
        },
        _ => false,
    }
}

pub fn match_text<'tcx>(f: &mut Fx<'_, 'tcx>, s: E<'tcx>, arms: &'tcx [hir::Arm<'tcx>], dst: Dst, _e: E<'tcx>) -> String {
    if arms.iter().any(|a| opaque_variant_pat(f, a.pat)) { return f.todo("match on external enum", _e).s; }
    let x = strip(f, s);
    // `match v.get_mut(i) { Some(x) => .., None => .. }`
    if let Some(ai) = arms.iter().position(|a| some_pat(f, a.pat).is_some()) {
        if arms.len() == 2 && arms.iter().all(|a| a.guard.is_none()) && crate::slot::slot_probe(f, s) {
            let n0 = f.opens.len();
            if let Some(sl) = crate::slot::slot(f, s) {
                conds_ref(f, some_pat(f, arms[ai].pat).unwrap(), &sl);
                let b = f.body(|f| { f.lines.extend(sl.pre); f.tail(arms[ai].body, dst) });
                let e = f.body(|f| { f.undo(n0); f.tail(arms[1 - ai].body, dst) });
                let c = match sl.test { Test::Bool(b) => b, Test::Some(x, i) => format!("{x} is .Some({i})") };
                return format!("if {c} {{\n{b}\n}} else {{\n{e}\n}}");
            }
        }
    }
    let t = f.ety(x);
    let tup = if let ExprKind::Tup(es) = x.kind { Some(es) } else { None };
    let chain = arms.iter().any(|a| a.guard.is_some_and(|g| busy(f, g))) || arms.iter().any(|a| has_slice(a.pat)) || t.peel_refs().is_floating_point() || tup.is_some_and(|es| es.iter().any(|e| { let e = strip(f, e); let t = f.ety(e); !f.copy(t) && !t.is_ref() || f.k(t) != K::Str && !f.copy(t) }));
    if chain { return chain_text(f, x, tup, arms, dst); }
    let v = f.ex(x, false);
    let mut v = crate::stdmap::named(f, v, t);
    let pats: Vec<P<'tcx>> = arms.iter().map(|a| a.pat).collect();
    let mv = moves(f, &pats) && v.place;
    if v.place && !mv && v.s.contains(['[', '(']) && !f.copy(t) && !pats.iter().any(|p| mutating(f, p)) && f.k(t) != K::Str {
        let n = f.t("of");
        let ts = f.ty(t.peel_refs());
        f.emit(format!("let {n}: view {ts} = {}", v.s));
        v = V::place(n);
    } else if !v.place && t.is_ref() && v.s.ends_with(['?', ')']) && !v.s.starts_with("rt.") && f.ty(t).starts_with("view ") && f.k(t) != K::Str && !f.copy(t.peel_refs()) {
        // A payload can be handed on only when its owner has a name.
        let n = f.t("of");
        let ts = f.ty(t);
        f.emit(format!("let {n}: {ts} = {}", v.at(1)));
        v = V::place(n);
    }
    let mut out = vec![];
    let mut wild = false;
    let mut guarded = false;
    for a in arms {
        let mut extra = vec![];
        if mutating(f, a.pat) {
            if a.guard.is_none() && v.place {
                if let Some((p, b)) = checkout(f, &v.s, t, a.pat, dst, |f| f.tail(a.body, dst)) { out.push(format!("{p} => {{\n{b}\n}}")); continue; }
            }
            if v.place && a.pat.span.lo().0 > 0 {
                let (n, o) = (f.lines.len(), f.opens.len());
                let mut list = vec![];
                for a in arms { match a.pat.kind { PatKind::Or(ps) => for p in ps { list.push((p, a)); }, _ => list.push((a.pat, a)) } }
                let mut r = None;
                let b = f.body(|f| { r = lend_chain(f, &v, t, &list, dst); });
                if r.is_some() { return format!("{{\n{b}\n}}"); }
                f.lines.truncate(n); f.opens.truncate(o);
            }
            let r = f.cx.gap("write through a nested or guarded payload", a.pat.span);
            let p = pat(f, a.pat, &mut extra);
            out.push(format!("{p} => {{\nrt.todo({})\n}}", crate::lit::str_lit(&r)));
            continue;
        }
        let p = pat(f, a.pat, &mut extra);
        if let Some(g) = a.guard { let g = f.nested(|f| V::bin(f.cond(g), 3)); extra.push(g.at(3)); }
        if extra.is_empty() && (p == "_" || matches!(a.pat.kind, PatKind::Binding(..))) { wild = true; }
        guarded |= !extra.is_empty() && a.guard.is_none();
        let g = if extra.is_empty() { String::new() } else { format!(" if {}", extra.join(" && ")) };
        let mut mut_rebinds = vec![];
        let mut bs = vec![];
        bindings(a.pat, &mut bs);
        for (bid, bp) in bs {
            if let PatKind::Binding(m, _, _, _) = bp.kind {
                if m.1.is_mut() && !byref(f, bp) {
                    if let Some(loc) = f.locals.get(&bid) {
                        if !loc.v.s.contains(['[', '.']) {
                            mut_rebinds.push(format!("let {} = {}", loc.v.s, loc.v.s));
                        }
                    }
                }
            }
        }
        let b = f.body(|f| { f.lines.extend(mut_rebinds); f.tail(a.body, dst) });
        let needs_braces = b.contains('\n') || b.starts_with("let ") || b == "continue" || b == "break" || b.starts_with("break ") || b == "return" || b.starts_with("return ");
        let b = if b.is_empty() { "{}".into() } else if !needs_braces { b } else { format!("{{\n{b}\n}}") };
        out.push(format!("{p}{g} => {b}"));
    }
    if guarded && !wild { out.push(format!("_ => {}", if dst == Dst::Unit { "rt.panic<()>(\"unreachable\")".into() } else { f.diverge() })); }
    format!("match {} {{\n{}\n}}", if mv { format!("move {}", v.s) } else { v.at(1) }, out.join("\n"))
}

/// Emits a match that writes through nested payloads as one `if` per pattern, each lending what it needs.
fn lend_chain<'tcx>(f: &mut Fx<'_, 'tcx>, v: &V, t: Ty<'tcx>, list: &[(P<'tcx>, &'tcx hir::Arm<'tcx>)], dst: Dst) -> Option<()> {
    let Some(&(p, a)) = list.first() else { f.emit("rt.panic(\"unreachable\")"); return Some(()) };
    let n = f.opens.len();
    let mut c = if mutating(f, p) { f.payload(p, v, t)? } else { conds(f, p, v) };
    // The body names the bindings of the first alternative.
    let (mut b0, mut b1) = (vec![], vec![]);
    bindings(a.pat, &mut b0);
    bindings(p, &mut b1);
    for (id, q) in &b0 { if let PatKind::Binding(_, _, name, _) = q.kind { for (j, r) in &b1 { if let PatKind::Binding(_, _, m, _) = r.kind { if m.name == name.name && j != id { if let Some(l) = f.locals.get(j).map(|l| crate::fx::Local { v: l.v.clone(), iter: l.iter }) { f.locals.insert(*id, l); } } } } } }
    if let Some(g) = a.guard { let g = f.nested(|f| V::bin(f.cond(g), 3)); c.push(g.at(3)); }
    if c.is_empty() { f.tail(a.body, dst); return Some(()); }
    let b = f.body(|f| f.tail(a.body, dst));
    let mut r = None;
    let e = f.body(|f| { f.undo(n); r = lend_chain(f, v, t, &list[1..], dst); });
    r?;
    f.emit(format!("if {} {{\n{b}\n}} else {{\n{e}\n}}", c.join(" && ")));
    Some(())
}

/// `match` as an `if` chain, for scrutinees Blood cannot match on directly.
fn chain_text<'tcx>(f: &mut Fx<'_, 'tcx>, x: E<'tcx>, tup: Option<&'tcx [hir::Expr<'tcx>]>, arms: &'tcx [hir::Arm<'tcx>], dst: Dst) -> String {
    let mut name = |f: &mut Fx<'_, 'tcx>, e: E<'tcx>| {
        let e = strip(f, e);
        let v = f.ex(e, false);
        if v.place && !v.s.contains(['[', '(']) { return v; }
        let n = f.t("of");
        let t = f.ety(e);
        if v.place && !f.copy(t) { let ts = f.ty(t.peel_refs()); f.emit(format!("let {n}: view {} = {}", ts.trim_start_matches("view "), v.s)); } else { f.emit(format!("let {n} = {}", v.s)); }
        V { view: v.view, ..V::place(n) }
    };
    let v = match tup { Some(es) => V { parts: es.iter().map(|e| name(f, e)).collect(), ..V::default() }, None => name(f, x) };
    let mut s = String::new();
    let mut closed = false;
    for a in arms {
        let mut c = conds(f, a.pat, &v);
        if let Some(g) = a.guard { let g = f.nested(|f| V::bin(f.cond(g), 3)); c.push(g.at(3)); }
        let b = f.block_text(a.body, dst);
        if c.is_empty() {
            if s.is_empty() { return format!("{{\n{b}\n}}"); }
            s.push_str(&format!(" else {{\n{b}\n}}"));
            closed = true;
            break;
        }
        if !s.is_empty() { s.push_str(" else "); }
        s.push_str(&format!("if {} {{\n{b}\n}}", c.join(" && ")));
    }
    if !closed && dst != Dst::Unit { s.push_str(" else {\nrt.panic(\"unreachable\")\n}"); }
    s
}

pub fn let_else<'tcx>(f: &mut Fx<'_, 'tcx>, p: P<'tcx>, init: E<'tcx>, els: &'tcx hir::Block<'tcx>) {
    // `(Some(a), Some(b)) = (&x, &y)`: one part after the other, each read in place.
    if let (hir::PatKind::Tuple(ps, dots), ExprKind::Tup(xs)) = (p.kind, Fx::unblock(init).kind) {
        if dots.as_opt_usize().is_none() && ps.len() == xs.len() && xs.iter().all(|x| f.ety(x).is_ref() || matches!(strip(f, x).kind, ExprKind::Path(_) | ExprKind::Field(..))) { for (p, x) in ps.iter().zip(xs) { let_else(f, p, x, els); } return; }
    }
    let e = f.body(|f| f.block(els, Dst::Unit));
    let e = match e.rfind('\n').map_or(0, |i| i + 1) {
        i if e[i..].starts_with("rt.panic") => format!("{}return {}", &e[..i], e[i..].replacen("rt.panic<()>", "rt.panic", 1)),
        i if !["return", "fail ", "break", "continue"].iter().any(|k| e[i..].starts_with(k)) => {
            if e.is_empty() { "return rt.panic(\"unreachable\")".into() } else { format!("{e}\nreturn rt.panic(\"unreachable\")") }
        }
        _ => e,
    };
    if let Some(s) = some_pat(f, p) {
        if let Some(sl) = crate::slot::slot(f, init) {
            conds_ref(f, s, &sl);
            match sl.test {
                Test::Bool(b) => f.emit(format!("if !({b}) {{\n{e}\n}}")),
                Test::Some(x, i) => f.emit(format!("let .Some({i}) = {x} else {{\n{e}\n}}")),
            }
            f.lines.extend(sl.pre);
            return;
        }
    }
    let x = strip(f, init);
    if !is_opt_mut_ref(f, x) && (mutating(f, p) || as_mut(f, init, p)) {
        let n = f.opens.len();
        let (v, t) = f.mut_place(init, true);
        if v.place { if let Some(c) = f.payload(p, &v, t) { let u = f.body(|f| { f.undo(n); f.emit(e.clone()) }); f.emit(format!("if !({}) {{\n{u}\n}}", c.join(" && "))); return; } }
        let r = f.cx.gap("let-else binding written through", p.span); f.emit(format!("rt.todo<()>({})", crate::lit::str_lit(&r))); }
    let v = f.ex(x, false);
    let xt = f.ety(x);
    let v = crate::stdmap::named(f, v, xt);
    let mut extra = vec![];
    let mv = moves(f, &[p]) && v.place;
    let s = pat(f, p, &mut extra);
    if s.chars().all(|c| c.is_alphanumeric() || c == '_') { f.emit(format!("let {s} = {}{}", if mv { "move " } else { "" }, v.at(1))); }
    else { f.emit(format!("let {s} = {}{} else {{\n{e}\n}}", if mv { "move " } else { "" }, v.at(1))); }
    if !extra.is_empty() {
        let mut guards = vec![];
        for c in extra {
            if let Some((scrut, pat_s)) = c.split_once(" is ") {
                if (pat_s.contains('(') || pat_s.contains('{')) && !pat_s.ends_with("(_)") && !scrut.contains("&&") && !scrut.contains("||") {
                    if !guards.is_empty() {
                        f.emit(format!("if !({}) {{\n{e}\n}}", guards.join(" && ")));
                        guards.clear();
                    }
                    f.emit(format!("let {pat_s} = {scrut} else {{\n{e}\n}}"));
                    continue;
                }
            }
            guards.push(c);
        }
        if !guards.is_empty() { f.emit(format!("if !({}) {{\n{e}\n}}", guards.join(" && "))); }
    }
}

pub fn let_pat<'tcx>(f: &mut Fx<'_, 'tcx>, p: P<'tcx>, init: E<'tcx>) {
    let t = f.inst_ty(f.tr.pat_ty(p));
    match p.kind {
        PatKind::Wild => { f.tail(init, Dst::Unit); }
        PatKind::Binding(_, id, name, None) => let_name(f, id, name.as_str(), t, init),
        PatKind::Tuple(ps, dd) if dd.as_opt_usize().is_none() => {
            let x = strip(f, init);
            if let ExprKind::Tup(es) = x.kind {
                if es.len() == ps.len() && ps.iter().all(|p| matches!(p.kind, PatKind::Binding(..) | PatKind::Wild)) && !rebound(ps, es) {
                    // Separate lets read the old values only if no name is reused.
                    let mut names: Vec<String> = vec![];
                    let mut binds = vec![];
                    for (p, e) in ps.iter().zip(es) {
                        if let PatKind::Binding(_, id, n, _) = p.kind { let l = f.lines.len(); let_name(f, id, n.as_str(), f.inst_ty(f.tr.pat_ty(p)), e); names.push(n.to_string()); binds.push(l); } else { f.tail(e, Dst::Unit); }
                    }
                    return;
                }
            }
            let v = f.ex(x, false);
            if v.place && !f.copy(f.ety(x)) && !moves(f, &[p]) { conds(f, p, &v); return; }
            let simple = ps.iter().all(|p| matches!(p.kind, PatKind::Binding(_, _, _, None) | PatKind::Wild | PatKind::Tuple(..)));
            if simple && v.parts.is_empty() {
                let mut extra = vec![];
                let s = pat(f, p, &mut extra);
                let ts = if v.p == 0 { format!(": {}", f.ty(t)) } else { String::new() };
                f.emit(format!("let {s}{ts} = {}{}", if v.place && !f.copy(t) { "move " } else { "" }, v.at(1)));
                return;
            }
            let n = f.t("tup");
            f.emit(format!("let {n} = {}", v.at(1)));
            conds(f, p, &V::place(n));
        }
        _ => {
            let x = strip(f, init);
            let v = f.ex(x, false);
            let mut has_var = false;
            p.walk(|q| {
                if let PatKind::TupleStruct(ref qp, ..) | PatKind::Struct(ref qp, ..) = q.kind {
                    if ctor(f, qp, q.hir_id).2 { has_var = true; }
                }
                true
            });
            if has_var {
                let mut extra = vec![];
                let mv = moves(f, &[p]) && v.place;
                let s = pat(f, p, &mut extra);
                f.emit(format!("let {s} = {}{} else {{\nreturn rt.panic(\"unreachable\")\n}}", if mv { "move " } else { "" }, v.at(1)));
                return;
            }
            let v = if v.place { v } else { let n = f.t("tup"); f.emit(format!("let {n} = {}", v.at(1))); V::place(n) };
            conds(f, p, &v);
        }
    }
}

/// `let (x, y) = (min(x, y), max(x, y))`: a later element reads the old value of a name an earlier one binds.
pub fn rebound<'tcx>(ps: &[Pat<'tcx>], es: &'tcx [hir::Expr<'tcx>]) -> bool {
    struct S<'a> { names: &'a [rustc_span::Symbol], hit: bool }
    impl<'v> hir::intravisit::Visitor<'v> for S<'_> {
        fn visit_path(&mut self, p: &hir::Path<'v>, _: HirId) { if let (rustc_hir::def::Res::Local(_), [s]) = (p.res, p.segments) { self.hit |= self.names.contains(&s.ident.name); } }
    }
    let mut names = vec![];
    for (p, e) in ps.iter().zip(es) {
        let mut s = S { names: &names, hit: false };
        hir::intravisit::Visitor::visit_expr(&mut s, e);
        if s.hit { return true; }
        p.each_binding(|_, _, _, n| names.push(n.name));
    }
    false
}

/// A stub that stands for a writable slice has to own its item.
fn held_todo(s: String) -> String {
    let Some(r) = s.strip_prefix("rt.todo<[") else { return s };
    match r.find("]>(") { Some(i) if !r[..i].contains(';') => format!("rt.todo<Vec<{}>>({}", &r[..i], &r[i + 3..]), _ => s }
}

fn let_name<'tcx>(f: &mut Fx<'_, 'tcx>, id: HirId, name: &str, t: Ty<'tcx>, init: E<'tcx>) {
    if let ExprKind::Path(hir::QPath::Resolved(_, p)) = strip(f, init).kind { if let rustc_hir::def::Res::Local(from) = p.res { if let Some(d) = f.dyn_names.get(&from).cloned() { f.dyn_names.insert(id, d); } } }
    let i = Fx::unblock(init);
    if let ExprKind::Closure(c) = i.kind { f.closures.insert(id, c); return; }
    // A closure parameter under a second name: Blood lets no binding hold one.
    if let ExprKind::Path(hir::QPath::Resolved(_, p)) = i.kind { if let hir::def::Res::Local(_) = p.res { if matches!(f.ety(i).kind(), ty::Param(_)) && f.cx.fn_bound(f.ety(i), f.owner).is_some() { let v = f.ex(i, false); f.bind(id, v); return; } } }
    if f.k(t) == K::Iter {
        let v = crate::iter::iter_value(f, i);
        let n = f.declare(id, name, false);
        f.emit(format!("let {n} = {}", v.s));
        return;
    }
    if f.k(t) == K::Guard { let x = strip(f, i); let v = f.ex(x, false); if v.place { let v = stable(f, v); let v = V { s: crate::facts::writable(&v.s), view: false, ..v }; f.bind(id, v); return; } let n = f.declare(id, name, false); f.emit(format!("let {n} = {}", v.at(1))); return; }
    if let ty::Ref(_, u, m) = t.kind() {
        let u = u;
        if m.is_mut() {
            let x = strip(f, i);
            let was_call = matches!(x.kind, ExprKind::Call(..) | ExprKind::MethodCall(..) | ExprKind::Match(_, _, hir::MatchSource::TryDesugar(_)));
            // `match lookup { Some(x) => x, None => return }`
            if let ExprKind::Match(sc, arms, hir::MatchSource::Normal) = x.kind { if arms.len() == 2 && arms.iter().all(|a| a.guard.is_none()) && crate::slot::slot_probe(f, sc) {
                let hit = arms.iter().position(|a| some_pat(f, a.pat).and_then(crate::lend::simple).is_some_and(|b| matches!(strip(f, a.body).kind, ExprKind::Path(hir::QPath::Resolved(_, p)) if p.res == hir::def::Res::Local(b))));
                if let Some(h) = hit { if f.ety(arms[1 - h].body).is_never() {
                    let e = f.body(|f| f.tail(arms[1 - h].body, Dst::Unit));
                    if let Some(sl) = crate::slot::slot(f, sc) {
                        match sl.test { Test::Bool(b) => f.emit(format!("if !({b}) {{\n{e}\n}}")), Test::Some(x, i) => f.emit(format!("let .Some({i}) = {x} else {{\n{e}\n}}")) }
                        f.lines.extend(sl.pre);
                        f.bind(id, V { seq: sl.seq, ..V::place(sl.place) });
                        return;
                    }
                } }
            } }
            if let Some(p) = crate::slot::place_v(f, x) { f.bind(id, p); return; }
            let v = f.ex(x, false);
            if v.place { let v = stable(f, v); f.bind(id, v); return; }
            if was_call {
                let n = f.declare(id, name, false);
                f.emit(format!("let {n} = {}", held_todo(v.at(1))));
                if !matches!(u.kind(), ty::Slice(_)) && f.ety(x).is_ref() { let v = V { seq: 3, ..V::place(format!("{n}[0]")) }; f.bind(id, v); }
                return;
            }
            if !matches!(u.kind(), ty::Slice(_)) { if let Some(v) = f.chosen_place(i, u) { f.bind(id, v); return; } }
            let v = f.todo("mutable reference chosen at run time", i);
            let n = f.declare(id, name, false);
            f.emit(format!("let {n} = {}", held_todo(v.s)));
            if !matches!(u.kind(), ty::Slice(_)) { f.bind(id, V::place(format!("{n}[0]"))); }
            return;
        }
        // `let mut s: &str` keeps its own text where one of its values does not live long enough (`text` in a modes file).
        if f.own_local(id) {
            let v = f.ex(i, true);
            let n = f.declare(id, name, false);
            f.emit(format!("let {n}: str = {}", crate::call::own_str(&v)));
            return;
        }
        let v = f.ex(i, true);
        // Text that a call reads through `&mut self` would keep its owner busy.
        if f.k(u) == K::Str && !v.place {
            let mut c = i;
            loop { match c.kind { ExprKind::Match(x, _, hir::MatchSource::TryDesugar(_)) => { if let ExprKind::Call(_, [x]) = x.kind { c = Fx::unblock(x); } else { break; } } _ => break } }
            if matches!(c.kind, ExprKind::MethodCall(..)) && f.cx.ours_call(f.tr, c) && f.cx.callee(f.tr, c).is_some_and(|d| f.cx.sig(d).inputs().first().is_some_and(|t| t.ref_mutability().is_some_and(|m| m.is_mut()))) {
                let n = f.declare(id, name, false);
                f.emit(format!("let {n}: str = {}", crate::call::own_str(&v)));
                return;
            }
        }
        if v.place && matches!(f.k(u), K::Lock | K::Cell) { let v = stable(f, v); let v = V { s: crate::facts::writable(&v.s), view: false, ..v }; f.bind(id, v); return; }
        if v.place && f.mode.contains("alias") && !f.copy(u) { let v = stable(f, v); f.bind(id, v); return; }
        if f.copy(u) { let n = f.declare(id, name, false); let ts = f.ty(u); f.emit(format!("let {n}: {ts} = {}", v.at(1))); return; }
        let ts = f.ty(t);
        let borrowed = v.place || v.view || v.p == 0 || ts == "view str" && !v.s.ends_with(')') || ts.starts_with('[');
        let n = f.declare(id, name, borrowed && ts.starts_with("view "));
        if borrowed { f.emit(format!("let {n}: {ts} = {}", v.at(1))); } else { f.emit(format!("let {n} = {}", v.at(1))); }
        return;
    }
    let v = f.val(i, true);
    let clear = matches!(i.kind, ExprKind::Struct(..) | ExprKind::Cast(..) | ExprKind::Field(..) | ExprKind::Path(_));
    let n = f.declare(id, name, false);
    let clear = clear || f.cx.callee(f.tr, i).is_some_and(|d| f.cx.gives_own(d));
    if clear && !v.starts_with('.') { f.emit(format!("let {n} = {v}")); } else { let ts = f.ty(t); f.emit(format!("let {n}: {ts} = {v}")); }
}

/// `rt.todo<[u8; 4]>` has brackets that are not an index.
fn s_type(out: &str) -> bool { out.len() < 2 || out.ends_with("<[") || out.ends_with(" [") || out.ends_with("([") }

/// Fixes the index expressions of a place so it can be named more than once.
pub fn stable(f: &mut Fx<'_, '_>, v: V) -> V {
    let mut out = String::new();
    let b: Vec<char> = v.s.chars().collect();
    let mut i = 0;
    while i < b.len() {
        out.push(b[i]);
        if b[i] == '[' {
            let (mut d, mut j) = (1, i + 1);
            while j < b.len() && d > 0 { match b[j] { '[' | '(' | '{' => d += 1, ']' | ')' | '}' => d -= 1, _ => {} } j += 1; }
            let ix: String = b[i + 1..j - 1].iter().collect();
            if s_type(&out) || ix.contains("..") || ix.chars().all(|c| c.is_ascii_digit()) || ix.contains("_t") && ix.chars().all(|c| c.is_alphanumeric() || c == '_') { out.push_str(&ix); }
            else { let n = f.t("at"); f.emit(format!("let {n} = {ix}")); out.push_str(&n); }
            out.push(']');
            i = j;
            continue;
        }
        i += 1;
    }
    V { s: out, ..v }
}
