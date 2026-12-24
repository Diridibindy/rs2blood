//! Iterator chains become loops: every adapter is a line in the loop body, no closure survives.
use crate::fx::{Dst, Fx, E, V};
use crate::types::K;
use rustc_hir as hir;
use rustc_hir::{ExprKind, PatKind};
use rustc_middle::ty::{self, Ty};

type Sink<'k, 'a, 'tcx> = &'k mut dyn FnMut(&mut Fx<'a, 'tcx>, V);

fn meth<'tcx>(f: &Fx<'_, 'tcx>, e: E<'tcx>) -> Option<(String, E<'tcx>, &'tcx [hir::Expr<'tcx>])> {
    match e.kind {
        ExprKind::MethodCall(_, r, a, _) => Some((f.cx.short(f.tr.type_dependent_def_id(e.hir_id)?), r, a)),
        ExprKind::Call(_, a) => { let d = f.cx.callee(f.tr, e)?; if f.cx.ours(d) { return None; } let k = f.cx.short(d); if k == "IntoIterator::into_iter" { Some((k, &a[0], &a[1..])) } else { None } }
        _ => None,
    }
}

fn is_iter<'tcx>(f: &Fx<'_, 'tcx>, t: Ty<'tcx>) -> bool { f.cx.kind(t) == K::Iter || matches!(t.kind(), ty::Ref(_, u, _) if f.cx.kind(u) == K::Iter) }

/// More than one generated loop, so `break` in the body would only leave the inner one.
fn multi<'tcx>(f: &Fx<'_, 'tcx>, e: E<'tcx>) -> bool {
    let e = Fx::unblock(e);
    match meth(f, e) { Some((k, r, _)) => matches!(k.as_str(), "Iterator::flat_map" | "Iterator::flatten" | "Iterator::chain") || (k.starts_with("Iterator::") || k == "IntoIterator::into_iter") && multi(f, r), None => false }
}

/// The other side of a `zip` as something to index (or pop when freshly materialized).
fn indexable<'a, 'tcx>(f: &mut Fx<'a, 'tcx>, e: E<'tcx>) -> (String, Ty<'tcx>, bool) {
    let x = Fx::unblock(e);
    if let Some((m, r, _)) = meth(f, x) { if matches!(m.as_str(), "slice::iter" | "slice::iter_mut") { return (seq(f, r), elem(f, f.aty(r)), false); } }
    if matches!(f.k(f.ety(x)), K::Vec | K::Slice | K::Array) && f.ety(x).is_ref() { return (seq(f, x), elem(f, f.ety(x)), false); }
    let v = to_vec(f, x);
    let n = f.t("xs");
    f.emit(format!("let {n} = {v}"));
    (n, f.cx.tcx.types.unit, true)
}

/// An owned element, ready for `push`.
/// A place standing for `&mut T` as the slice of one item that a value of that type is.
pub fn slice_of(v: &V, t: Ty<'_>) -> Option<String> {
    let ty::Ref(_, u, m) = t.kind() else { return None };
    if !m.is_mut() || matches!(u.kind(), ty::Slice(_) | ty::Str) || !v.place || !v.s.ends_with(']') { return None; }
    if v.seq == 3 { return v.s.strip_suffix("[0]").map(str::to_string); }
    let i = crate::expr::open(&v.s);
    let (b, ix) = (&v.s[..i], &v.s[i + 1..v.s.len() - 1]);
    if ix.contains("..") { return None; }
    Some(if v.seq == 1 { format!("{b}.slice_mut({ix}, {ix} + 1)") } else { format!("rs.sub_mut(mut {b}, {ix}, {ix} + 1)") })
}

/// A borrowed item has to say so before a container takes it.
pub fn held<'tcx>(f: &mut Fx<'_, 'tcx>, s: String, t: Ty<'tcx>) -> String {
    let ts = f.ty(t);
    if !ts.starts_with("view ") || f.k(t) == K::Str || s.starts_with("rt.todo") { return s; }
    let n = f.t("v");
    f.emit(format!("let {n}: {ts} = {s}"));
    n
}

pub fn own_v<'tcx>(f: &Fx<'_, 'tcx>, v: &V, t: Ty<'tcx>) -> String {
    let t = f.cx.norm(t, f.env);
    if !v.parts.is_empty() { if let ty::Tuple(ts) = t.kind() { return format!("({})", v.parts.iter().zip(ts.iter()).map(|(v, t)| own_v(f, v, t)).collect::<Vec<_>>().join(", ")); } }
    if f.copy(t) && !t.is_ref() { return v.at(1); }
    if let Some(s) = slice_of(v, t) { return s; }
    if let ty::Ref(r, u, m) = t.kind() {
        if f.k(u) == K::Str { return crate::call::own_str(v); }
        if r.is_static() && !m.is_mut() && matches!(u.kind(), ty::Adt(..)) && !f.copy(u) { return crate::call::own(v); }
        return v.at(1);
    }
    if v.place { return if v.view { crate::call::own(&v) } else { format!("move {}", v.s) }; }
    v.at(1)
}

fn elem<'tcx>(f: &Fx<'_, 'tcx>, t: Ty<'tcx>) -> Ty<'tcx> {
    match t.peel_refs().kind() { ty::Param(_) => f.cx.owner.get().and_then(|d| f.cx.conv_bound(t.peel_refs(), d)).map(|x| x.1).unwrap_or(f.cx.tcx.types.unit), ty::Slice(e) | ty::Array(e, _) => e, ty::Adt(_, a) => { let u = a.types().nth(0).unwrap(); if let ty::Slice(e) = u.kind() { e } else { u } } _ => f.cx.tcx.types.unit }
}

fn name_v(f: &mut Fx<'_, '_>, v: V, base: &str) -> V {
    if v.place && !v.s.contains('(') || !v.parts.is_empty() { return v; }
    let n = f.t(base);
    f.emit(format!("let {n} = {}", v.at(1)));
    V { view: v.view, ..V::place(n) }
}

/// The sequence as something that can be indexed repeatedly.
fn seq<'a, 'tcx>(f: &mut Fx<'a, 'tcx>, r: E<'tcx>) -> String { crate::slot::base(f, r) }

fn over<'a, 'tcx>(f: &mut Fx<'a, 'tcx>, s: &str, et: Ty<'tcx>, how: How, rev: bool, k: Sink<'_, 'a, 'tcx>) {
    let label = f.next_label.take();
    let hint = f.hint.take();
    let is_view = f.locals.values().any(|l| l.v.s == s && l.v.view) || s.starts_with("cx.rc_") || s.ends_with(')');
    if !rev && how != How::Mut && f.copy(et) && !is_view {
        let x = hint.unwrap_or_else(|| f.t("x"));
        f.in_loop(label, format!("for {x} in {s}"), |f| k(f, V::place(x.clone())));
        return;
    }
    let i = f.t("i");
    // Avoid chained slice-indexing `arr[lo..hi][i]` when mutating, which Blood rejects as a computed place.
    if how == How::Mut && s.ends_with(']') && s.contains("..") {
        if let Some(open) = s.rfind('[') {
            let base_s = &s[..open];
            let inner = &s[open + 1..s.len() - 1];
            if let Some((lo, hi)) = inner.split_once("..") {
                if !hi.starts_with('=') {
                    let lo_s = if lo.is_empty() { "0".to_string() } else { lo.to_string() };
                    let hi_s = if hi.is_empty() { format!("{base_s}.len()") } else { hi.to_string() };
                    f.in_loop(label, format!("for {i} in {lo_s}..{hi_s}"), |f| {
                        let ix = if rev { format!("{hi_s} - 1 - ({i} - {lo_s})") } else { i.clone() };
                        let place = if rev { let j = f.t("j"); f.emit(format!("let {j} = {ix}")); format!("{base_s}[{j}]") } else { format!("{base_s}[{i}]") };
                        k(f, V::place(place));
                    });
                    return;
                }
            }
        }
    }
    f.in_loop(label, format!("for {i} in 0..{s}.len()"), |f| {
        let ix = if rev { format!("{s}.len() - 1 - {i}") } else { i.clone() };
        let place = if rev { let j = f.t("j"); f.emit(format!("let {j} = {ix}")); format!("{s}[{j}]") } else { format!("{s}[{i}]") };
        if how == How::Mut || f.mode.contains("alias") || matches!(et.peel_refs().kind(), ty::Param(_)) { return k(f, V::place(place)); }
        let ts = f.cx.elem(et, f.env);
        let x = hint.clone().unwrap_or_else(|| f.t("x"));
        if ts == "str" { f.emit(format!("let {x}: view str = {place}")); k(f, V::place(x).viewed()) }
        else if ts.starts_with("view ") || f.copy(et) { f.emit(format!("let {x} = {place}")); k(f, V::place(x)); }
        else { f.emit(format!("let {x}: view {ts} = {place}")); k(f, V::place(x).viewed()); }
    });
}

#[derive(Clone, Copy, PartialEq)]
enum How { Ref, Mut }

/// Runs `k` for every item of iterator `e`. `rev` walks backwards.
pub fn each<'a, 'tcx>(f: &mut Fx<'a, 'tcx>, e: E<'tcx>, rev: bool, k: Sink<'_, 'a, 'tcx>) {
    let e = Fx::unblock(e);
    let e = if let ExprKind::AddrOf(_, _, x) = e.kind { if is_iter(f, f.ety(x)) { return by_next(f, x, k); } else { e } } else { e };
    let Some((m, r, args)) = meth(f, e) else { return source(f, e, rev, k) };
    let rt = f.ety(r);
    match m.as_str() {
        "Iterator::map" => each(f, r, rev, &mut |f, v| { let x = crate::call::call_fn(f, &args[0], vec![v]); k(f, x) }),
        "Iterator::filter" => each(f, r, rev, &mut |f, v| {
            let v = name_v(f, v, "x");
            let c = crate::call::call_fn(f, &args[0], vec![v.clone()]);
            let b = f.body(|f| k(f, v));
            f.emit(format!("if {} {{\n{b}\n}}", c.at(1)));
        }),
        "Iterator::filter_map" | "Iterator::map_while" => {
            let stop = m.ends_with("while");
            each(f, r, rev, &mut |f, v| {
                let x = crate::call::call_fn(f, &args[0], vec![v]);
                let n = f.t("some");
                let t = opt_arg(f, &args[0]);
                let view = t.is_some_and(|t| f.ty(t).starts_with("view "));
                let x = match t { Some(t) if x.p == 0 => V::atom(format!("rs.typed<Option<{}>>({})", f.ty(t), x.s)), _ => x };
                let b = f.body(|f| k(f, V { view, ..V::place(n.clone()) }));
                f.emit(format!("if {} is .Some({n}) {{\n{b}\n}}{}", x.at(5), if stop { " else {\nbreak\n}" } else { "" }));
            })
        }
        "Iterator::flat_map" => each(f, r, rev, &mut |f, v| {
            if let ExprKind::Closure(c) = Fx::unblock(&args[0]).kind {
                let body = f.cx.tcx.hir_body(c.body);
                let v = name_v(f, v, "x");
                crate::pat::conds(f, body.params[0].pat, &v);
                f.inlined += 1;
                each_into(f, body.value, k);
                f.inlined -= 1;
            } else { let x = f.todo("flat_map with a function", e); f.emit(x.s); }
        }),
        "Iterator::flatten" => each(f, r, rev, &mut |f, v| {
            let it = f.cx.iter_item(rt.peel_refs()).map(|t| f.cx.norm(t, f.env));
            let v = name_v(f, v, "xs");
            match it {
                Some(t) if matches!(f.k(t), K::Opt | K::Res) => { let n = f.t("some"); let b = f.body(|f| k(f, V::place(n.clone()))); f.emit(format!("if {} is .{}({n}) {{\n{b}\n}}", v.at(5), if f.k(t) == K::Opt { "Some" } else { "Ok" })); }
                Some(t) if matches!(f.k(t), K::Vec | K::Slice | K::Array) => { let et = elem(f, t); if t.is_ref() || f.copy(et) { over(f, &v.s, et, How::Ref, rev, k) } else { let n = f.t("x"); f.in_loop(None, format!("for {n} in move {}", v.s), |f| k(f, V::place(n))); } }
                _ => { let x = f.todo("flatten over this item type", e); f.emit(x.s); }
            }
        }),
        "Iterator::chain" => {
            let (a, b) = (r, &args[0]);
            if rev { each_into_rev(f, b, k); each(f, a, true, k) } else { each(f, a, false, k); each_into(f, b, k) }
        }
        "Iterator::enumerate" => {
            if rev {
                // Only sized sources can be numbered from the end.
                let v = to_vec(f, r);
                let n = f.t("xs");
                f.emit(format!("let {n} = {v}"));
                let i = f.t("i");
                let j = f.t("j");
                let label = f.next_label.take();
                f.in_loop(label, format!("for {i} in 0..{n}.len()"), |f| { f.emit(format!("let {j} = {n}.len() - 1 - {i}")); k(f, V { parts: vec![V::place(j), V::place(format!("{n}[{i}]").replace(&i, &format!("{n}.len() - 1 - {i}")))], ..V::default() }) });
                return;
            }
            let c = f.t("n");
            f.emit(format!("let {c}: u64 = 0"));
            each(f, r, rev, &mut |f, v| {
                let i = f.t("i");
                f.emit(format!("let {i} = {c}\n{c} += 1"));
                k(f, V { parts: vec![V::place(i), v], ..V::default() })
            })
        }
        "Iterator::zip" => {
            let (s, et, own_vec) = indexable(f, &args[0]);
            if own_vec {
                f.emit(format!("{s}.reverse()"));
                each(f, r, rev, &mut |f, v| {
                    let b = f.t("z");
                    f.emit(format!("if {s}.is_empty() {{\nbreak\n}}\nlet {b} = rs.pop(mut {s})"));
                    let _ = et;
                    k(f, V { parts: vec![v, V::place(b)], ..V::default() })
                })
            } else {
                let c = f.t("n");
                f.emit(format!("let {c}: u64 = 0"));
                each(f, r, rev, &mut |f, v| {
                    let i = f.t("i");
                    f.emit(format!("if {c} >= {s}.len() {{\nbreak\n}}\nlet {i} = {c}\n{c} += 1"));
                    let _ = et;
                    k(f, V { parts: vec![v, V::place(format!("{s}[{i}]"))], ..V::default() })
                })
            }
        }
        "Iterator::take" | "Iterator::skip" => {
            let take = m.ends_with("take");
            let n = f.op(&args[0], true);
            let (c, lim) = (f.t("n"), f.t("lim"));
            f.emit(format!("let {lim}: u64 = {}\nlet {c}: u64 = 0", n.at(1)));
            if rev { let x = f.todo("take or skip before rev", e); f.emit(x.s); }
            each(f, r, rev, &mut |f, v| {
                if take { f.emit(format!("if {c} >= {lim} {{\nbreak\n}}\n{c} += 1")); k(f, v) }
                else { f.emit(format!("if {c} < {lim} {{\n{c} += 1\ncontinue\n}}")); k(f, v) }
            })
        }
        "Iterator::step_by" => {
            let n = f.op(&args[0], true);
            let st = f.t("step");
            f.emit(format!("let {st}: u64 = {}", n.at(1)));
            if !n.s.parse::<u64>().is_ok_and(|n| n > 0) { f.emit(format!("if {st} == 0 {{\nrt.panic<()>(\"assertion failed: step != 0\")\n}}")); }
            if step_range(f, r, &st, k) { return; }
            let left = f.t("left");
            f.emit(format!("let {left}: u64 = 0"));
            each(f, r, rev, &mut |f, v| { f.emit(format!("if {left} > 0 {{\n{left} -= 1\ncontinue\n}}\n{left} = {st} - 1")); k(f, v) })
        }
        "Iterator::take_while" => each(f, r, rev, &mut |f, v| { let v = name_v(f, v, "x"); let c = crate::call::call_fn(f, &args[0], vec![v.clone()]); f.emit(format!("if !({}) {{\nbreak\n}}", c.s)); k(f, v) }),
        "Iterator::skip_while" => { let s = f.t("skipping"); f.emit(format!("let {s} = true")); each(f, r, rev, &mut |f, v| { let v = name_v(f, v, "x"); let c = f.nested(|f| crate::call::call_fn(f, &args[0], vec![v.clone()])); f.emit(format!("if {s} && {} {{\ncontinue\n}}\n{s} = false", c.at(3))); k(f, v) }) }
        "Iterator::inspect" => each(f, r, rev, &mut |f, v| { let v = name_v(f, v, "x"); let c = crate::call::call_fn(f, &args[0], vec![v.clone()]); if c.s != "()" { f.emit(c.s); } k(f, v) }),
        "Iterator::cloned" | "Iterator::copied" => {
            let it = f.cx.iter_item(f.ety(e)).map(|t| f.cx.norm(t, f.env));
            each(f, r, rev, &mut |f, v| { if it.is_some_and(|t| f.copy(t)) { k(f, v) } else { let s = crate::call::own(&v); k(f, V::atom(s)) } })
        }
        "Iterator::rev" => { if matches!(meth(f, Fx::unblock(r)).map(|m| m.0).as_deref(), Some("Iterator::take" | "Iterator::skip" | "Iterator::step_by" | "Iterator::zip" | "str::char_indices")) || reversible(f, r).is_none() { return each_vec(f, r, !rev, k); } each(f, r, !rev, k) }
        "Iterator::by_ref" | "Iterator::fuse" | "Iterator::peekable" | "Iterator::into_iter" => each(f, r, rev, k),
        "IntoIterator::into_iter" => {
            if is_iter(f, rt) { return each(f, r, rev, k); }
            into_iter(f, r, rt, rev, k)
        }
        "slice::iter" | "Vec::iter" | "VecDeque::iter" => { let s = seq(f, r); over(f, &s, elem(f, f.aty(r)), How::Ref, rev, k) }
        "slice::iter_mut" | "VecDeque::iter_mut" => { let s = seq(f, r); over(f, &s, elem(f, f.aty(r)), How::Mut, rev, k) }
        "Option::iter" | "Option::into_iter" | "Option::iter_mut" => { let x = crate::pat::strip(f, r); let v = f.ex(x, false); let n = f.t("x"); let b = f.body(|f| k(f, V::place(n.clone()))); f.emit(format!("if {} is .Some({n}) {{\n{b}\n}}", v.at(5))); }
        "HashMap::iter" | "IndexMap::iter" | "HashMap::iter_mut" | "IndexMap::iter_mut" | "HashMap::keys" | "IndexMap::keys" | "HashMap::values" | "IndexMap::values" | "HashMap::values_mut" | "IndexMap::values_mut" => {
            let s = seq(f, r);
            let w = m.rsplit("::").next().unwrap().to_string();
            map_loop(f, &s, f.aty(r), &w, rev, k)
        }
        "BTreeMap::iter" | "BTreeMap::keys" | "BTreeMap::values" | "BTreeMap::iter_mut" | "BTreeMap::values_mut" => { let s = seq(f, r); let w = m.rsplit("::").next().unwrap().to_string(); bmap_loop(f, &s, f.aty(r), &w, rev, e, k) }
        "BTreeMap::range" | "BTreeSet::range" => {
            let s = seq(f, r);
            if let Some((lo, hi)) = btree_bounds(f, &args[0]) {
                let n = f.t("rng");
                f.emit(format!("let {n} = {s}.range_cloned({lo}, {hi})"));
                if m.starts_with("BTreeSet") {
                    over(f, &n, elem(f, f.aty(r)), How::Ref, rev, k);
                } else {
                    let i = f.t("i");
                    let l = f.next_label.take();
                    let el = if rev { format!("{n}[{n}.len() - 1 - {i}]") } else { format!("{n}[{i}]") };
                    f.in_loop(l, format!("for {i} in 0..{n}.len()"), |f| {
                        k(f, V { parts: vec![V::place(format!("{el}.0")), V::place(format!("{el}.1"))], ..V::default() })
                    });
                }
            } else {
                let x = f.todo(format!("std: {}", m.to_lowercase().replace("::", "_")), e);
                f.emit(x.s);
            }
        }
        "HashSet::iter" | "IndexSet::iter" => { let s = seq(f, r); let n = f.t("xs"); f.emit(format!("let {n} = {s}.items_view()")); over(f, &n, elem(f, f.aty(r)), How::Ref, rev, k) }
        "BTreeSet::iter" => { let s = seq(f, r); let n = f.t("xs"); f.emit(format!("let {n} = {s}.to_vec_cloned()")); over(f, &n, elem(f, f.aty(r)), How::Ref, rev, k) }
        "Vec::drain" | "VecDeque::drain" => {
            let s = seq(f, r);
            let n = f.t("xs");
            let full = matches!(f.range(&args[0]), Some((a, b)) if a.is_empty() && b.is_empty());
            if full && m.starts_with("Vec::") { f.emit(format!("let {n} = std.mem.take(mut {s})")); } else { let (a, b) = f.range(&args[0]).unwrap_or_default(); f.emit(format!("let {n} = rs.drain(mut {s}, {}, {})", if a.is_empty() { "0" } else { &a }, if b.is_empty() { format!("{s}.len()") } else { b })); }
            owned(f, &n, rev, elem(f, f.aty(r)), k)
        }
        "HashMap::drain" | "HashMap::into_values" | "HashMap::into_keys" | "IndexMap::into_values" | "IndexMap::into_keys" => {
            let s = if m.ends_with("drain") { let s = seq(f, r); format!("std.mem.take(mut {s})") } else { f.val(r, false) };
            let n = f.t("entries");
            f.emit(format!("let {n} = rs.entries({s})"));
            let x = f.t("x");
            let l = f.next_label.take();
            f.in_loop(l, format!("for {x} in move {n}"), |f| k(f, if m.ends_with("values") { V::place(format!("{x}.1")) } else if m.ends_with("keys") { V::place(format!("{x}.0")) } else { V { parts: vec![V::place(format!("{x}.0")), V::place(format!("{x}.1"))], ..V::default() } }));
        }
        "HashSet::drain" => { let s = seq(f, r); let n = f.t("xs"); f.emit(format!("let {n} = rs.set_take(mut {s})")); owned(f, &n, rev, elem(f, f.aty(r)), k) }
        "str::chars" | "str::char_indices" => {
            let x = crate::pat::strip(f, r);
            let v = f.ex(x, true);
            if rev { let n = f.t("cs"); f.emit(format!("let {n} = rs.{}({})", if m.ends_with("chars") { "chars" } else { "char_at" }, v.s)); let (l, i) = (f.next_label.take(), f.t("i")); f.in_loop(l, format!("for {i} in 0..{n}.len()"), |f| { let c = f.t("c"); f.emit(format!("let {c} = {n}[{n}.len() - 1 - {i}]")); if m.ends_with("chars") { k(f, V::place(c)) } else { k(f, V { parts: vec![V::place(format!("{c}.0")), V::place(format!("{c}.1"))], ..V::default() }) } }); return; }
            let c = f.t("c");
            let l = f.next_label.take();
            if m.ends_with("chars") { let h = f.hint.take().unwrap_or_else(|| format!("{c}h")); f.in_loop(l, format!("for {c} in {}.chars()", v.post()), |f| { f.emit(format!("let {h}: u32 = {c}")); k(f, V::place(h)) }); }
            else { let i = f.t("i"); let h = format!("{c}h"); f.in_loop(l, format!("for ({i}, {c}) in {}.char_indices()", v.post()), |f| { f.emit(format!("let {h}: u32 = {c}")); k(f, V { parts: vec![V::place(i.clone()), V::place(h)], ..V::default() }) }); }
        }
        "str::bytes" => { let x = crate::pat::strip(f, r); let v = f.ex(x, true); let n = f.t("bs"); f.emit(format!("let {n}: [u8] = {}", v.s)); over(f, &n, f.cx.tcx.types.u8, How::Ref, rev, k) }
        "str::encode_utf16" => { let x = crate::pat::strip(f, r); let v = f.ex(x, true); let n = f.t("u16s"); f.emit(format!("let {n} = rs.utf16({})", v.s)); owned(f, &n, rev, f.cx.tcx.types.u16, k) }
        "str::lines" | "str::split_whitespace" | "str::split_ascii_whitespace" => { let x = crate::pat::strip(f, r); let v = f.ex(x, true); let n = f.t("ps"); f.emit(format!("let {n} = rs.{}({})", if m.ends_with("lines") { "lines_views" } else { "split_whitespace_views" }, v.s)); views(f, &n, rev, k) }
        "str::split" | "str::splitn" | "str::rsplitn" | "str::rsplit" | "str::split_terminator" | "str::split_inclusive" | "str::matches" | "str::match_indices" => {
            let x = crate::pat::strip(f, r);
            let v = f.ex(x, true);
            let n = f.t("ps");
            let pi = if m.ends_with("splitn") { 1 } else { 0 };
            if let Some(p) = str_pat(f, &args[pi]) {
                if m == "str::match_indices" { f.emit(format!("let {n} = rs.match_indices({}, {p})", v.s)); let l = f.next_label.take(); let i = f.t("i"); f.in_loop(l, format!("for {i} in 0..{n}.len()"), |f| { let j = if rev { let j = f.t("j"); f.emit(format!("let {j} = {n}.len() - 1 - {i}")); j } else { i.clone() }; k(f, V { parts: vec![V::place(format!("{n}[{j}].0")), V::place(format!("{n}[{j}].1"))], ..V::default() }) }); return; }
                if m == "str::split" { f.emit(format!("let {n} = rs.split_views({}, {p})", v.s)); }
                else { let mut a = vec![v.s]; if pi == 1 { let c = f.op(&args[0], true); a.push(c.s); } a.push(p); let w = m.trim_start_matches("str::").to_string(); f.emit(format!("let {n} = rs.{w}({})", a.join(", "))); }
                return views(f, &n, rev, k);
            }
            // A predicate: cut by hand.
            if m != "str::split" { let x = f.todo(format!("{m} with a predicate"), e); f.emit(x.s); return; }
            let (st, i, c, cs) = (f.t("from"), f.t("i"), f.t("c"), f.t("cuts"));
            f.emit(format!("let {cs}: Vec<(u64, u64)> = []\nlet {st}: u64 = 0"));
            let b = f.body(|f| { f.emit(format!("let {c}h: u32 = {c}")); let t = pred(f, &args[0], V::place(format!("{c}h"))); f.emit(format!("if {} {{\n{cs}.push(({st}, {i}))\n{st} = {i} + rs.utf8_len({c}h)\n}}", t.at(1))); });
            f.emit(format!("for ({i}, {c}) in {}.char_indices() {{\n{b}\n}}\n{cs}.push(({st}, {}.len()))", v.post(), v.post()));
            let l = f.next_label.take();
            let j = f.t("j");
            f.in_loop(l, format!("for {j} in 0..{cs}.len()"), |f| k(f, V::place(format!("{}[{cs}[{j}].0..{cs}[{j}].1]", v.post()))));
        }
        "slice::windows" | "slice::chunks" | "slice::chunks_exact" => {
            let s = seq(f, r);
            let n = f.op(&args[0], true).at(12);
            let i = f.t("i");
            let l = f.next_label.take();
            let (cnt, a, b) = match m.as_str() { "slice::windows" => (format!("if {s}.len() >= {n} {{ {s}.len() - {n} + 1 }} else {{ 0 }}"), i.clone(), format!("{i} + {n}")), "slice::chunks_exact" => (format!("{s}.len() / {n}"), format!("{i} * {n}"), format!("{i} * {n} + {n}")), _ => (format!("({s}.len() + {n} - 1) / {n}"), format!("{i} * {n}"), format!("std.num.min({i} * {n} + {n}, {s}.len())")) };
            let c = f.t("count");
            f.emit(format!("let {c}: u64 = {cnt}"));
            f.in_loop(l, format!("for {i} in 0..{c}"), |f| { let w = f.t("w"); f.emit(format!("let {w} = {s}[{a}..{b}]")); k(f, V::place(w)) });
        }
        _ => source(f, e, rev, k),
    }
}

fn reversible<'tcx>(f: &Fx<'_, 'tcx>, e: E<'tcx>) -> Option<()> {
    match meth(f, Fx::unblock(e)) {
        Some((k, r, _)) => match k.as_str() { "Iterator::map" | "Iterator::filter" | "Iterator::filter_map" | "Iterator::cloned" | "Iterator::copied" | "Iterator::enumerate" | "Iterator::chain" | "Iterator::rev" | "Iterator::inspect" => reversible(f, r), _ if k.starts_with("Iterator::") => None, _ => Some(()) },
        None => Some(()),
    }
}

/// A `char`, `&str`, `String` or `[char]` pattern as the text to search for.
pub fn str_pat<'tcx>(f: &mut Fx<'_, 'tcx>, p: E<'tcx>) -> Option<String> {
    let x = crate::pat::strip(f, p);
    let t = f.ety(x).peel_refs();
    if let ExprKind::Lit(l) = x.kind { if let rustc_ast::LitKind::Char(c) = l.node { return Some(crate::lit::str_lit(&c.to_string())); } }
    if t.is_char() { let v = f.op(x, true); return Some(format!("std.text.from_scalar({})", v.s)); }
    if f.k(t) == K::Str { return Some(f.op(x, true).s); }
    None
}

/// `c` tested against a closure, function or char-set pattern.
pub fn pred<'tcx>(f: &mut Fx<'_, 'tcx>, p: E<'tcx>, c: V) -> V {
    let x = crate::pat::strip(f, p);
    let t = f.ety(x).peel_refs();
    if t.is_char() { let v = f.op(x, true); return V::bin(format!("{} == {}", c.at(6), v.at(6)), 5); }
    if let ExprKind::Array(es) = x.kind { let n = name_v(f, c, "c"); let o: Vec<String> = es.iter().map(|e| { let v = f.op(e, true); format!("{} == {}", n.s, v.at(6)) }).collect(); return V::bin(o.join(" || "), 2); }
    if matches!(f.k(t), K::Array | K::Slice | K::Vec) { let v = f.op(x, true); return V::atom(format!("rs.has({}, {})", v.s, c.s)); }
    f.nested(|f| crate::call::call_fn(f, p, vec![c]))
}

fn views<'a, 'tcx>(f: &mut Fx<'a, 'tcx>, n: &str, rev: bool, k: Sink<'_, 'a, 'tcx>) {
    let l = f.next_label.take();
    let i = f.t("i");
    let x = f.hint.take().unwrap_or_else(|| f.t("p"));
    f.in_loop(l, format!("for {i} in 0..{n}.len()"), |f| { f.emit(format!("let {x}: view str = {n}[{}]", if rev { format!("{n}.len() - 1 - {i}") } else { i.clone() })); k(f, V::place(x).viewed()) });
}

fn owned<'a, 'tcx>(f: &mut Fx<'a, 'tcx>, n: &str, rev: bool, et: Ty<'tcx>, k: Sink<'_, 'a, 'tcx>) {
    if rev { f.emit(format!("{n}.reverse()")); }
    let l = f.next_label.take();
    let x = f.hint.take().unwrap_or_else(|| f.t("x"));
    let mv = if f.copy(et) { "" } else { "move " };
    f.in_loop(l, format!("for {x} in {mv}{n}"), |f| k(f, V::place(x)));
}

fn map_loop<'a, 'tcx>(f: &mut Fx<'a, 'tcx>, s: &str, _t: Ty<'tcx>, w: &str, rev: bool, k: Sink<'_, 'a, 'tcx>) {
    let (ks, vs, i) = (f.t("keys"), f.t("vals"), f.t("i"));
    let mt = w.ends_with("mut");
    let val = format!("let {vs} = {s}.values_view{}()", if mt { "_mut" } else { "" });
    let l = f.next_label.take();
    let ix = |n: &str| if rev { format!("{n}[{n}.len() - 1 - {i}]") } else { format!("{n}[{i}]") };
    let (kp, vp) = (ix(&ks), ix(&vs));
    if w != "keys" { f.emit(val); }
    if w == "keys" || w.starts_with("iter") {
        if mt { f.emit(format!("let {ks} = {s}.keys()")); let v = f.lines.len(); f.lines.swap(v - 1, v - 2); } else { f.emit(format!("let {ks} = {s}.keys_view()")); }
    }
    let n = if w.starts_with("val") { &vs } else { &ks };
    f.in_loop(l, format!("for {i} in 0..{n}.len()"), |f| match w {
        "keys" => k(f, V::place(kp)),
        "values" | "values_mut" => k(f, V { seq: 2, ..V::place(vp) }),
        _ => k(f, V { parts: vec![V::place(kp), V { seq: 2, ..V::place(vp) }], ..V::default() }),
    });
}

fn btree_bounds<'tcx>(f: &mut Fx<'_, 'tcx>, r: E<'tcx>) -> Option<(String, String)> {
    let r = crate::pat::strip(f, r);
    let t = f.ety(r);
    if f.k(t) == K::Range {
        let ty::Adt(a, _) = t.kind() else { return None };
        let rn = f.cx.tcx.item_name(a.did()).to_string();
        let (lo_v, hi_v) = f.bounds(r)?;
        let lo = match lo_v { Some(v) => format!("std.Bound.Included {{ value: {} }}", v.s), None => "std.Bound.Unbounded".into() };
        let hi = match hi_v {
            Some(v) => format!("std.Bound.{} {{ value: {} }}", if rn.ends_with("Inclusive") { "Included" } else { "Excluded" }, v.s),
            None => "std.Bound.Unbounded".into(),
        };
        return Some((lo, hi));
    }
    if let ExprKind::Tup([a, b]) = r.kind {
        let mk = |f: &mut Fx<'_, 'tcx>, e: E<'tcx>| -> Option<String> {
            let e = crate::pat::strip(f, e);
            match e.kind {
                ExprKind::Path(ref q) => {
                    let d = f.tr.qpath_res(q, e.hir_id).opt_def_id()?;
                    let n = f.cx.tcx.item_name(if matches!(f.cx.tcx.def_kind(d), rustc_hir::def::DefKind::Ctor(..)) { f.cx.tcx.parent(d) } else { d }).to_string();
                    (n == "Unbounded").then(|| "std.Bound.Unbounded".into())
                }
                ExprKind::Call(c, [x]) => {
                    let d = f.cx.callee(f.tr, e).or_else(|| if let ExprKind::Path(ref q) = c.kind { f.tr.qpath_res(q, c.hir_id).opt_def_id() } else { None })?;
                    let n = f.cx.tcx.item_name(if matches!(f.cx.tcx.def_kind(d), rustc_hir::def::DefKind::Ctor(..)) { f.cx.tcx.parent(d) } else { d }).to_string();
                    if matches!(n.as_str(), "Included" | "Excluded") {
                        let v = f.op(crate::pat::strip(f, x), true);
                        Some(format!("std.Bound.{n} {{ value: {} }}", v.s))
                    } else { None }
                }
                _ => None,
            }
        };
        return Some((mk(f, a)?, mk(f, b)?));
    }
    None
}

fn bmap_loop<'a, 'tcx>(f: &mut Fx<'a, 'tcx>, s: &str, _t: Ty<'tcx>, w: &str, rev: bool, e: E<'tcx>, k: Sink<'_, 'a, 'tcx>) {
    if w.ends_with("mut") {
        // Each value steps out of the map for its turn.
        let ty::Adt(_, a) = _t.peel_refs().kind() else { let x = f.todo("BTreeMap mutable iteration", e); f.emit(x.s); return };
        let (kt, vt) = (a.types().nth(0).unwrap(), a.types().nth(1).unwrap());
        let label = f.next_label.take();
        f.hint = None;
        let (ks, i, l) = (f.t("keys"), f.t("i"), f.t("bval"));
        let vts = f.ty(vt);
        f.emit(format!("let {ks} = {s}.keys_cloned()"));
        let at = if rev { format!("{ks}[{ks}.len() - 1 - {i}]") } else { format!("{ks}[{i}]") };
        let key = if f.copy(kt) { at.clone() } else { format!("{at}.clone()") };
        f.in_loop(label, format!("for {i} in 0..{ks}.len()"), |f| {
            f.emit(format!("let {l}: Vec<{vts}> = rs.opt_vec({s}.remove({at}))"));
            let n = f.opens.len();
            f.opened(l.clone(), format!("{s}.insert({key}, rs.back(move {l}))"));
            let v = V { seq: 1, ..V::place(format!("{l}[0]")) };
            k(f, if w == "values_mut" { v } else { V { parts: vec![V::place(at.clone()), v], ..V::default() } });
            f.close_all(n);
        });
        return;
    }
    let (n, i) = (f.t("keys"), f.t("i"));
    f.emit(format!("let {n} = {s}.keys_cloned()"));
    let l = f.next_label.take();
    let kp = if rev { format!("{n}[{n}.len() - 1 - {i}]") } else { format!("{n}[{i}]") };
    let vp = V { place: true, ..V::atom(format!("rs.bat({s}, {kp})")) }.viewed();
    f.in_loop(l, format!("for {i} in 0..{n}.len()"), |f| match w {
        "keys" => k(f, V::place(kp)),
        "values" => k(f, vp),
        _ => k(f, V { parts: vec![V::place(kp), vp], ..V::default() }),
    });
}

fn into_iter<'a, 'tcx>(f: &mut Fx<'a, 'tcx>, r: E<'tcx>, rt: Ty<'tcx>, rev: bool, k: Sink<'_, 'a, 'tcx>) {
    let m = rt.ref_mutability();
    let mt = m.is_some_and(|m| m.is_mut());
    match f.k(rt) {
        K::Vec | K::Slice | K::Array | K::Deque => {
            let et = elem(f, rt);
            if m.is_some() { let s = seq(f, r); return over(f, &s, et, if mt { How::Mut } else { How::Ref }, rev, k); }
            if f.k(rt) == K::Array || f.copy(et) { let v = f.ex(r, false); let v = if rev { name_v(f, v, "xs") } else { v }; if f.copy(et) { return over(f, &v.post(), et, How::Ref, rev, k); } let n = f.t("xs"); let ts = f.cx.elem(et, f.env); let _ = ts; f.emit(format!("let {n} = rs.own_vec({})", v.s)); return owned(f, &n, rev, et, k); }
            if f.k(rt) == K::Deque { let v = f.val(r, false); let n = f.t("xs"); f.emit(format!("let {n} = rs.deque_vec({v})")); return owned(f, &n, rev, et, k); }
            let v = f.ex(r, false);
            let n = if v.place && !rev { v.s } else { let n = f.t("xs"); f.emit(format!("let {n} = {}{}", if v.place { "move " } else { "" }, v.at(1))); n };
            owned(f, &n, rev, et, k)
        }
        K::Map => {
            if m.is_some() { let s = seq(f, r); return map_loop(f, &s, rt, if mt { "iter_mut" } else { "iter" }, rev, k); }
            let v = f.val(r, false);
            let (n, x) = (f.t("entries"), f.t("x"));
            f.emit(format!("let {n} = rs.entries({v})"));
            if rev { f.emit(format!("{n}.reverse()")); }
            let l = f.next_label.take();
            f.in_loop(l, format!("for {x} in move {n}"), |f| k(f, V { parts: vec![V::place(format!("{x}.0")), V::place(format!("{x}.1"))], ..V::default() }));
        }
        K::BMap => { let s = seq(f, r); bmap_loop(f, &s, rt, if mt { "iter_mut" } else { "iter" }, rev, r, k) }
        K::Set => {
            let et = elem(f, rt);
            let n = f.t("xs");
            if m.is_some() || f.copy(et) { let s = seq(f, r); f.emit(format!("let {n} = {s}.items_view()")); return over(f, &n, et, How::Ref, rev, k); }
            let v = f.val(r, false);
            f.emit(format!("let {n} = rs.items({v})"));
            owned(f, &n, rev, et, k)
        }
        K::BSet => { let s = seq(f, r); let n = f.t("xs"); f.emit(format!("let {n} = {s}.to_vec_cloned()")); if m.is_some() { over(f, &n, elem(f, rt), How::Ref, rev, k) } else { owned(f, &n, rev, elem(f, rt), k) } }
        K::Opt => { let x = crate::pat::strip(f, r); let v = f.ex(x, false); let n = f.t("x"); let b = f.body(|f| k(f, V::place(n.clone()))); f.emit(format!("if {} is .Some({n}) {{\n{b}\n}}", v.at(5))); }
        K::Range => source(f, r, rev, k),
        _ => source(f, r, rev, k),
    }
}

/// `(a..b).step_by(step)`: jumps from item to item. The next one is worked out before the body, so `continue` is safe,
/// and only when it is still in the range, so nothing overflows.
fn step_range<'a, 'tcx>(f: &mut Fx<'a, 'tcx>, e: E<'tcx>, step: &str, k: Sink<'_, 'a, 'tcx>) -> bool {
    let e = Fx::unblock(e);
    if f.k(f.ety(e)) != K::Range { return false; }
    let ty::Adt(a, args) = f.ety(e).peel_refs().kind() else { return false };
    let name = f.cx.tcx.item_name(a.did());
    let it = args.types().next().unwrap();
    if !matches!(name.as_str(), "Range" | "RangeInclusive") || !it.is_integral() { return false; }
    let incl = name.as_str() == "RangeInclusive";
    let ts = f.ty(it);
    if ts.ends_with("128") { return false; }
    let ends = match e.kind { ExprKind::Struct(_, [a, b], _) => Some((a.expr, b.expr)), ExprKind::Call(_, [a, b]) if incl => Some((a, b)), _ => None };
    let (lo, hi) = match ends {
        Some((a, b)) => (f.op(a, true).at(1), f.op(b, true).at(1)),
        None => { let v = f.ex(e, false); (format!("{}.start", v.post()), format!("{}.end", v.post())) }
    };
    let (at, end, more) = (f.t("at"), f.t("end"), f.t("more"));
    let l = f.next_label.take();
    let n = f.hint.take().unwrap_or_else(|| f.t("i"));
    f.emit(format!("let {at}: {ts} = {lo}\nlet {end}: {ts} = {hi}\nlet {more} = {at} {} {end}", if incl { "<=" } else { "<" }));
    // How far the end is, as an unsigned number: the plain difference may not fit a signed type.
    let wide = if ts.ends_with("64") { ts.clone() } else { "i64".to_string() };
    let up = |x: &str| if wide == ts { x.to_string() } else { format!("{x}.to_i64()") };
    let left = match wide.as_str() { "u64" => format!("{end} - {at}"), _ if wide == ts => format!("{end}.wrapping_sub({at}).to_u64()"), _ => format!("({} - {}).to_u64()", up(&end), up(&at)) };
    let next = match wide.as_str() { "u64" => format!("{at} + {step}"), _ if wide == ts => format!("{at}.wrapping_add({step}.to_i64())"), _ => format!("({} + {step}.to_i64()).to_{ts}()", up(&at)) };
    f.in_loop(l, format!("while {more}"), |f| {
        f.emit(format!("let {n}: {ts} = {at}\nif {left} {} {step} {{\n{at} = {next}\n}} else {{\n{more} = false\n}}", if incl { ">=" } else { ">" }));
        k(f, V::place(n))
    });
    true
}

/// Something that is not an adapter: a range, or a materialised iterator value.
fn source<'a, 'tcx>(f: &mut Fx<'a, 'tcx>, e: E<'tcx>, rev: bool, k: Sink<'_, 'a, 'tcx>) {
    let t = f.ety(e);
    if f.k(t) == K::Range {
        let ty::Adt(a, args) = t.peel_refs().kind() else { return };
        let incl = f.cx.tcx.item_name(a.did()).as_str() == "RangeInclusive";
        let open = f.cx.tcx.item_name(a.did()).as_str() == "RangeFrom";
        let it = args.types().nth(0).unwrap();
        if open {
            let ExprKind::Struct(_, [x], _) = e.kind else { let x = f.todo("open range value", e); f.emit(x.s); return };
            let v = f.op(x.expr, true);
            let ts = f.ty(it);
            let (c, i) = (f.t("n"), f.t("i"));
            f.emit(format!("let {c}: {ts} = {}", v.at(1)));
            let l = f.next_label.take();
            f.in_loop(l, "while true".into(), |f| { f.emit(format!("let {i} = {c}\n{c} += 1")); k(f, V::place(i)) });
            return;
        }
        let (lo, hi) = match (e.kind, incl) {
            (ExprKind::Struct(_, fs, _), _) => { let ts = !matches!(Fx::unblock(fs[0].expr).kind, ExprKind::Lit(_)) || true; (f.op(fs[0].expr, ts && !both_lit(fs) && !matches!(Fx::unblock(fs[0].expr).kind, ExprKind::Unary(..))).at(11), f.op(fs[1].expr, true).at(11)) }
            (ExprKind::Call(_, [a, b]), true) => { let l = !matches!(Fx::unblock(a).kind, ExprKind::Path(_)) && matches!(Fx::unblock(b).kind, ExprKind::Lit(_)); (f.op(a, !l).at(11), f.op(b, true).at(11)) }
            _ => { let v = f.ex(e, false); (format!("{}.start", v.post()), format!("{}.end", v.post())) }
        };
        let l = f.next_label.take();
        let n = f.hint.take().unwrap_or_else(|| f.t("i"));
        let dots = if incl { "..=" } else { ".." };
        if !rev { f.in_loop(l, format!("for {n} in {lo}{dots}{hi}"), |f| k(f, V::place(n))); return; }
        let ts = f.ty(it);
        let (a, b, j) = (f.t("lo"), f.t("hi"), f.t("j"));
        f.emit(format!("let {a}: {ts} = {lo}\nlet {b}: {ts} = {hi}"));
        f.in_loop(l, format!("for {j} in {a}{dots}{b}"), |f| { f.emit(format!("let {n} = {b} - {}({j} - {a})", if incl { "" } else { "1 - " })); k(f, V::place(n)) });
        return;
    }
    if !is_iter(f, t) && !matches!(f.k(t), K::Iter) {
        return into_iter_value(f, e, t, rev, k);
    }
    f.raw_iter = true;
    let v = f.ex(e, false);
    f.raw_iter = false;
    if rev { let n = f.t("xs"); f.emit(format!("let {n} = rs.Iter.rest({})", v.at(1))); let et = f.cx.iter_item(t.peel_refs()).map(|i| f.cx.norm(i, f.env)).unwrap_or(f.cx.tcx.types.unit); owned(f, &n, true, et, k); return; }
    if v.place { return by_next(f, e, k); }
    let n = f.t("it");
    let callee = f.cx.callee(f.tr, Fx::unblock(e)).filter(|d| f.cx.ours(*d));
    let ts = if f.k(t) == K::Iter && !t.is_ref() && callee.is_none() { format!(": {}", f.ty(t)) } else { String::new() };
    f.emit(format!("let {n}{ts} = {}", v.at(1)));
    let l = f.next_label.take();
    let x = f.t("x");
    let gen_item = callee.and_then(|d| f.cx.iter_item(f.cx.fn_out(d)));
    let inst_item = f.cx.iter_item(t.peel_refs()).map(|i| f.cx.norm(i, f.env));
    f.in_loop(l, format!("while {n}.next() is .Some({x})"), |f| {
        if let (Some(gi), Some(ii)) = (gen_item, inst_item) {
            if let (ty::Ref(_, gp, _), ty::Ref(_, u, _)) = (gi.kind(), ii.kind()) {
                if matches!(gp.kind(), ty::Param(_)) && f.copy(u) && !f.ty(u).starts_with("view ") {
                    let y = f.t("v");
                    f.emit(format!("let {y} = rs.own({x})"));
                    return k(f, V::place(y));
                }
            }
            if let (ty::Tuple(gs), ty::Tuple(is)) = (gi.kind(), ii.kind()) {
                if gs.len() == is.len() && gs.iter().zip(is.iter()).any(|(g, i)| matches!((g.kind(), i.kind()), (ty::Ref(_, gp, _), ty::Ref(_, u, _)) if matches!(gp.kind(), ty::Param(_)) && f.copy(u) && !f.ty(u).starts_with("view "))) {
                    let parts = gs.iter().zip(is.iter()).enumerate().map(|(idx, (g, i))| {
                        let fld = format!("{x}.{idx}");
                        if let (ty::Ref(_, gp, _), ty::Ref(_, u, _)) = (g.kind(), i.kind()) {
                            if matches!(gp.kind(), ty::Param(_)) && f.copy(u) && !f.ty(u).starts_with("view ") {
                                return V::atom(format!("rs.own({fld})"));
                            }
                        }
                        V::place(fld)
                    }).collect();
                    return k(f, V { parts, ..V::default() });
                }
            }
        }
        k(f, V::place(x))
    });
}

fn both_lit(fs: &[hir::ExprField<'_>]) -> bool { fs.iter().all(|x| matches!(x.expr.kind, ExprKind::Lit(_))) }

fn into_iter_value<'a, 'tcx>(f: &mut Fx<'a, 'tcx>, e: E<'tcx>, t: Ty<'tcx>, rev: bool, k: Sink<'_, 'a, 'tcx>) {
    match f.k(t) {
        K::Vec | K::Slice | K::Array | K::Deque | K::Map | K::Set | K::BMap | K::BSet | K::Opt => into_iter(f, e, t, rev, k),
        _ => {
            if let ty::Adt(a, _) = t.peel_refs().kind() { if f.cx.ours(a.did()) { let v = f.ex(e, false); let v = name_v(f, v, "it"); let l = f.next_label.take(); let x = f.t("x"); f.in_loop(l, format!("while {}.next() is .Some({x})", v.s), |f| k(f, V::place(x))); return; } }
            let x = f.todo(format!("iterate over {}", f.k_name(t)), e);
            f.emit(x.s);
        }
    }
}

fn by_next<'a, 'tcx>(f: &mut Fx<'a, 'tcx>, e: E<'tcx>, k: Sink<'_, 'a, 'tcx>) {
    let v = f.ex(e, false);
    let l = f.next_label.take();
    let x = f.t("x");
    f.in_loop(l, format!("while {}.next() is .Some({x})", v.post()), |f| k(f, V::place(x)));
}

fn each_into<'a, 'tcx>(f: &mut Fx<'a, 'tcx>, e: E<'tcx>, k: Sink<'_, 'a, 'tcx>) {
    let e = Fx::unblock(e);
    if let ExprKind::Block(b, None) = e.kind { if let Some(x) = b.expr { for s in b.stmts { f.stmt_pub(s); } return each_into(f, x, k); } }
    let t = f.ety(e);
    if is_iter(f, t) || f.k(t) == K::Range || meth(f, e).is_some() { each(f, e, false, k) } else { into_iter(f, e, t, false, k) }
}

fn each_into_rev<'a, 'tcx>(f: &mut Fx<'a, 'tcx>, e: E<'tcx>, k: Sink<'_, 'a, 'tcx>) { let t = f.ety(e); if is_iter(f, t) || f.k(t) == K::Range || meth(f, e).is_some() { each(f, e, true, k) } else { into_iter(f, e, t, true, k) } }

fn each_vec<'a, 'tcx>(f: &mut Fx<'a, 'tcx>, e: E<'tcx>, rev: bool, k: Sink<'_, 'a, 'tcx>) {
    let l = f.next_label.take();
    let h = f.hint.take();
    let v = to_vec(f, e);
    let n = f.t("xs");
    f.emit(format!("let {n} = {v}"));
    f.next_label = l;
    f.hint = h;
    let et = f.cx.iter_item(f.ety(e)).unwrap_or(f.cx.tcx.types.unit);
    owned(f, &n, rev, et, k)
}

fn opt_arg<'tcx>(f: &Fx<'_, 'tcx>, c: E<'tcx>) -> Option<Ty<'tcx>> {
    let (_, o) = match Fx::unblock(c).kind { ExprKind::Closure(c) => { let b = f.cx.tcx.hir_body(c.body); (0, f.ety(b.value)) } _ => (0, f.cx.fn_bound(f.ety(c), f.owner)?.1) };
    if let ty::Adt(_, a) = o.kind() { a.types().next() } else { None }
}

/// `Vec<Item>` holding everything the iterator yields.
pub fn to_vec<'a, 'tcx>(f: &mut Fx<'a, 'tcx>, e: E<'tcx>) -> String {
    if f.inlined > 24 { return f.todo("deep iterator pipeline", e).s; }
    f.inlined += 1;
    let res = to_vec_inner(f, e);
    f.inlined -= 1;
    res
}

fn to_vec_inner<'a, 'tcx>(f: &mut Fx<'a, 'tcx>, e: E<'tcx>) -> String {
    let t = f.ety(e);
    let it = f.cx.iter_item(t.peel_refs()).or_else(|| match f.k(t) { K::Vec | K::Slice | K::Array => { let et = elem(f, t); Some(if t.is_ref() { Ty::new_imm_ref(f.cx.tcx, f.cx.tcx.lifetimes.re_erased, et) } else { et }) } _ => None });
    if !t.is_ref() && f.k(t) == K::Vec { return f.val(e, false); }
    let Some(it) = it else { return f.todo(format!("collect from {}", f.k_name(t)), e).s };
    let ts = f.cx.elem(it, f.env);
    f.nested(|f| {
        let out = f.t("out");
        f.emit(format!("let {out}: Vec<{ts}> = []"));
        each_into(f, e, &mut |f, v| { let s = own_v(f, &v, it); if ts.starts_with("view ") { let r = f.t("v"); f.emit(format!("let {r}: {ts} = {s}\n{out}.push({r})")); } else { f.emit(format!("{out}.push({s})")); } });
        V::atom(out)
    }).at(1)
}

/// An iterator kept in a variable, field or result.
pub fn iter_value<'a, 'tcx>(f: &mut Fx<'a, 'tcx>, e: E<'tcx>) -> V {
    let e = Fx::unblock(e);
    let is_chain = meth(f, e).is_some();
    if !is_chain { f.raw_iter = true; let v = f.ex(e, false); f.raw_iter = false; return v; }
    let v = to_vec(f, e);
    V::atom(format!("rs.Iter.of({v})"))
}

/// `for pat in iter { body }`
/// Whether `e` leaves the loop `id`.
fn breaks<'tcx>(e: E<'tcx>, id: hir::HirId) -> bool {
    struct B(hir::HirId, bool);
    impl<'v> hir::intravisit::Visitor<'v> for B {
        fn visit_expr(&mut self, e: &'v hir::Expr<'v>) {
            if let ExprKind::Break(d, _) = e.kind { if d.target_id == Ok(self.0) { self.1 = true; } }
            hir::intravisit::walk_expr(self, e);
        }
    }
    let mut b = B(id, false);
    hir::intravisit::Visitor::visit_expr(&mut b, e);
    b.1
}

pub fn for_loop<'a, 'tcx>(f: &mut Fx<'a, 'tcx>, s: E<'tcx>, arms: &'tcx [hir::Arm<'tcx>], e: E<'tcx>) {
    // match into_iter(x) { mut iter => loop { match next(&mut iter) { None => break, Some(pat) => body } } }
    let (ExprKind::Call(_, [x]), ExprKind::Loop(b, _, _, _)) = (s.kind, arms[0].body.kind) else { let v = f.todo("for shape", e); f.emit(v.s); return };
    let inner = b.expr.or_else(|| match b.stmts.first()?.kind { hir::StmtKind::Expr(e) | hir::StmtKind::Semi(e) => Some(e), _ => None });
    let Some(ExprKind::Match(_, [_, some], _)) = inner.map(|e| e.kind) else { let v = f.todo("for shape", e); f.emit(v.s); return };
    let pat = match some.pat.kind { PatKind::TupleStruct(_, [p], _) => p, PatKind::Struct(_, [p], _) => p.pat, _ => { let v = f.todo("for shape", e); f.emit(v.s); return } };
    let body = some.body;
    f.hint = match pat.kind { PatKind::Binding(_, _, n, None) => Some(f.cx.var_name(n.as_str())), PatKind::Ref(hir::Pat { kind: PatKind::Binding(_, _, n, None), .. }, ..) => Some(f.cx.var_name(n.as_str())), _ => None };
    f.next_label = Some(arms[0].body.hir_id);
    let k: Sink<'_, 'a, 'tcx> = &mut |f, v| {
        let simple = matches!(pat.kind, PatKind::Binding(..) | PatKind::Ref(..) | PatKind::Wild);
        let v = if v.parts.is_empty() && !v.place && !(simple && matches!(pat.kind, PatKind::Wild)) {
            let n = match pat.kind { PatKind::Binding(_, _, n, _) => f.cx.var_name(n.as_str()), _ => f.t("x") };
            f.emit(format!("let {n} = {}", v.at(1)));
            V { view: v.view, ..V::place(n) }
        } else { v };
        bind_loop(f, pat, v);
        f.tail(body, Dst::Unit);
    };
    let x = Fx::unblock(x);
    let t = f.ety(x);
    // Two sequences to write to: the body once for each, unless it ends the loop.
    if meth(f, x).is_some_and(|m| m.0 == "Iterator::chain") && f.tr.node_type_opt(pat.hir_id).is_some_and(|t| t.ref_mutability().is_some_and(|m| m.is_mut())) && !breaks(body, arms[0].body.hir_id) { f.next_label = None; f.hint = None; return each(f, x, false, k); }
    if multi(f, x) { return each_vec(f, x, false, k); }
    if is_iter(f, t) || f.k(t) == K::Range { each(f, x, false, k) } else { into_iter_value(f, x, t, false, k) }
    f.hint = None;
    f.next_label = None;
}

/// Loop variables that the body reassigns need a real local.
fn bind_loop<'tcx>(f: &mut Fx<'_, 'tcx>, p: &'tcx hir::Pat<'tcx>, v: V) {
    if let (PatKind::Tuple(ps, _), false) = (p.kind, v.parts.is_empty()) {
        if ps.len() == v.parts.len() { for (p, v) in ps.iter().zip(v.parts) { bind_loop(f, p, v); } return; }
    }
    if let PatKind::Binding(m, id, n, None) = p.kind {
        if !v.parts.is_empty() { crate::pat::conds(f, p, &v); return; }
        let t = f.cx.norm(f.tr.node_type(id), f.env);
        let name = f.cx.var_name(n.as_str());
        if v.s != name && (f.copy(t) || m.1.is_mut()) && !t.ref_mutability().is_some_and(|m| m.is_mut()) { let ts = if t.is_ref() { format!(": {}", f.ty(t)) } else { String::new() }; f.emit(format!("let {name}{ts} = {}{}", if f.copy(t) { "" } else { "move " }, v.at(1))); f.declare(id, n.as_str(), ts == ": view str"); return; }
    }
    if let PatKind::Ref(q, ..) = p.kind { return bind_loop(f, q, v); }
    let c = crate::pat::conds(f, p, &v);
    if !c.is_empty() { f.cx.gap("refutable loop pattern", p.span); }
}

/// Consuming iterator methods.
pub fn sink<'a, 'tcx>(f: &mut Fx<'a, 'tcx>, m: &str, r: E<'tcx>, args: &'tcx [hir::Expr<'tcx>], e: E<'tcx>, typed: bool) -> Option<V> {
    let t = f.ety(e);
    let item = f.cx.iter_item(f.ety(r).peel_refs()).or_else(|| if f.k(f.ety(r)) == K::Range { match f.ety(r).peel_refs().kind() { ty::Adt(_, a) => a.types().next(), _ => None } } else { None }).map(|t| f.cx.norm(t, f.env));
    // Stepping an iterator held in a variable.
    let var = { let x = crate::pat::strip(f, r); meth(f, x).is_none() && is_iter(f, f.ety(x)) };
    if var { match m {
        "next" | "peek" | "next_back" | "next_if" | "next_if_eq" => {
            let x = crate::pat::strip(f, r);
            let v = f.ex(x, false);
            let a: Vec<String> = args.iter().map(|a| crate::call::arg(f, a, None, None)).collect();
            return Some(V::atom(format!("{}.{m}({})", v.post(), a.join(", "))));
        }
        "by_ref" => return Some(f.ex(r, typed)),
        _ => {}
    } }
    if m == "find_map" && f.ty(t).contains("view ") {
        // A payload can only be lent on by a function of the element.
        if let (Some((s, src, _)), ExprKind::Closure(c)) = (meth(f, Fx::unblock(r)), Fx::unblock(&args[0]).kind) { if s == "slice::iter" { let s = seq(f, src); let c = crate::call::closure_lit(f, c); return Some(V::atom(format!("rs.find_map({s}, {c})")).viewed()); } }
    }
    if args.len() > 0 && multi(f, r) && matches!(m, "any" | "all" | "find" | "find_map" | "position") {
        let v = to_vec(f, r);
        let n = f.t("xs");
        f.emit(format!("let {n} = {v}"));
        return Some(stop_sink(f, m, args, t, item?, e, &mut |f, k| owned(f, &n, false, item.unwrap(), k)));
    }
    let ts = f.ty(t);
    Some(match m {
        "any" | "all" | "find" | "find_map" | "position" | "rposition" => stop_sink(f, if m == "rposition" { "position" } else { m }, args, t, item?, e, &mut |f, k| each(f, r, false, k)),
        "next" | "last" | "nth" | "next_back" => {
            let it = item?;
            f.nested(|f| {
                let o = f.t("got");
                f.emit(format!("let {o}: {ts} = .None"));
                let (n, c) = if m == "nth" { let v = f.op(&args[0], true); let c = f.t("n"); f.emit(format!("let {c}: u64 = 0")); (v.at(6), c) } else { (String::new(), String::new()) };
                each(f, r, m == "next_back", &mut |f, v| {
                    let s = keep(f, &v, it);
                    match m { "last" => f.emit(format!("{o} = .Some({s})")), "nth" => f.emit(format!("if {c} == {n} {{\n{o} = .Some({s})\nbreak\n}}\n{c} += 1")), _ => f.emit(format!("{o} = .Some({s})\nbreak")) }
                });
                V::atom(o)
            })
        }
        "count" => f.nested(|f| { let o = f.t("n"); f.emit(format!("let {o}: u64 = 0")); each(f, r, false, &mut |f, _| f.emit(format!("{o} += 1"))); V::atom(o) }),
        "sum" | "product" => f.nested(|f| { let o = f.t("acc"); let z = if m == "sum" { "0" } else { "1" }; f.emit(format!("let {o}: {ts} = {z}{}", if t.is_floating_point() { ".0" } else { "" })); each(f, r, false, &mut |f, v| f.emit(format!("{o} {}= {}", if m == "sum" { "+" } else { "*" }, v.at(1)))); V::atom(o) }),
        "for_each" => { each(f, r, false, &mut |f, v| { let x = crate::call::call_fn(f, &args[0], vec![v]); if x.s != "()" { f.emit(x.s); } }); V::atom("()") }
        "fold" => f.nested(|f| {
            let i = f.val(&args[0], true);
            let o = f.t("acc");
            f.emit(format!("let {o}: {ts} = {i}"));
            each(f, r, false, &mut |f, v| { let x = f.nested(|f| crate::call::call_fn(f, &args[1], vec![V::place(o.clone()), v])); f.emit(format!("{o} = {}", x.at(1))); });
            V::atom(o)
        }),
        "min" | "max" | "min_by" | "max_by" | "min_by_key" | "max_by_key" | "reduce" => {
            let it = item?;
            f.nested(|f| {
                let (o, x) = (f.t("best"), f.t("x"));
                f.emit(format!("let {o}: {ts} = .None"));
                let view = f.ty(it).starts_with("view ");
                each(f, r, false, &mut |f, v| {
                    let v = name_v(f, v, "x");
                    let cur = V { view, ..V::place(x.clone()) };
                    let test = f.nested(|f| match m {
                        "min" | "max" => V::bin(format!("{} {} {}", v.at(6), if m == "min" { "<" } else { ">=" }, x), 6),
                        "min_by" | "max_by" => { let c = crate::call::call_fn(f, &args[0], vec![v.clone(), cur.clone()]); V::bin(if m == "min_by" { format!("{} is .Less", c.at(5)) } else { format!("!({} is .Less)", c.at(5)) }, 4) }
                        "reduce" => V::atom("true"),
                        _ => { let a = crate::call::call_fn(f, &args[0], vec![v.clone()]); let b = crate::call::call_fn(f, &args[0], vec![cur.clone()]); V::bin(format!("{} {} {}", a.at(7), if m == "min_by_key" { "<" } else { ">=" }, b.at(7)), 6) }
                    });
                    let s = keep(f, &v, it);
                    if m == "reduce" { let y = f.nested(|f| crate::call::call_fn(f, &args[0], vec![cur.clone(), v.clone()])); f.emit(format!("{o} = match {o} {{\n.Some({x}) => .Some({})\n.None => .Some({s})\n}}", y.at(1))); return; }
                    f.emit(format!("if match {o} {{\n.Some({x}) => {}\n.None => true\n}} {{\n{o} = .Some({s})\n}}", test.at(1)));
                });
                V::atom(o)
            })
        }
        "collect" => return Some(collect(f, r, t, item?, e)),
        "partition" => {
            let it = item?;
            let ts = f.cx.elem(it, f.env);
            f.nested(|f| {
                let (a, b) = (f.t("yes"), f.t("no"));
                f.emit(format!("let {a}: Vec<{ts}> = []\nlet {b}: Vec<{ts}> = []"));
                each(f, r, false, &mut |f, v| { let v = name_v(f, v, "x"); let c = crate::call::call_fn(f, &args[0], vec![v.clone()]); let s = own_v(f, &v, it); f.emit(format!("if {} {{\n{a}.push({s})\n}} else {{\n{b}.push({s})\n}}", c.at(1))); });
                V::atom(format!("(move {a}, move {b})"))
            })
        }
        "eq" => { let (a, b) = (to_vec(f, r), to_vec(f, &args[0])); V::bin(format!("{a} == {b}"), 5) }
        "next_if" | "peek" | "size_hint" | "len" | "cmp" | "scan" | "try_fold" | "try_for_each" | "unzip" | "sum_by" | "is_sorted" => { if m == "len" { let v = to_vec(f, r); return Some(V::atom(format!("{}.len()", V::bin(v.clone(), if v.contains(['\n', ' ']) { 0 } else { 100 }).post()))); } f.todo(format!("Iterator::{m}"), e) }
        _ => return Some(iter_value(f, e)),
    })
}

/// An item that outlives its loop step, in an `Option<Item>`.
fn keep<'tcx>(f: &Fx<'_, 'tcx>, v: &V, t: Ty<'tcx>) -> String { if t.is_ref() { if f.k(t) == K::Str || f.ty(t).starts_with("view ") || f.copy(t.peel_refs()) { return v.at(1); } } own_v(f, v, t) }

fn stop_sink<'a, 'tcx>(f: &mut Fx<'a, 'tcx>, m: &str, args: &'tcx [hir::Expr<'tcx>], t: Ty<'tcx>, item: Ty<'tcx>, _e: E<'tcx>, run: &mut dyn FnMut(&mut Fx<'a, 'tcx>, Sink<'_, 'a, 'tcx>)) -> V {
    let ts = f.ty(t);
    f.nested(|f| {
        let o = f.t(match m { "any" | "all" => "ok", _ => "got" });
        f.emit(format!("let {o}: {ts} = {}", match m { "any" => "false", "all" => "true", _ => ".None" }));
        let c = if m == "position" { let c = f.t("n"); f.emit(format!("let {c}: u64 = 0")); c } else { String::new() };
        run(f, &mut |f, v| {
            let v = if m == "find" { name_v(f, v, "x") } else { v };
            let x = crate::call::call_fn(f, &args[0], vec![v.clone()]);
            match m {
                "any" => f.emit(format!("if {} {{\n{o} = true\nbreak\n}}", x.at(1))),
                "all" => f.emit(format!("if !{} {{\n{o} = false\nbreak\n}}", x.at(90))),
                "position" => f.emit(format!("if {} {{\n{o} = .Some({c})\nbreak\n}}\n{c} += 1", x.at(1))),
                "find" => { let s = keep(f, &v, item); f.emit(format!("if {} {{\n{o} = .Some({s})\nbreak\n}}", x.at(1))) }
                _ => { let n = f.t("some"); let x = if x.p == 0 { V::atom(format!("rs.typed<{ts}>({})", x.s)) } else { x }; f.emit(format!("if {} is .Some({n}) {{\n{o} = .Some({n})\nbreak\n}}", x.at(5))) }
            }
        });
        V::atom(o)
    })
}

/// The statement that adds one item to a container of type `t`.
fn add<'tcx>(f: &mut Fx<'_, 'tcx>, out: &str, t: Ty<'tcx>, item: Ty<'tcx>, v: &V) -> Option<String> {
    let kv = |f: &mut Fx<'_, 'tcx>| -> (String, String) {
        if v.parts.len() == 2 { if let ty::Tuple(ts) = item.kind() { return (own_v(f, &v.parts[0], ts[0]), own_v(f, &v.parts[1], ts[1])); } }
        // A tuple literal needs no tuple.
        let n = f.t("kv");
        f.emit(format!("let {n} = {}", v.at(1)));
        let ty::Tuple(ts) = item.kind() else { return (n.clone(), n) };
        let g = |i: usize| if f.copy(ts[i]) { format!("{n}.{i}") } else { format!("move {n}.{i}") };
        (g(0), g(1))
    };
    Some(match f.k(t) {
        K::Vec | K::Slice => { let s = own_v(f, v, item); let s = held(f, s, item); format!("{out}.push({s})") }
        K::Deque => { let s = own_v(f, v, item); let s = held(f, s, item); format!("{out}.push_back({s})") }
        K::Str => if item.peel_refs().is_char() { format!("{out}.push(std.text.from_scalar({}))", v.s) } else { format!("{out}.push({})", v.s) },
        K::Map | K::BMap => { let (a, b) = kv(f); format!("{out}.insert({a}, {b})") }
        K::Set | K::BSet => { let s = own_v(f, v, item); format!("{out}.insert({s})") }
        _ => return None,
    })
}

fn empty(k: K) -> &'static str { match k { K::Str => "\"\"", K::Vec | K::Slice => "[]", K::Map => "Map.new()", K::Set => "Set.new()", K::Deque => "std.VecDeque.new()", K::BMap => "std.BTreeMap.new()", K::BSet => "std.BTreeSet.new()", _ => "" } }

fn collect<'a, 'tcx>(f: &mut Fx<'a, 'tcx>, r: E<'tcx>, t: Ty<'tcx>, item: Ty<'tcx>, e: E<'tcx>) -> V {
    let k = f.k(t);
    let ts = f.ty(t);
    if matches!(k, K::Opt | K::Res) {
        // Collecting into `Result<Vec<_>, _>` stops at the first failure.
        let ty::Adt(_, a) = t.kind() else { return f.todo("collect", e) };
        let ct = a.types().nth(0).unwrap();
        let ty::Adt(_, ia) = item.kind() else { return f.todo("collect", e) };
        let it = ia.types().nth(0).unwrap();
        let e0 = empty(f.k(ct));
        if e0.is_empty() || multi(f, r) { return f.todo("fallible collect", e); }
        let cs = f.ty(ct);
        return f.nested(|f| {
            let (o, bad) = (f.t("out"), f.t("bad"));
            let es = if k == K::Opt { "bool".to_string() } else { format!("Option<{}>", f.ty(a.types().nth(1).unwrap())) };
            f.emit(format!("let {o}: {cs} = {e0}\nlet {bad}: {es} = {}", if k == K::Opt { "false" } else { ".None" }));
            each(f, r, false, &mut |f, v| {
                let x = f.t("x");
                let b = f.body(|f| { let s = add(f, &o, ct, it, &V::place(x.clone())).unwrap_or_default(); f.emit(s); });
                let v = if v.place { format!("move {}", v.s) } else { v.at(1) };
                f.emit(if k == K::Opt { format!("match {v} {{\n.Some({x}) => {{\n{b}\n}}\n.None => {{\n{bad} = true\nbreak\n}}\n}}") } else { format!("match {v} {{\n.Ok({x}) => {{\n{b}\n}}\n.Err(e) => {{\n{bad} = .Some(e)\nbreak\n}}\n}}") });
            });
            V::bin(if k == K::Opt { format!("if {bad} {{ .None }} else {{ .Some(move {o}) }}") } else { format!("match move {bad} {{\n.Some(e) => .Err(e)\n.None => .Ok(move {o})\n}}") }, 0)
        });
    }
    let e0 = empty(k);
    if e0.is_empty() { return f.todo(format!("collect into {}", f.k_name(t)), e); }
    f.nested(|f| {
        let o = f.t("out");
        f.emit(format!("let {o}: {ts} = {e0}"));
        each(f, r, false, &mut |f, v| { if let Some(s) = add(f, &o, t, item, &v) { f.emit(s); } });
        V::atom(o)
    })
}

/// `out.extend(iter)`
pub fn extend<'a, 'tcx>(f: &mut Fx<'a, 'tcx>, out: &str, t: Ty<'tcx>, a: E<'tcx>, e: E<'tcx>) -> V {
    let at = f.ety(a);
    let item = f.cx.iter_item(at.peel_refs()).or_else(|| match f.k(at) {
        K::Vec | K::Slice | K::Array | K::Set | K::BSet | K::Opt | K::Deque | K::Range => { let et = elem(f, at); Some(if at.is_ref() { Ty::new_imm_ref(f.cx.tcx, f.cx.tcx.lifetimes.re_erased, et) } else { et }) }
        K::Map | K::BMap => { let ty::Adt(_, a) = at.peel_refs().kind() else { return None }; Some(Ty::new_tup(f.cx.tcx, &[a.types().nth(0).unwrap(), a.types().nth(1).unwrap()])) }
        _ => None,
    });
    let Some(item) = item else { return f.todo(format!("extend from {}", f.k_name(at)), e) };
    let item = f.cx.norm(item, f.env);
    let owned_item = if matches!(f.k(t), K::Vec | K::Deque | K::Set) && item.is_ref() && f.copy(item.peel_refs()) { item.peel_refs() } else { item };
    each_into(f, a, &mut |f, v| { if let Some(s) = add(f, out, t, owned_item, &v) { f.emit(s); } });
    V::atom("()")
}
