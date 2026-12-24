//! Places behind `&mut T` results: Blood has no mutable references as values, so a lookup becomes
//! an index test plus the element's own place.
use crate::fx::{Fx, E, V};
use crate::pat::{stable, strip, Slot, Test};
use crate::types::K;
use rustc_hir as hir;
use rustc_hir::ExprKind;
use rustc_middle::ty;

fn method<'tcx>(f: &Fx<'_, 'tcx>, e: E<'tcx>) -> Option<(String, E<'tcx>, &'tcx [hir::Expr<'tcx>])> {
    if let ExprKind::MethodCall(_, r, args, _) = e.kind { let d = f.tr.type_dependent_def_id(e.hir_id)?; return Some((f.cx.short(d), r, args)); }
    None
}

pub fn opt_mut<'tcx>(f: &Fx<'_, 'tcx>, e: E<'tcx>) -> bool {
    let t = f.ety(e);
    matches!(t.kind(), ty::Adt(_, a) if f.cx.kind(t) == K::Opt && a.types().nth(0).unwrap().ref_mutability().is_some_and(|m| m.is_mut()))
}

/// The cell behind `cell.try_borrow()`, `cell.try_borrow_mut()` or either with `.ok()`.
fn tried<'tcx>(f: &Fx<'_, 'tcx>, e: E<'tcx>) -> Option<E<'tcx>> {
    let (n, r, _) = method(f, Fx::unblock(e))?;
    match n.as_str() { "RefCell::try_borrow" | "RefCell::try_borrow_mut" => Some(r), "Result::ok" => { let r = Fx::unblock(r); if method(f, r)?.0.starts_with("RefCell::try_borrow") { tried(f, r) } else { None } } _ => None }
}

pub fn is_tried<'tcx>(f: &Fx<'_, 'tcx>, e: E<'tcx>) -> bool { tried(f, e).is_some() }

/// Whether `slot` can handle `e`; emits nothing.
pub fn slot_probe<'tcx>(f: &Fx<'_, 'tcx>, e: E<'tcx>) -> bool {
    let e = Fx::unblock(e);
    if tried(f, e).is_some() { return true; }
    if !opt_mut(f, e) { return false; }
    if f.cx.ours_call(f.tr, e) { return true; }
    if method(f, e).is_some_and(|m| m.0.ends_with("::downcast_mut")) { return true; }
    let Some((n, r, _)) = method(f, e) else { return false };
    let k = f.k(f.ety(r));
    match n.as_str() {
        "slice::get_mut" | "VecDeque::get_mut" | "HashMap::get_mut" | "IndexMap::get_mut" | "BTreeMap::get_mut" | "slice::last_mut" | "slice::first_mut" => true,
        "Iterator::find" => method(f, r).is_some_and(|m| m.0 == "slice::iter_mut"),
        "Option::as_deref_mut" | "Option::as_mut" => false,
        _ => { let _ = k; false }
    }
}

pub fn slot<'tcx>(f: &mut Fx<'_, 'tcx>, e: E<'tcx>) -> Option<Slot> {
    let e = Fx::unblock(e);
    if !slot_probe(f, e) { return None; }
    if let Some(r) = tried(f, e) {
        // The cell is an arena slot, which is empty while someone has it checked out.
        let x = strip(f, r);
        let v = f.ex(x, false);
        let t = f.aty(x).peel_refs();
        if f.k(t) != K::Rc {
            if let Some((a, h)) = v.s.strip_prefix("cx.").filter(|s| s.starts_with("rc_") && s.ends_with(')')).and_then(|s| s.split_once(".at(")) { let (a, h) = (format!("cx.{a}"), &h[..h.len() - 1]); return Some(Slot { test: Test::Bool(format!("{a}.is_free({h})")), pre: vec![], place: v.s.clone(), seq: 0 }); }
            return Some(Slot { test: Test::Bool("true".into()), pre: vec![], place: v.s, seq: 0 });
        }
        let a = f.cx.arena(t, f.env);
        let v = if v.place { stable(f, v).s } else { let n = f.t("h"); f.emit(format!("let {n} = {}", v.at(1))); n };
        return Some(Slot { test: Test::Bool(format!("cx.{a}.is_free({v})")), pre: vec![], place: format!("cx.{a}.at({v})"), seq: 0 });
    }
    if f.cx.ours_call(f.tr, e) || method(f, e).is_some_and(|m| m.0.ends_with("::downcast_mut")) {
        let v = f.ex(e, false);
        if v.seq == 9 { return Some(Slot { test: Test::Bool(format!("{}.len() > 0", v.s)), pre: vec![], place: format!("{}[0]", v.s), seq: 1 }); }
        let s = f.t("slot");
        return Some(Slot { test: Test::Some(v.at(5), s.clone()), pre: vec![], place: format!("{s}[0]"), seq: 3 });
    }
    let (n, r, args) = method(f, e)?;
    let seq = elem_seq(f, r);
    let v = if n == "Iterator::find" { String::new() } else { base(f, r) };
    Some(match n.as_str() {
        "slice::get_mut" | "VecDeque::get_mut" => {
            if n == "slice::get_mut" {
                if let Some((lo, hi)) = f.range(&args[0]) {
                    let lo_s = if lo.is_empty() { "0".into() } else { lo };
                    let hi_s = if hi.is_empty() { format!("{v}.len()") } else { hi };
                    let cond = if lo_s == "0" {
                        format!("{hi_s} <= {v}.len()")
                    } else if hi_s == format!("{v}.len()") {
                        format!("{lo_s} <= {v}.len()")
                    } else {
                        format!("{lo_s} <= {hi_s} && {hi_s} <= {v}.len()")
                    };
                    return Some(Slot { test: Test::Bool(cond), pre: vec![], place: format!("{v}[{lo_s}..{hi_s}]"), seq: 2 });
                }
            }
            let i = f.op(&args[0], true);
            let n = f.t("at");
            Slot { test: Test::Some(format!("rs.index({}, {v}.len())", i.s), n.clone()), pre: vec![], place: format!("{v}[{n}]"), seq }
        }
        "slice::last_mut" => Slot { test: Test::Bool(format!("{v}.len() > 0")), pre: vec![], place: format!("{v}[{v}.len() - 1]"), seq },
        "slice::first_mut" => Slot { test: Test::Bool(format!("{v}.len() > 0")), pre: vec![], place: format!("{v}[0]"), seq },
        "HashMap::get_mut" | "IndexMap::get_mut" => {
            let k = crate::call::arg_ref(f, &args[0]);
            let (n, s) = (f.t("at"), f.t("vals"));
            Slot { test: Test::Some(format!("{v}.index_of_opt({k})"), n.clone()), pre: vec![format!("let {s} = {v}.values_view_mut()")], place: format!("{s}[{n}]"), seq: 2 }
        }
        "BTreeMap::get_mut" => {
            let k_arg = crate::pat::strip(f, &args[0]);
            let kt = f.ety(k_arg).peel_refs();
            let k = crate::call::arg_ref(f, &args[0]);
            let kn = f.t("key");
            let lv = f.t("bval");
            let k_owned = if f.copy(kt) { k } else { format!("{k}.clone()") };
            let k_put = if f.copy(kt) { kn.clone() } else { format!("move {kn}") };
            f.emit(format!("let {kn} = {k_owned}"));
            f.emit(format!("let {lv} = rs.opt_vec({v}.remove({kn}))"));
            f.opened(lv.clone(), format!("if {lv}.len() > 0 {{\n{v}.insert({k_put}, rs.pop(mut {lv}))\n}}"));
            Slot { test: Test::Bool(format!("{lv}.len() > 0")), pre: vec![], place: format!("{lv}[0]"), seq: 1 }
        }
        "Iterator::find" => {
            let v = base(f, method(f, r)?.1);
            let i = f.t("i");
            let hit = f.t("hit");
            let ExprKind::Closure(c) = Fx::unblock(&args[0]).kind else { return None };
            let mut b = f.body(|f| { let v = crate::call::apply(f, c, vec![V::place(format!("{v}[{i}]"))]); f.emit(format!("if {} {{\n{hit} = .Some({i})\nbreak\n}}", v.at(1))); });
            b = format!("{{\nlet {hit}: Option<u64> = .None\nfor {i} in 0..{v}.len() {{\n{b}\n}}\n{hit}\n}}");
            let n = f.t("at");
            Slot { test: Test::Some(format!("({b})"), n.clone()), pre: vec![], place: format!("{v}[{n}]"), seq }
        }
        _ => return None,
    })
}

/// `opt.as_mut()` or `opt.as_deref_mut()` where the payload is wanted at once: the payload leaves the option
/// and returns to it when the loan ends.
pub fn lent_payload<'tcx>(f: &mut Fx<'_, 'tcx>, e: E<'tcx>) -> Option<Slot> {
    let (n, r, _) = method(f, Fx::unblock(e))?;
    if n != "Option::as_mut" && n != "Option::as_deref_mut" { return None; }
    let t = f.ety(strip(f, r)).peel_refs();
    let (ty::Adt(_, a), true) = (t.kind(), f.k(t) == K::Opt) else { return None };
    let u = a.types().next()?;
    if u.is_ref() || slot_probe(f, r) { return None; }
    let ts = f.ty(u);
    let deref = n == "Option::as_deref_mut";
    let boxed = f.k(u) == K::Box && ts.starts_with("Vec<");
    if deref && !boxed && f.k(u) != K::Str && f.k(u) != K::Vec { return None; }
    let p = base(f, r);
    let l = f.t("lent");
    f.emit(format!("let {l}: Vec<{ts}> = rs.opt_vec(std.mem.replace(mut {p}, .None))"));
    f.opened(l.clone(), format!("if {l}.len() > 0 {{\n{p} = .Some(rs.pop(mut {l}))\n}}"));
    Some(Slot { test: Test::Bool(format!("{l}.len() > 0")), pre: vec![], place: if deref && boxed { format!("{l}[0][0]") } else { format!("{l}[0]") }, seq: 1 })
}

/// The receiver as a place that can be named again.
pub fn base<'tcx>(f: &mut Fx<'_, 'tcx>, r: E<'tcx>) -> String {
    let r = strip(f, r);
    if let Some(p) = place_mut(f, r) { return p; }
    let v = f.ex(r, false);
    if v.place { let v = stable(f, v); return crate::facts::writable(&v.s); }
    let n = f.t("s");
    f.emit(format!("let {n} = {}", v.at(1)));
    if !matches!(f.ety(r).peel_refs().kind(), ty::Slice(_)) && f.ety(r).ref_mutability().is_some_and(|m| m.is_mut()) { return format!("{n}[0]"); }
    n
}

/// How an element of `r` is reached: 1 through a `Vec`, 2 through a slice or array.
pub fn elem_seq<'tcx>(f: &Fx<'_, 'tcx>, r: E<'tcx>) -> u8 {
    let mut r = strip(f, r);
    if let Some(("slice::iter_mut", x)) = method(f, r).as_ref().map(|m| (m.0.as_str(), m.1)) { r = strip(f, x); }
    match f.k(f.ety(r)) { K::Vec if f.ty(f.ety(r).peel_refs()).starts_with("Vec<") => 1, K::Slice | K::Array => 2, _ => 0 }
}

/// `e: &mut T` from a lookup, as a place. Emits what it needs first.
pub fn place_mut<'tcx>(f: &mut Fx<'_, 'tcx>, e: E<'tcx>) -> Option<String> { place_v(f, e).map(|v| v.s) }

pub fn place_v<'tcx>(f: &mut Fx<'_, 'tcx>, e: E<'tcx>) -> Option<V> {
    let e = strip(f, e);
    let (n, r, args) = method(f, e)?;
    match n.as_str() {
        "Option::unwrap" | "Option::expect" if slot_probe(f, r) => {
            let sl = slot(f, r)?;
            if let Test::Some(x, i) = sl.test { f.emit(format!("let {i} = rs.some({x})")); }
            f.lines.extend(sl.pre);
            Some(V { seq: sl.seq, ..V::place(sl.place) })
        }
        "Option::unwrap" | "Option::expect" => {
            let sl = lent_payload(f, r)?;
            if let Test::Bool(b) = &sl.test { f.emit(format!("if !({b}) {{\nrt.panic<()>(\"unwrap on None\")\n}}")); }
            Some(V { seq: sl.seq, ..V::place(sl.place) })
        }
        "Entry::or_insert" | "Entry::or_insert_with" | "Entry::or_default" => {
            let (m, mr, margs) = method(f, r)?;
            let mk = f.k(f.aty(mr));
            if !m.ends_with("::entry") || !matches!(mk, K::Map | K::BMap) { return None; }
            let v = base(f, mr);
            let k = f.stored(&margs[0], true);
            if mk == K::BMap {
                let kt = f.ety(&margs[0]).peel_refs();
                let vt = f.ety(e).peel_refs();
                let kn = f.t("key");
                let lv = f.t("bval");
                let vts = f.ty(vt);
                f.emit(format!("let {kn} = {k}"));
                let fallback = match (n.as_str(), args) {
                    ("Entry::or_insert", [d]) => f.nested(|f| V::bin(f.val(d, true), 1)).s,
                    ("Entry::or_default", _) => crate::stdmap::default_of(f, vt),
                    (_, [d]) => f.nested(|f| crate::call::call_fn(f, d, vec![])).s,
                    _ => return None,
                };
                let old_mv = if f.copy(vt) { "old" } else { "move old" };
                let k_put = if f.copy(kt) { kn.clone() } else { format!("move {kn}") };
                f.emit(format!("let {lv}: Vec<{vts}> = [match {v}.remove({kn}) {{\n.Some(old) => {old_mv}\n.None => {fallback}\n}}]"));
                f.opened(lv.clone(), format!("{v}.insert({k_put}, rs.back(move {lv}))"));
                return Some(V { seq: 1, ..V::place(format!("{lv}[0]")) });
            }
            let (at, s) = (f.t("at"), f.t("vals"));
            match (n.as_str(), args) {
                ("Entry::or_insert", [d]) => { let d = f.nested(|f| V::bin(f.val(d, true), 1)); f.emit(format!("let {at} = {v}.ensure({k}, {})", d.s)); }
                ("Entry::or_default", _) => f.emit(format!("let {at} = {v}.ensure_default({k})")),
                (_, [d]) => {
                    let kn = f.t("key");
                    f.emit(format!("let {kn} = {k}"));
                    let mk = f.nested(|f| crate::call::call_fn(f, d, vec![])).s;
                    f.emit(format!("if !{v}.contains({kn}) {{\nlet fresh = {mk}\n{v}.insert({kn}.clone(), move fresh)\n}}\nlet {at} = rs.some({v}.index_of_opt({kn}))"));
                }
                _ => return None,
            }
            f.emit(format!("let {s} = {v}.values_view_mut()"));
            Some(V { seq: 2, ..V::place(format!("{s}[{at}]")) })
        }
        _ => None,
    }
}
