//! Calls: our functions, inlined closures and argument passing.
use crate::cx::{kw, Cx, Lifted};
use rustc_hir::HirId;
use crate::fx::{Fx, E, V};
use crate::types::K;
use rustc_hir as hir;
use rustc_hir::def::{CtorOf, DefKind, Res};
use rustc_hir::ExprKind;
use rustc_middle::ty::{self, Ty, TypeVisitableExt, TypeckResults};
use rustc_span::def_id::DefId;

impl<'tcx> Cx<'tcx> {
    pub fn callee(&self, tr: &TypeckResults<'tcx>, e: E<'tcx>) -> Option<DefId> {
        match e.kind {
            ExprKind::MethodCall(..) => tr.type_dependent_def_id(e.hir_id),
            ExprKind::Call(f, _) => match f.kind { ExprKind::Path(ref q) => match tr.qpath_res(q, f.hir_id) { Res::Def(DefKind::Fn | DefKind::AssocFn, d) => Some(d), _ => None }, _ => None },
            _ => None,
        }
    }
    pub fn ours_call(&self, tr: &TypeckResults<'tcx>, e: E<'tcx>) -> bool { self.callee(tr, e).is_some_and(|d| self.ours(d)) }
}

/// The text of a call to one of our functions that `fails`, without `try` or `?`.
pub const DONE: char = '\u{1}';

pub fn fails_call<'tcx>(f: &mut Fx<'_, 'tcx>, e: E<'tcx>) -> Option<String> {
    let e = Fx::unblock(e);
    let d = f.cx.callee(f.tr, e)?;
    if !f.cx.ours(d) { return None; }
    let out = f.cx.fn_out(d);
    f.cx.fails_of(out)?;
    let ty::Adt(_, a) = f.ety(e).kind() else { return None };
    let ty::Adt(_, b) = f.cx.norm(f.ret_ty, f.env).kind() else { return Some(ours(f, e, d)) };
    // The caller decides about error types; it asks only when they agree.
    if matches!(f.ret, crate::fx::Ret::Fails(_)) && a.types().nth(1).unwrap() != b.types().nth(1).unwrap() { return None; }
    Some(ours(f, e, d))
}

pub fn ours<'tcx>(f: &mut Fx<'_, 'tcx>, e: E<'tcx>, d: DefId) -> String {
    let tcx = f.cx.tcx;
    let (args, method): (Vec<E<'tcx>>, bool) = match e.kind {
        ExprKind::MethodCall(_, r, a, _) => (std::iter::once(r).chain(a.iter()).collect(), true),
        ExprKind::Call(_, a) => (a.iter().collect(), false),
        _ => unreachable!(),
    };
    let nid = if let ExprKind::Call(c, _) = e.kind { c.hir_id } else { e.hir_id };
    let nargs = f.inst_args(f.tr.node_args(nid));
    if !nargs.has_param() && !nargs.has_escaping_bound_vars() && !nargs.has_non_region_infer() && f.half.is_none() {
        let mono_target = if let Some(tr) = tcx.trait_of_assoc(d) {
            if f.cx.trait_needs_mono(tr) {
                ty::Instance::try_resolve(tcx, ty::TypingEnv::fully_monomorphized(), d, nargs)
                    .ok().flatten()
                    .and_then(|inst| f.cx.request_mono(inst.def_id(), inst.args).map(|m| (inst.def_id(), inst.args, m)))
            } else { None }
        } else if f.cx.needs_mono(d) {
            f.cx.request_mono(d, nargs).map(|m| (d, nargs, m))
        } else { None };
        if let Some((target_d, target_args, mname)) = mono_target {
            let over = f.recv_over.take();
            let inst_sig = ty::EarlyBinder::bind(tcx, f.cx.sig(target_d)).instantiate(tcx, target_args).skip_norm_wip();
            let inputs = inst_sig.inputs();
            let mut out = vec![];
            for (i, a) in args.iter().enumerate() {
                if i == 0 && method {
                    if let Some(p) = &over { out.push(p.clone()); continue; }
                }
                let want = inputs.get(i).copied().map(|t| f.cx.norm(t, ty::TypingEnv::fully_monomorphized()));
                out.push(arg_in(f, a, want, None));
            }
            if f.cx.needs_cx.borrow().contains(&target_d) {
                let at = tcx.opt_associated_item(target_d).is_some_and(|a| a.is_method()) as usize;
                out.insert(at.min(out.len()), "mut cx".into());
            }
            let mk = crate::templ::mark(f, target_d, target_args, &args, "", Some(&mname));
            return format!("{mname}{mk}({})", out.join(", "));
        }
    }
    let over = f.recv_over.take();
    let sig = f.cx.sig(d);
    let inputs = sig.inputs();
    let is_trait = tcx.trait_of_assoc(d).is_some() || tcx.trait_impl_of_assoc(d).is_some();
    let mut out = vec![];
    let half = f.half.take();
    let kept = f.cx.kept(d);
    let over = half.as_ref().and_then(|h| h.2.clone()).or(over);
    if let Some(h) = &half { out = h.1.clone(); if !method { if let Some(r) = &h.2 { out.insert(0, if inputs[0].ref_mutability().is_some_and(|m| m.is_mut()) { format!("mut {r}") } else { r.clone() }); } } }
    for (i, a) in args.iter().enumerate() {
        if method && i == 0 || half.is_some() { continue; }
        if kept.get(i) == Some(&true) { let s = f.val(a, false); out.push(format!("mut {s}")); continue; }
        if let Some(s) = into_dyn(f, a, d, i, inputs[i]) { out.push(s); continue; }
        out.push(arg_in(f, a, inputs.get(i).copied(), Some(d)));
    }
    // The callee holds `cx`: what another argument reads out of it, or computes with it, comes first.
    if f.cx.needs_cx.borrow().contains(&d) && half.is_none() {
        for (j, s) in out.iter_mut().enumerate() {
            let t = inputs[j + method as usize];
            if s.starts_with("mut ") || s.starts_with("{ ") || !(s.contains("cx.rc_") || s.contains("mut cx") || s.starts_with("cx.")) || f.cx.callable(t).is_some() { continue; }
            let env = ty::TypingEnv::non_body_analysis(tcx, d);
            if !t.is_ref() && f.cx.ty(t, env).contains("view ") || matches!(t.kind(), ty::Ref(_, u, _) if matches!(u.kind(), ty::Slice(_) | ty::Dynamic(..))) { continue; }
            let own = t.is_ref();
            let v = s.strip_prefix("move ").unwrap_or(s).to_string();
            let n = f.t("a");
            let v = if own && !v.starts_with("rs.own(") { format!("rs.own({v})") } else { v };
            let m = if own || f.cx.is_copy(t, env) { "" } else { "move " };
            if f.no_let { *s = format!("{m}{{\nlet {n} = {v}\n{n}\n}}"); continue; }
            f.emit(format!("let {n} = {v}"));
            *s = format!("{m}{n}");
        }
    }
    let sfx = half.as_ref().map_or("", |h| h.0);
    let mk = crate::templ::mark(f, d, nargs, &args, sfx, None);
    let cx = f.cx.needs_cx.borrow().contains(&d);
    if cx { let at = if !method && tcx.opt_associated_item(d).is_some_and(|a| a.is_method()) { 1 } else { 0 }; out.insert(at, "mut cx".into()); }
    // Type arguments nothing else can fix.
    let targs = {
        let g = tcx.generics_of(d);
        let ids: Vec<Ty<'tcx>> = g.own_params.iter().filter(|p| matches!(p.kind, ty::GenericParamDefKind::Type { .. })).map(|p| Ty::new_param(tcx, p.index, p.name)).filter(|t| f.cx.fn_bound(*t, d).is_none() && f.cx.conv_bound(*t, d).is_none()).collect();
        let denv = ty::TypingEnv::non_body_analysis(tcx, d);
        let ib: Vec<String> = inputs.iter().map(|i| f.cx.ty(*i, denv)).collect();
        let loose = ids.iter().any(|t| {
            let pn = f.cx.ty(*t, denv);
            !inputs.iter().any(|i| i.walk().any(|x| x.as_type() == Some(*t)))
                || !ib.iter().any(|s| s.split(|c: char| !c.is_alphanumeric() && c != '_').any(|w| w == pn))
        });
        let nid = if let ExprKind::Call(c, _) = e.kind { c.hir_id } else { e.hir_id };
        if loose && g.parent.is_none_or(|p| tcx.generics_of(p).own_params.iter().all(|p| matches!(p.kind, ty::GenericParamDefKind::Lifetime))) {
            let na = f.tr.node_args(nid);
            format!("<{}>", ids.iter().map(|t| { let ty::Param(p) = t.kind() else { unreachable!() }; na.get(p.index as usize).and_then(|a| a.as_type()).map(|t| f.cx.strip_view(f.ty(t))).unwrap_or("_".into()) }).collect::<Vec<_>>().join(", "))
        } else { String::new() }
    };
    if method {
        let r = args[0];
        let recv = match over { Some(p) => p, None => recv_text(f, r, inputs[0]) };
        // A shared value cannot be written while the callee holds `cx`: check it out.
        if cx && recv.starts_with("cx.rc_") && f.cx.by_handle(d) {
            if let Some((_, h)) = crate::facts::handle_of(&crate::facts::writable(&recv)) {
                out.insert(0, h);
                let mk = if mk.is_empty() { mk } else { crate::templ::mark(f, d, nargs, &args, "_h", None) };
                return format!("{}_h{mk}{targs}({})", f.cx.qual(d), out.join(", "));
            }
        }
        // A trait object leaves its slot for the call, like `&mut self`.
        let dynamic = matches!(f.aty(r).peel_refs().kind(), ty::Dynamic(..)) && recv.starts_with("cx.rc_");
        let recv = if dynamic && cx { crate::facts::writable(&recv) } else { recv };
        let out_of = if cx && dynamic { crate::facts::handle_of(&recv) } else if cx && inputs[0].ref_mutability().is_some_and(|m| m.is_mut()) { crate::facts::handle_of(&recv) } else { None };
        // The same for a static: its field steps out of `cx`.
        let global = if cx && out_of.is_none() && recv.starts_with("cx.") && !recv.starts_with("cx.rc_") { Some(match recv.strip_suffix("[0]") { Some(b) => (b.to_string(), "own_t[0]"), None => (recv.clone(), "own_t") }) } else { None };
        let recv = if let Some(g) = &global { g.1.to_string() } else if out_of.is_some() { "own_t[0]".to_string() } else { recv };
        let mut n = f.cx.name(d).1.rsplit('.').next().unwrap().to_string();
        if tcx.trait_of_assoc(d).is_some() && f.cx.ours(d) && crate::items::poly(f.cx, d) && (!matches!(f.aty(r).peel_refs().kind(), ty::Dynamic(..)) || f.cx.io_trait(tcx.trait_of_assoc(d).unwrap())) {
            n = crate::cx::cap_ident(&format!("{n}{}", f.cx.poly_suffix(d)));
        }
        let n = n + sfx + &mk;
        if tcx.trait_of_assoc(d).is_none() && !matches!(f.aty(r).peel_refs().kind(), ty::Adt(a, _) if f.cx.ours(a.did())) && !is_trait {
            out.insert(0, recv);
            return format!("{}{sfx}{mk}{targs}({})", f.cx.qual(d), out.join(", "));
        }
        let s = format!("{recv}.{n}{targs}({})", out.join(", "));
        if let Some((g, _)) = global {
            if f.cx.fails_of(sig.output()).is_some() { return f.todo("failing call on a static that steps out", e).s; }
            let unit = f.cx.norm(sig.output(), f.env).is_unit() || f.cx.fact(d) == crate::facts::Fact::Me;
            return format!("{{\nlet own_t = std.mem.take(mut {g})\n{}{s}\n{g} = move own_t{}\n}}", if unit { "" } else { "let res_t = " }, if unit { "" } else { "\nres_t" });
        }
        let Some((a, h)) = out_of else { return s };
        if f.cx.fails_of(sig.output()).is_some() {
            if !sfx.is_empty() { return f.todo("failing call on a checked-out value", e).s; }
            // The value goes back before the error leaves. DONE marks a finished `Result`.
            let (hn, own, res) = (f.t("h"), f.t("own"), f.t("res"));
            let ts = { let t = f.ety(e); f.ty(t) };
            let s = s.replacen("own_t[0]", &format!("{own}[0]"), 1);
            f.emit(format!("let {hn} = {h}\nlet {own} = {a}.take({hn})\nlet {res}: {ts} = (try {s})\n{a}.put({hn}, move {own})"));
            return format!("{DONE}{res}");
        }
        let unit = f.cx.norm(sig.output(), f.env).is_unit() || f.cx.fact(d) == crate::facts::Fact::Me;
        return format!("{{\nlet h_t = {h}\nlet own_t = {a}.take(h_t)\n{}{s}\n{a}.put(h_t, move own_t){}\n}}", if unit { "" } else { "let res_t = " }, if unit { "" } else { "\nres_t" });
    }
    // `T::name()` through a trait names the implementing type (or `Trait.name<T>(...)` for primitives/params).
    let name = if let (Some(_), ExprKind::Call(c, _)) = (tcx.trait_of_assoc(d), e.kind) {
        let st = f.tr.node_args(c.hir_id).types().next();
        match st {
            Some(t) => {
                let t = f.cx.norm(f.inst_ty(t), f.env);
                if t.has_self() {
                    format!("Self.{}", f.cx.name(d).1.rsplit('.').next().unwrap())
                } else if matches!(t.kind(), ty::Adt(a, _) if f.cx.ours(a.did())) {
                    format!("{}.{}", f.ty(t), f.cx.name(d).1.rsplit('.').next().unwrap())
                } else if tcx.associated_item(d).is_method() && !out.is_empty() && !matches!(t.kind(), ty::Param(_)) {
                    let recv = out.remove(0);
                    let recv_s = recv.strip_prefix("mut ").or_else(|| recv.strip_prefix("move ")).unwrap_or(&recv);
                    let m = f.cx.name(d).1.rsplit('.').next().unwrap().to_string();
                    return format!("{recv_s}.{m}{sfx}{targs}({})", out.join(", "));
                } else {
                    let s = f.ty(t);
                    return format!("{}{sfx}<{s}>({})", f.cx.qual(d), out.join(", "));
                }
            }
            None => f.cx.qual(d),
        }
    } else { f.cx.qual(d) };
    // Inside `T.name` the bare `name` would mean itself.
    let name = format!("{name}{sfx}{mk}");
    let name = if !name.contains('.') && f.cx.cur_fn.borrow().ends_with(&format!(".{name}")) { let (ns, n) = f.cx.name(d); format!("{ns}.{n}{sfx}{mk}") } else { name };
    // A static handed to a callee that holds `cx` steps out of it first.
    if cx && out.len() > 1 && !inputs.is_empty() && inputs[0].is_ref() {
        let (at, own) = if out[0] == "mut cx" { (1, "own_t") } else { (0, "own_t") };
        let a = out[at].clone();
        let (pre, place) = match a.strip_prefix("{\n").and_then(|x| x.strip_suffix("\n}")) { Some(b) => match b.rsplit_once('\n') { Some((p, l)) => (format!("{p}\n"), l.to_string()), None => (String::new(), b.to_string()) }, None => (String::new(), a) };
        let (m, place) = match place.strip_prefix("mut ") { Some(p) => ("mut ", p.to_string()), None => ("", place) };
        let place = place.trim().to_string();
        if place.starts_with("cx.") && !place.starts_with("cx.rc_") && place.chars().all(|c| c.is_alphanumeric() || "_.[]".contains(c)) && f.cx.fails_of(sig.output()).is_none() {
            let (g, x) = match place.strip_suffix("[0]") { Some(b) => (b.to_string(), format!("{m}{own}[0]")), None => (place.clone(), format!("{m}{own}")) };
            out[at] = x;
            let unit = f.cx.norm(sig.output(), f.env).is_unit() || f.cx.fact(d) == crate::facts::Fact::Me;
            return format!("{{\n{pre}let own_t = std.mem.take(mut {g})\n{}{name}{targs}({})\n{g} = move own_t{}\n}}", if unit { "" } else { "let res_t = " }, out.join(", "), if unit { "" } else { "\nres_t" });
        }
    }
    format!("{name}{targs}({})", out.join(", "))
}

/// A value handed to a parameter that keeps its `&dyn Trait`: it goes in as the trait's enum.
fn into_dyn<'tcx>(f: &mut Fx<'_, 'tcx>, a: E<'tcx>, d: DefId, i: usize, want: Ty<'tcx>) -> Option<String> {
    let ty::Ref(_, u, m) = want.kind() else { return None };
    let tr = f.cx.dyn_trait(u)?;
    if !f.cx.keeps_dyn(d, i) || !f.cx.generics(tr).is_empty() { return None; }
    let x = crate::pat::strip(f, a);
    let t = f.ety(x).peel_refs();
    if matches!(t.kind(), ty::Dynamic(..)) || matches!(t.kind(), ty::Adt(_, b) if b.types().next().is_some_and(|t| matches!(t.kind(), ty::Dynamic(..)))) { return None; }
    if m.is_mut() { let s = f.mut_val(a, u, true); return Some(match s.strip_suffix(".slice_mut(0, 1)") { Some(l) => format!("mut {l}[0]"), None => format!("mut {s}") }); }
    let v = f.ex(x, true);
    let (n, dt) = (f.t("dyn"), f.ty(u));
    let vn = f.cx.dyn_variant(t, f.env);
    f.emit(format!("let {n}: {dt} = {dt}.{vn}([{}])", own(&v)));
    Some(n)
}

trait HasSelf { fn has_self(&self) -> bool; }
impl HasSelf for Ty<'_> { fn has_self(&self) -> bool { matches!(self.kind(), ty::Param(p) if p.name.as_str() == "Self") } }

/// Receiver text for a dot call; `mut` is implied there.
pub fn recv_text<'tcx>(f: &mut Fx<'_, 'tcx>, r: E<'tcx>, want: Ty<'tcx>) -> String {
    let m = want.ref_mutability().is_some_and(|m| m.is_mut());
    if m {
        if let Some(p) = crate::slot::place_mut(f, r) { return p; }
        let x = crate::pat::strip(f, r);
        let v = f.ex(x, false);
        if v.place { return crate::facts::writable(&v.post()); }
        if f.ety(x).ref_mutability().is_some_and(|m| m.is_mut()) {
            let n = f.t("s");
            f.emit(format!("let {n} = {}", v.at(1)));
            return if matches!(f.ety(x).peel_refs().kind(), ty::Slice(_)) { n } else { format!("{n}[0]") };
        }
        let n = f.t("tmp");
        f.emit(format!("let {n} = {}", v.at(1)));
        return n;
    }
    let x = crate::pat::strip(f, r);
    let v = f.ex(x, false);
    // `Copy` in Rust but holding text here: the callee takes its own.
    if v.place && !want.is_ref() && f.cx.rust_copy(want, f.env) && !f.copy(want) && matches!(want.kind(), ty::Adt(..)) { return own(&v); }
    v.post()
}

/// `arg` as one expression: helper statements stay inside it unless it must name a place.
pub fn arg_in<'tcx>(f: &mut Fx<'_, 'tcx>, a: E<'tcx>, want: Option<Ty<'tcx>>, owner: Option<DefId>) -> String {
    let saved = std::mem::take(&mut f.lines);
    let loans = f.opens.len();
    let s = arg(f, a, want, owner);
    let ls = std::mem::replace(&mut f.lines, saved);
    if ls.is_empty() { return s; }
    if s.starts_with("mut ") || f.opens.len() > loans { f.lines.extend(ls); return s; }
    format!("{{\n{}\n{s}\n}}", ls.join("\n"))
}

/// An argument for a parameter declared as `want` in the callee's own signature.
pub fn arg<'tcx>(f: &mut Fx<'_, 'tcx>, a: E<'tcx>, want: Option<Ty<'tcx>>, owner: Option<DefId>) -> String {
    let a = Fx::unblock(a);
    let Some(want) = want else { return f.val(a, false) };
    // A std container keeps its own copy of borrowed text and `&'static Adt` elements.
    if owner.is_none() && matches!(want.kind(), ty::Param(_)) {
        let at = f.aty(a);
        if f.cx.kind(at.peel_refs()) == K::Str { return f.stored(a, false); }
        if let ty::Ref(r, u, m) = at.kind() { if r.is_static() && !m.is_mut() && matches!(u.kind(), ty::Adt(..)) && !f.copy(u) { return f.stored(a, false); } }
    }
    let generic = matches!(want.peel_refs().kind(), ty::Param(_));
    // A stored function: the value of its enum; where a closure is wanted, a closure that calls it.
    if let Some(u) = f.cx.callable(want) { if !want.is_ref() { if f.cx.stored_fn(u, f.env).is_some() { let x = match a.kind { ExprKind::Call(_, [x]) if f.cx.kind(want) == K::Box => x, _ => a }; if let Some(v) = f.fn_value(x, u) { return v.at(1); } return f.val(a, true); } } }
    if let ExprKind::Closure(c) = crate::pat::strip(f, a).kind { return closure_lit(f, c); }
    // A closure parameter goes on as it is; Blood has no `mut` for one.
    if want.is_ref() { let x = crate::pat::strip(f, a); if matches!(x.kind, ExprKind::Path(_)) && !matches!(f.ety(x).peel_refs().kind(), ty::FnPtr(..)) && f.cx.fn_bound(f.ety(x).peel_refs(), f.owner).is_some() { return f.ex(x, false).s; } }
    if let ExprKind::Path(hir::QPath::Resolved(_, p)) = crate::pat::strip(f, a).kind {
        if let Res::Local(id) = p.res { if let Some(c) = f.closures.get(&id).copied() { return closure_lit(f, c); } }
    }
    if f.cx.fn_like_pub(want.peel_refs(), owner) {
        let x = crate::pat::strip(f, a);
        let u = f.cx.callable(f.ety(x)).or_else(|| matches!(f.ety(x).peel_refs().kind(), ty::Dynamic(..)).then(|| f.ety(x).peel_refs()));
        if let Some((_, s)) = u.and_then(|u| f.cx.stored_fn(u, f.env)) {
            let v = f.ex(x, false);
            if v.s.contains(['.', '[']) || !matches!(f.ety(x).peel_refs().kind(), ty::Dynamic(..)) {
                let g = f.t("g");
                f.emit(format!("let {g} = {}", own(&v)));
                let ps = split_args(s.strip_prefix("fn(").and_then(|s| s.split_once(") -> ")).unwrap().0);
                let m = |p: &String| if p.starts_with("mut ") { "mut " } else if p.starts_with("move ") { "move " } else { "" };
                let names: Vec<String> = (0..ps.len()).map(|i| format!("{g}_{i}")).collect();
                let l: Vec<String> = ps.iter().zip(&names).map(|(p, n)| format!("{}{n}", if m(p) == "mut " { "mut " } else { "" })).collect();
                let r: String = ps.iter().zip(&names).map(|(p, n)| format!(", {}{n}", m(p))).collect();
                return format!("{{ {} => {g}.call(mut cx{r}) }}", l.join(", "));
            }
        }
    }
    match want.kind() {
        ty::Ref(_, u, m) if m.is_mut() || owner.is_none() && f.cx.has_interior_mut(u, 0) => {
            let x = crate::pat::strip(f, a);
            if let Some(p) = crate::slot::place_mut(f, x) { return format!("mut {p}"); }
            let v = f.ex(x, false);
            if v.place { return format!("mut {}", crate::facts::writable(&v.s)); }
            let n = f.t("arg");
            f.emit(format!("let {n} = {}", v.at(1)));
            if f.ety(x).ref_mutability().is_some_and(|m| m.is_mut()) && !matches!(u.kind(), ty::Slice(_)) { return format!("mut {n}[0]"); }
            format!("mut {n}")
        }
        ty::Ref(_, u, m) if !m.is_mut() && matches!(u.kind(), ty::Slice(_)) => {
            let x = crate::pat::strip(f, a);
            let v = f.ex(x, !generic);
            if v.view && f.k(f.aty(x)) == K::Vec { format!("{}.view_of()", v.post()) } else { v.s }
        }
        ty::Ref(_, u, _) => {
            let x = crate::pat::strip(f, a);
            let v = f.ex(x, !generic);
            // `&handle` where the value behind it is wanted.
            let (t, got) = (f.aty(x), f.cx.norm(f.tr.expr_ty_adjusted(a), f.env));
            if !std::ptr::eq(x, a) && f.k(t) == K::Rc && !generic && matches!(got, g if g.peel_refs() == f.inst_ty(u)) && f.k(u) != K::Rc { return f.deref(v, t, x).s; }
            v.s
        }
        _ => {
            if let Some(o) = owner {
                match f.cx.conv_bound(want, o) {
                    Some(("iter", _)) => return crate::iter::to_vec(f, a),
                    Some(("", _)) => { let x = crate::pat::strip(f, a); return f.ex(x, true).s; }
                    Some(("move", c)) => return into(f, a, c),
                    _ => {}
                }
            }
            let s = f.val(a, !generic);
            if owner.is_none() && generic && matches!(f.aty(a).kind(), ty::Param(_)) && !s.starts_with("move ") && !s.starts_with("rs.own(") && !s.contains('(') && f.cx.conv_bound(f.aty(a), f.owner).is_none() {
                if s.contains('[') || s.contains('.') {
                    return format!("rs.own({s})");
                }
                if s.chars().all(|c| c.is_alphanumeric() || c == '_') {
                    return if f.copy(f.aty(a)) { format!("{s}.clone()") } else { format!("move {s}") };
                }
            }
            s
        }
    }
}

/// `x.into()` where the target type is `to`.
pub fn into<'tcx>(f: &mut Fx<'_, 'tcx>, a: E<'tcx>, to: Ty<'tcx>) -> String {
    let from = f.aty(a);
    if f.k(from) == K::Str && f.k(to) == K::Str { return if from.is_ref() { let v = f.ex(a, true); own_str(&v) } else { f.val(a, true) }; }
    let s = f.val(a, true);
    crate::stdmap::convert(f, &s, from, to, a)
}

/// Owned text from a borrowed one; literals are already owned.
pub fn own_str(v: &V) -> String {
    if v.s.starts_with("rs.text(\"") { return own(v); }
    if v.view { return own(v); }
    if v.s.starts_with('"') && v.p == 100 { return v.s.clone(); }
    if !v.place && !v.view && v.p == 100 && v.s.starts_with("rs.own(") { return v.s.clone(); }
    own(v)
}

/// A copy of `v`. A bare name or element may be a view here, where `.clone()` would copy the borrow.
pub fn own(v: &V) -> String {
    if let Some(l) = v.s.strip_prefix("rs.text(\"").and_then(|s| s.strip_suffix("\")")) { return format!("\"{l}\""); }
    let sure = !v.view && v.s.contains('.') && v.s.chars().all(|c| c.is_alphanumeric() || c == '_' || c == '.') && !v.s.rsplit('.').next().is_some_and(|f| f.chars().all(|c| c.is_ascii_digit()));
    if sure { format!("{}.clone()", v.post()) } else { format!("rs.own({})", v.s) }
}

pub fn arg_ref<'tcx>(f: &mut Fx<'_, 'tcx>, a: E<'tcx>) -> String { let x = crate::pat::strip(f, a); f.op(x, false).s }

/// Closure conversion: a closure stored as a value becomes a variant that holds its captures, and a function.
fn lift<'tcx>(f: &mut Fx<'_, 'tcx>, c: &'tcx hir::Closure<'tcx>) -> Option<String> {
    let tcx = f.cx.tcx;
    let body = tcx.hir_body(c.body);
    let prm: Vec<_> = body.params.iter().map(|p| { let t = f.tr.pat_adjustments().get(p.pat.hir_id).and_then(|a| a.first()).map(|a| a.source).unwrap_or(f.tr.pat_ty(p.pat)); let t = f.cx.norm(t, f.env); f.cx.param(t, None, f.env) }).collect();
    let out = { let t = f.ety(body.value); f.ty(t) };
    let sig = format!("fn({}) -> {out}", prm.iter().map(|p| if p.mode.is_empty() { p.ty.clone() } else { format!("{} {}", p.mode, p.ty) }).collect::<Vec<_>>().join(", "));
    let ns = f.cx.cur_ns.borrow().clone();
    let full = |s: &str| f.cx.abs(|| s.to_string());
    let _ = full;
    let (to, key, sig) = match f.lift_to.take() { Some((n, s)) => (n.clone(), n[4..].to_string(), s), None => (f.cx.lift.first().filter(|(_, t)| *t == sig)?.0.clone(), String::new(), sig) };
    let (ek, fk) = names(&key);
    let put = f.ety(body.value).is_ref() && f.ety(body.value).ref_mutability().is_some_and(|m| m.is_mut()) && f.ety(body.value).peel_refs().is_numeric();
    let out = if key.is_empty() { out } else { sig.rsplit_once(" -> ").unwrap().1.to_string() };
    // Captures, also those of closures that get pasted into this one.
    let mut ids: Vec<HirId> = vec![];
    let mut todo = vec![c.def_id];
    let mut seen = std::collections::HashSet::new();
    while let Some(d) = todo.pop() {
        if !seen.insert(d) { continue; }
        for (id, _) in tcx.upvars_mentioned(d).into_iter().flatten() {
            if let Some(c2) = f.closures.get(id) { todo.push(c2.def_id); } else if !ids.contains(id) && f.locals.contains_key(id) { ids.push(*id); }
        }
    }
    let (mut caps, mut vals, mut was) = (vec![], vec![], vec![]);
    for id in &ids {
        let t = f.inst_ty(f.tr.node_type(*id));
        let u = t.peel_refs();
        if matches!(f.k(u), K::Cell | K::Lock) { let r = f.cx.gap("closure that owns a cell", c.fn_decl_span); return Some(format!("rt.todo<{to}>({})", crate::lit::str_lit(&r))); }
        let ts = f.ty(u);
        let ts = f.cx.strip_view(ts);
        let ts = if let Some(x) = ts.strip_prefix('[').and_then(|x| x.strip_suffix(']')) { if x.contains(';') { ts.clone() } else { format!("Vec<{x}>") } } else { ts };
        let base = tcx.hir_name(*id).to_string();
        let mut n = f.cx.var_name(&if base == "self" { "me_c".to_string() } else { base });
        while n == "cx" || caps.iter().any(|(m, _): &(String, String)| *m == n) { n.push('_'); }
        let v = f.locals[id].v.clone();
        vals.push(format!("{n}: {}", if f.copy(u) { v.s.clone() } else { own(&v) }));
        was.push((*id, f.locals.remove(id).unwrap()));
        f.bind(*id, V { view: !f.copy(u), ..V::place(n.clone()) });
        caps.push((n, ts));
    }
    let mut ps = vec![];
    for (p, m) in body.params.iter().zip(&prm) {
        let n = match p.pat.kind { hir::PatKind::Binding(_, id, n, None) => f.declare(id, n.as_str(), false), _ => f.t("p") };
        ps.push(format!("{}{n}: {}", if m.mode.is_empty() { String::new() } else { format!("{} ", m.mode) }, m.ty));
    }
    let saved = (std::mem::replace(&mut f.ret, crate::fx::Ret::Closure), std::mem::take(&mut f.restores), std::mem::take(&mut f.loops), std::mem::replace(&mut f.inlined, 0), f.ret_ty);
    let opens = std::mem::take(&mut f.opens);
    f.ret_ty = f.ety(body.value);
    if put { ps.push(format!("put_v: {}", f.ty(f.ret_ty.peel_refs()))); }
    let b = f.body(|f| if put { let l = f.lhs(body.value); f.emit(format!("{l} = put_v")); } else { f.tail(body.value, crate::fx::Dst::Ret) });
    (f.ret, f.restores, f.loops, f.inlined, f.ret_ty) = saved;
    f.opens = opens;
    for (id, l) in was { f.locals.insert(id, l); }
    let mut all = f.cx.lifted.borrow_mut();
    let v = all.entry((ns.clone(), key.clone())).or_default();
    let leaf: String = f.cx.cur_fn.borrow().strip_prefix(&format!("{ns}.")).unwrap_or("").chars().map(|c| if c.is_alphanumeric() { c.to_ascii_lowercase() } else { '_' }).collect();
    let name = format!("F{}", v.len() + 1);
    let mut text = format!("fn {fk}{}_{leaf}(mut cx: rs.Cx{}{}", v.len() + 1, if ps.is_empty() { "" } else { ", " }, ps.join(", "));
    for (n, t) in &caps { text.push_str(&format!(", {n}: {t}")); }
    text.push_str(&format!(") -> {out} needs {{ std.sys.Host }} {{\n{b}\n}}"));
    v.push(Lifted { name: name.clone(), caps, text });
    let var = module_variant(&ns);
    Some(format!("{to}.{var}({ek}.{name}{})", if vals.is_empty() { String::new() } else { format!(" {{ {} }}", vals.join(", ")) }))
}

/// The enum and the function prefix of the closures of one type.
fn names(key: &str) -> (String, String) { if key.is_empty() { ("Fn".into(), "f".into()) } else { (format!("Fn{key}"), format!("f_{}_", &key.to_lowercase()[key.len() - 4..])) } }

/// A module's variant in the shared enum: its path below the crate in camel case.
pub fn module_variant(ns: &str) -> String {
    ns.split_once('.').map_or(ns, |x| x.1).split(['.', '_']).map(|w| { let mut c = w.chars(); c.next().map(|a| a.to_uppercase().collect::<String>() + c.as_str()).unwrap_or_default() }).collect()
}

/// `Rc::as_ref` as a function: what the handle leads to.
fn rc_as_ref<'tcx>(f: &mut Fx<'_, 'tcx>, x: E<'tcx>, k: &str, args: &[V]) -> Option<V> {
    if k != "AsRef::as_ref" && k != "Deref::deref" && k != "Rc::as_ref" && k != "Arc::as_ref" { return None; }
    let a = f.tr.node_args(x.hir_id);
    let t = f.cx.norm(f.inst_ty(a.types().next()?), f.env);
    if f.k(t) != K::Rc { return None; }
    Some(f.deref(args.first()?.clone(), t, x))
}

/// A function's name as a value of the enum of its type: a variant whose code calls it.
pub fn lift_fn<'tcx>(f: &mut Fx<'_, 'tcx>, e: E<'tcx>, d: DefId, to: (String, String)) -> V {
    let key = to.0[4..].to_string();
    let (ek, fk) = names(&key);
    let (args, out) = to.1.strip_prefix("fn(").and_then(|s| s.split_once(") -> ")).unwrap();
    let ps = split_args(args);
    let ns = f.cx.cur_ns.borrow().clone();
    let pass: Vec<String> = ps.iter().enumerate().map(|(i, p)| if p.starts_with("mut ") { format!("mut a{i}") } else if p.starts_with("move ") { format!("move a{i}") } else { format!("a{i}") }).collect();
    let body = if f.cx.ours(d) {
        let method = f.cx.tcx.opt_associated_item(d).is_some_and(|a| a.is_method());
        let mut a = pass.clone();
        if f.cx.needs_cx.borrow().contains(&d) { a.insert(if method { 1 } else { 0 }, "mut cx".into()); }
        let mk = crate::templ::mark_value(f, d);
        let s = format!("{}{mk}({})", f.cx.qual(d), a.join(", "));
        if f.cx.fails_of(f.cx.sig(d).output()).is_some() { format!("try {s}") } else { s }
    } else {
        let k = f.cx.short(d);
        match crate::stdmap::by_value(f, &k, &pass.iter().map(|p| V::place(p.clone())).collect::<Vec<_>>()) { Some(v) => v.s, None => return f.todo(format!("std function as value: {k}"), e) }
    };
    let mut all = f.cx.lifted.borrow_mut();
    let v = all.entry((ns.clone(), key)).or_default();
    let head: Vec<String> = ps.iter().enumerate().map(|(i, p)| match p.split_once(' ') { Some((m @ ("mut" | "move"), t)) => format!("{m} a{i}: {t}"), _ => format!("a{i}: {p}") }).collect();
    let tail = format!("{}(mut cx: rs.Cx{}{}) -> {out} needs {{ std.sys.Host }} {{\n{body}\n}}", crate::cx::cap_ident(&f.cx.name(d).1.to_lowercase().replace('.', "_")), if head.is_empty() { "" } else { ", " }, head.join(", "));
    let at = v.iter().position(|l| l.text.ends_with(&tail)).unwrap_or_else(|| { let n = v.len() + 1; v.push(Lifted { name: format!("F{n}"), caps: vec![], text: format!("fn {fk}{n}_{tail}") }); v.len() - 1 });
    V::atom(format!("{}.{}({ek}.{})", to.0, module_variant(&ns), v[at].name))
}

/// Splits a parameter list at its own commas.
pub fn split_args(s: &str) -> Vec<String> {
    let (mut o, mut d, mut last) = (vec![], 0i32, 0);
    let b = s.as_bytes();
    for (i, c) in s.char_indices() { match c { '<' | '(' | '[' => d += 1, ')' | ']' => d -= 1, '>' if i == 0 || b[i - 1] != b'-' => d -= 1, ',' if d == 0 => { o.push(s[last..i].trim().to_string()); last = i + 1; } _ => {} } }
    if !s[last..].trim().is_empty() { o.push(s[last..].trim().to_string()); }
    o
}

/// `enum Fn` of one module, its dispatch and its functions.
pub fn lifted_text(fs: &[Lifted], sig: &str, key: &str) -> String {
    let ek = names(key).0;
    let mut s = format!("enum {ek} {{\n");
    for l in fs { s.push_str(&l.name); if !l.caps.is_empty() { s.push_str(&format!(" {{ {} }}", l.caps.iter().map(|(n, t)| format!("{n}: {t}")).collect::<Vec<_>>().join(", "))); } s.push('\n'); }
    let (args, out) = sig.strip_prefix("fn(").and_then(|s| s.split_once(") -> ")).unwrap();
    let ps = split_args(args);
    let head: Vec<String> = ps.iter().enumerate().map(|(i, p)| match p.split_once(' ') { Some((m @ ("mut" | "move"), t)) => format!("{m} a{i}: {t}"), _ => format!("a{i}: {p}") }).collect();
    let pass: Vec<String> = ps.iter().enumerate().map(|(i, p)| if p.starts_with("mut ") { format!("mut a{i}") } else if p.starts_with("move ") { format!("move a{i}") } else { format!("a{i}") }).collect();
    s.push_str(&format!("}}\n\nfn {ek}.call(me: {ek}, mut cx: rs.Cx{}{}) -> {out} needs {{ std.sys.Host }} {{\nmatch me {{\n", if head.is_empty() { "" } else { ", " }, head.join(", ")));
    for l in fs {
        let f = l.text[3..].split('(').next().unwrap();
        let ns: Vec<String> = l.caps.iter().map(|c| c.0.clone()).collect();
        s.push_str(&format!(".{}{} => {f}(mut cx{}{}{})\n", l.name, if ns.is_empty() { String::new() } else { format!(" {{ {} }}", ns.join(", ")) }, if pass.is_empty() { "" } else { ", " }, pass.join(", "), ns.iter().map(|n| format!(", {n}")).collect::<String>()));
    }
    s.push_str("}\n}");
    for l in fs { s.push_str("\n\n"); s.push_str(&l.text); }
    s
}

/// A closure passed down stays a closure literal.
pub fn closure_lit<'tcx>(f: &mut Fx<'_, 'tcx>, c: &'tcx hir::Closure<'tcx>) -> String {
    let body = f.cx.tcx.hir_body(c.body);
    if !f.cx.lift.is_empty() { if let Some(s) = lift(f, c) { return s; } }
    let mut ps = vec![];
    let mut pre = vec![];
    for p in body.params {
        let t = f.tr.pat_adjustments().get(p.pat.hir_id).and_then(|a| a.first()).map(|a| a.source).unwrap_or(f.tr.pat_ty(p.pat));
        let t = f.cx.norm(f.inst_ty(t), f.env);
        let mut prm = f.cx.param(t, None, f.env);
        if prm.mode.is_empty() && matches!(t.kind(), ty::Ref(_, u, _) if f.cx.has_interior_mut(u, 0)) { prm.mode = "mut"; }
        let n = match p.pat.kind {
            hir::PatKind::Binding(_, id, n, None) => f.declare(id, n.as_str(), prm.ty.starts_with("view ")),
            hir::PatKind::Wild => "_".into(),
            _ => { let n = f.t("p"); let q = p.pat; crate::pat::conds(f, q, &V::place(n.clone())); n }
        };
        ps.push(if prm.mode.is_empty() || n == "_" { n } else { format!("{} {n}", prm.mode) });
    }
    let saved = (std::mem::replace(&mut f.ret, crate::fx::Ret::Closure), std::mem::take(&mut f.restores), std::mem::take(&mut f.loops), std::mem::replace(&mut f.inlined, 0), f.ret_ty);
    f.ret_ty = f.ety(body.value);
    let put = matches!(f.ret_ty.kind(), ty::Ref(_, u, m) if m.is_mut() && u.is_numeric());
    if put { ps.push("put_v".into()); }
    let b = f.body(|f| { f.lines.append(&mut pre); if put { let l = f.lhs(body.value); f.emit(format!("{l} = put_v")); } else { f.tail(body.value, crate::fx::Dst::Ret) } });
    (f.ret, f.restores, f.loops, f.inlined, f.ret_ty) = saved;
    let b = if b.is_empty() { "()".into() } else { b };
    if b.contains('\n') { format!("{{ {} =>\n{b}\n}}", ps.join(", ")) } else { format!("{{ {} => {b} }}", ps.join(", ")) }
}

/// Pastes a closure body with its parameters bound to `args`.
pub fn apply<'tcx>(f: &mut Fx<'_, 'tcx>, c: &'tcx hir::Closure<'tcx>, args: Vec<V>) -> V {
    let body = f.cx.tcx.hir_body(c.body);
    for (p, a) in body.params.iter().zip(args) {
        let uses = count_uses(p.pat, body);
        let a = if a.parts.is_empty() && !a.place && !matches!(p.pat.kind, hir::PatKind::Wild) && (uses > 1 || !matches!(p.pat.kind, hir::PatKind::Binding(..))) { let n = f.t("x"); f.emit(format!("let {n} = {}", a.at(1))); V { view: a.view, ..V::place(n) } } else { a };
        crate::pat::conds(f, p.pat, &a);
    }
    f.inlined += 1;
    let v = if leaves(f, body.value) { early(f, body.value) } else { value(f, body.value) };
    f.inlined -= 1;
    v
}

/// The expression's value, with a leading block's statements emitted in place.
pub fn value<'tcx>(f: &mut Fx<'_, 'tcx>, e: E<'tcx>) -> V {
    let e = Fx::unblock(e);
    if let ExprKind::Block(b, None) = e.kind {
        if let Some(x) = b.expr { let (stmts, _) = (b.stmts, ()); for s in stmts { f.stmt_pub(s); } return value(f, x); }
    }
    let t = f.ety(e);
    if t.is_unit() || t.is_never() {
        f.tail(e, crate::fx::Dst::Unit);
        // A closing panic is the value, so that it takes the type its place needs.
        if t.is_never() {
            if let Some(l) = f.lines.last().and_then(|l| l.strip_prefix("rt.panic<()>(")) { let v = V::atom(format!("rt.panic({l}")); f.lines.pop(); return v; }
            if !f.lines.last().is_some_and(|l| l.starts_with("return") || l.starts_with("break") || l.starts_with("continue") || l.starts_with("fail ")) {
                return V::atom(f.diverge());
            }
        }
        return V::atom("()");
    }
    let v = f.ex(e, false);
    if v.place && !f.copy(f.aty(e)) && !f.aty(e).is_ref() && f.cx.rust_copy(f.aty(e), f.env) { return V { place: false, ..V::atom(own(&v)) }; }
    if v.place && !f.copy(f.aty(e)) && !f.aty(e).is_ref() { return V { s: format!("move {}", v.s), p: 1, ..V::default() }; }
    v
}

/// A pasted body that uses `return` or `?`: a loop that every exit breaks out of.
fn early<'tcx>(f: &mut Fx<'_, 'tcx>, e: E<'tcx>) -> V {
    let label = e.hir_id;
    let t = f.ety(e);
    let saved = (std::mem::replace(&mut f.ret, crate::fx::Ret::Inline(label)), std::mem::replace(&mut f.ret_ty, t));
    let restores = f.restores.len();
    f.loops.push(crate::fx::LoopRec { label: Some(label), brk: None, cont: None, restores, val: None });
    let b = f.body(|f| {
        let v = value(f, e);
        if t.is_unit() { f.emit("break") }
        else if !t.is_never() {
            let s = v.at(1);
            let s = if s.starts_with('.') { format!("{}{s}", f.ty(t)) } else { s };
            f.emit(format!("break {s}"))
        }
    });
    f.loops.pop();
    (f.ret, f.ret_ty) = saved;
    if t.is_unit() || t.is_never() { f.emit(format!("loop {{\n{b}\n}}")); return V::atom("()"); }
    V::bin(format!("loop {{\n{b}\n}}"), 0)
}

fn leaves<'tcx>(f: &Fx<'_, 'tcx>, e: E<'tcx>) -> bool {
    struct S<'b, 'a, 'tcx> { f: &'b Fx<'a, 'tcx>, hit: bool }
    impl<'tcx> hir::intravisit::Visitor<'tcx> for S<'_, '_, 'tcx> {
        fn visit_expr(&mut self, e: E<'tcx>) {
            match e.kind { ExprKind::Ret(_) => self.hit = true, ExprKind::Match(s, _, hir::MatchSource::TryDesugar(_)) => if let ExprKind::Call(_, [x]) = s.kind { if !self.f.cx.is_fmt_result(self.f.ety(x)) { self.hit = true; } }, ExprKind::Closure(_) => return, _ => {} }
            hir::intravisit::walk_expr(self, e);
        }
    }
    let mut s = S { f, hit: false };
    hir::intravisit::Visitor::visit_expr(&mut s, e);
    s.hit
}

fn count_uses<'tcx>(p: &'tcx hir::Pat<'tcx>, body: &'tcx hir::Body<'tcx>) -> usize {
    struct C(Vec<hir::HirId>, usize);
    impl<'v> hir::intravisit::Visitor<'v> for C {
        fn visit_path(&mut self, p: &hir::Path<'v>, _: hir::HirId) { if let Res::Local(id) = p.res { if self.0.contains(&id) { self.1 += 1; } } }
    }
    let mut b = vec![];
    crate::pat::bindings(p, &mut b);
    let mut c = C(b.iter().map(|x| x.0).collect(), 0);
    hir::intravisit::Visitor::visit_expr(&mut c, body.value);
    c.1
}

/// Calls a function-valued argument: a closure literal is pasted, a path is called.
pub fn call_fn<'tcx>(f: &mut Fx<'_, 'tcx>, func: E<'tcx>, args: Vec<V>) -> V {
    let x = crate::pat::strip(f, func);
    if let ExprKind::Closure(c) = x.kind { return apply(f, c, args); }
    if let ExprKind::Path(ref q) = x.kind {
        match f.tr.qpath_res(q, x.hir_id) {
            Res::Local(id) => {
                if let Some(c) = f.closures.get(&id).copied() { return apply(f, c, args); }
                let v = f.ex(x, false);
                if v.s.starts_with("rt.todo") { return f.todo("call of stubbed callable", func); }
                let call_args = args.iter().map(|a| a.s.clone()).collect::<Vec<_>>().join(", ");
                if v.s.contains('(') || v.s.contains('.') || v.s.starts_with('{') {
                    let g = f.t("g");
                    f.emit(format!("let {g} = {}", v.s));
                    return V::atom(format!("{g}({call_args})"));
                }
                return V::atom(format!("{}({call_args})", v.post()));
            }
            Res::Def(DefKind::Ctor(of, _), d) => {
                let tcx = f.cx.tcx;
                let p = tcx.parent(d);
                if of == CtorOf::Variant && !f.cx.ours(p) && tcx.item_name(tcx.parent(p)).as_str() == "Cow" {
                    let vn = tcx.item_name(p);
                    if let Some(a0) = args.first() {
                        if vn.as_str() == "Owned" { return if a0.place { V::bin(format!("move {}", a0.s), 1) } else { a0.clone() }; }
                        if vn.as_str() == "Borrowed" { return V::atom(if a0.view { own(a0) } else if a0.place { format!("{}.to_vec()", a0.post()) } else { a0.s.clone() }); }
                    }
                }
                let a: Vec<String> = args.iter().map(|a| if a.view { own(a) } else if a.place { format!("move {}", a.s) } else { a.s.clone() }).collect();
                if of == CtorOf::Variant {
                    return match crate::expr::variant_path_opt(f, p) {
                        Some(vp) => V::atom(format!("{vp}({})", a.join(", "))),
                        None => f.todo(format!("foreign enum {}::{}", tcx.item_name(tcx.parent(p)), tcx.item_name(p)), func),
                    };
                }
                return V::atom(format!("{} {{ {} }}", f.cx.qual(p), a.iter().enumerate().map(|(i, a)| format!("f{i}: {a}")).collect::<Vec<_>>().join(", ")));
            }
            Res::Def(DefKind::Fn | DefKind::AssocFn, d) => {
                let sig = f.cx.sig(d);
                if f.cx.ours(d) {
                    let mut a: Vec<String> = args.iter().zip(sig.inputs()).map(|(a, t)| { let p = f.cx.param(*t, Some(d), f.env); if p.mode == "mut" || p.mode == "move" && a.place { format!("{} {}", p.mode, a.s) } else { a.s.clone() } }).collect();
                    if f.cx.needs_cx.borrow().contains(&d) { let at = f.cx.tcx.opt_associated_item(d).is_some_and(|a| a.is_method()) as usize; a.insert(at, "mut cx".into()); }
                    let mk = crate::templ::mark_value(f, d);
                    let s = format!("{}{mk}({})", f.cx.qual(d), a.join(", "));
                    return if f.cx.fails_of(f.cx.fn_out(d)).is_some() { V::bin(format!("try {s}"), 0) } else { V::atom(s) };
                }
                let k = f.cx.short(d);
                let own = f.cx.norm(f.ety(x).fn_sig(f.cx.tcx).skip_binder().output(), f.env);
                let a0 = args.first().map(|v| if v.place && !v.view { format!("move {}", v.s) } else { v.s.clone() });
                match (k.as_str(), a0) {
                    ("Default::default", _) => return V::atom(crate::stdmap::default_of(f, own)),
                    (_, None) if k.ends_with("::new") && matches!(f.k(own), K::Str | K::Vec | K::Map | K::Set | K::Deque | K::BMap | K::BSet) => return V::atom(crate::stdmap::default_of(f, own)),
                    ("Weak::upgrade", Some(_)) => { let ar = f.cx.arena(own.walk().filter_map(|a| a.as_type()).find(|t| f.k(*t) == K::Rc).unwrap_or(own), f.env); return V::atom(format!("rs.alive(cx.{ar}, {})", args[0].s)); }
                    ("Rc::new" | "Arc::new", Some(a)) => { if matches!(f.k(own), K::Str | K::Vec) { return V::bin(a, 1); } let ar = f.cx.arena(own, f.env); return V::atom(format!("cx.{ar}.insert({a})")); }
                    ("f32::max" | "f32::min" | "f64::max" | "f64::min", Some(_)) if args.len() == 2 => return V::atom(format!("{}.{}({})", args[0].post(), k.rsplit("::").next().unwrap(), args[1].s)),
                    _ => {}
                }
                if matches!(k.as_str(), "From::from" | "Into::into") && args.len() == 1 && matches!(f.k(own), K::Str | K::Vec) && f.ety(x).fn_sig(f.cx.tcx).skip_binder().inputs()[0].is_ref() { return V::atom(format!("rs.own({})", args[0].s)); }
                if let Some(v) = rc_as_ref(f, x, &k, &args) { return v; }
                if let Some(v) = crate::stdmap::by_value(f, &k, &args) { return v; }
                return f.todo(format!("std function as value: {k}"), func);
            }
            _ => {}
        }
    }
    let v = f.ex(x, false);
    if v.s.starts_with("rt.todo") { return f.todo("call of stubbed callable", func); }
    let call_args = args.iter().map(|a| a.s.clone()).collect::<Vec<_>>().join(", ");
    if v.s.contains('(') || v.s.contains('.') || v.s.starts_with('{') {
        let g = f.t("g");
        f.emit(format!("let {g} = {}", v.s));
        return V::atom(format!("{g}({call_args})"));
    }
    V::atom(format!("{}({call_args})", v.post()))
}
