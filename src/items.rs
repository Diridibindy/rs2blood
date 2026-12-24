//! Items: types, constants, functions, impls and traits, grouped into one file per module.
use crate::cx::{field, kw, Cx};
use crate::fx::{Dst, Fx, Ret, V};
use crate::types::K;
use rustc_hir as hir;
use rustc_hir::def::{DefKind, Res};
use rustc_hir::{ExprKind, ItemKind, PatKind};
use rustc_middle::ty::{self, Ty};
use rustc_span::def_id::{DefId, LocalDefId, LOCAL_CRATE};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::panic::{catch_unwind, AssertUnwindSafe};

pub type Files = BTreeMap<String, Vec<String>>;

/// `static X: T` with no interior mutability is a constant.
pub fn is_const_static(cx: &Cx<'_>, d: DefId) -> bool {
    if matches!(cx.tcx.def_kind(d), DefKind::Static { mutability: hir::Mutability::Mut, .. }) { return false; }
    let t = cx.tcx.type_of(d).instantiate_identity().skip_norm_wip();
    !shared(cx, t, 0)
}

fn shared<'tcx>(cx: &Cx<'tcx>, t: Ty<'tcx>, depth: usize) -> bool {
    if depth > 6 { return false; }
    if let ty::Adt(a, _) = t.kind() { if cx.tcx.item_name(a.did()).as_str() == "LocalKey" { return true; } }
    if matches!(cx.kind(t), K::Cell | K::Lock | K::Once | K::Atomic) { return true; }
    match t.kind() {
        ty::Adt(a, args) if cx.ours(a.did()) => a.all_fields().any(|f| shared(cx, f.ty(cx.tcx, args).skip_norm_wip(), depth + 1)),
        ty::Adt(_, args) => args.types().any(|t| shared(cx, t, depth + 1)),
        ty::Array(t, _) | ty::Slice(t) | ty::Ref(_, t, _) => shared(cx, t, depth + 1),
        ty::Tuple(ts) => ts.iter().any(|t| shared(cx, t, depth + 1)),
        _ => false,
    }
}

pub fn is_thread_local(cx: &Cx<'_>, d: DefId) -> bool { matches!(cx.tcx.type_of(d).instantiate_identity().skip_norm_wip().kind(), ty::Adt(a, _) if cx.tcx.item_name(a.did()).as_str() == "LocalKey") }

/// Whether a use of this constant or static goes through `cx`.
pub fn in_cx(cx: &Cx<'_>, d: DefId) -> bool {
    match cx.tcx.def_kind(d) { DefKind::Static { .. } => !is_const_static(cx, d), DefKind::Const => is_thread_local(cx, d), _ => false }
}

fn io_call(k: &str) -> bool {
    let (h, m) = k.split_once("::").unwrap_or(("", k));
    matches!(h, "fs" | "env" | "process" | "File" | "OpenOptions" | "DirEntry" | "ReadDir" | "Command") || h == "Path" && matches!(m, "exists" | "is_file" | "is_dir" | "canonicalize" | "metadata" | "read_dir" | "try_exists") || h == "PathBuf" && m == "exists" || matches!(k, "Timestamp::now" | "TimeZone::system" | "Zoned::now" | "SystemTime::now" | "Instant::now" | "Instant::elapsed" | "SystemTime::elapsed" | "stdio::_print" | "io::_print" | "stdio::stdout" | "stdio::stderr")
}

/// A payload of a large enum leaves the function only when the enum itself was a view.
fn view_reads(b: &str) -> String {
    let path = |c: char| c.is_alphanumeric() || "_.[]".contains(c);
    let place = |s: &str| s.starts_with(|c: char| c.is_lowercase()) && s.chars().all(path) && !matches!(s, "true" | "false") && !s.starts_with("cx.")
        // A local that holds views itself would be borrowed in their place.
        && !["Option<", "Result<", "("].iter().any(|t| b.contains(&format!("let {s}: {t}")));
    b.lines().map(|l| {
        let mut l = l.to_string();
        if let Some(i) = l.find("match ") { if let Some(x) = l[i + 6..].strip_suffix(" {") { if place(x) && !l[..i].ends_with(|c: char| c.is_alphanumeric()) { l = format!("{}match rs.vw({x}) {{", &l[..i]); } } }
        if let (Some(i), Some(x)) = (l.find(" = "), l.strip_suffix(" else {")) { if l.trim_start().starts_with("let .") { let x = x[i + 3..].to_string(); if place(&x) { l = format!("{} = rs.vw({x}) else {{", &l[..i]); } } }
        let mut at = 0;
        while let Some(i) = l[at..].find(" is .").map(|i| i + at) {
            let from = l[..i].rfind(|c| !path(c)).map_or(0, |j| j + 1);
            let x = l[from..i].to_string();
            if place(&x) && !l[..from].ends_with("move ") && !l[..from].ends_with(')') { l = format!("{}rs.vw({x}){}", &l[..from], &l[i..]); at = i + 12; } else { at = i + 5; }
        }
        l
    }).collect::<Vec<_>>().join("\n")
}

fn namesake(cx: &Cx<'_>, d: DefId) -> bool {
    let tcx = cx.tcx;
        let Some(p) = tcx.opt_parent(d) else { return false };
        matches!(tcx.type_of(p).instantiate_identity().skip_norm_wip().kind(), ty::Adt(a, _) if tcx.inherent_impls(a.did()).iter().any(|x| tcx.associated_items(*x).in_definition_order().any(|y| y.name() == tcx.item_name(d))))
}

/// Who needs `cx` and who does I/O, closed over the call graph.
/// A borrow answered out of an arena: the checker follows a field of the value only from a name.
fn name_reads(b: &str) -> String {
    let word = |s: &str| !s.is_empty() && s.chars().all(|c| c.is_alphanumeric() || "_.".contains(c));
    let last = b.lines().count().saturating_sub(1);
    b.lines().enumerate().map(|(i, l)| {
        let ind = &l[..l.len() - l.trim_start().len()];
        let (arm, x) = match l.trim_start().split_once(" => ") { Some((a, x)) if a.starts_with('.') => (Some(a), x), None if i == last => (None, l.trim_start()), _ => return l.to_string() };
        let (some, y) = match x.strip_prefix(".Some(").and_then(|y| y.strip_suffix(')')) { Some(y) => (true, y), None => (false, x) };
        let Some((at, rest)) = y.strip_prefix("cx.rc_").and_then(|y| y.split_once(").")) else { return l.to_string() };
        if !at.split_once(".at(").is_some_and(|(a, h)| word(a) && word(h)) || !word(rest) { return l.to_string(); }
        let r = if some { format!(".Some(held.{rest})") } else { format!("held.{rest}") };
        match arm { Some(a) => format!("{ind}{a} => {{\n{ind}let held = cx.rc_{at})\n{ind}{r}\n{ind}}}"), None => format!("{ind}let held = cx.rc_{at})\n{ind}{r}") }
    }).collect::<Vec<_>>().join("\n")
}

pub fn needs(cx: &Cx<'_>, known_cx: &HashSet<String>, known_io: &HashSet<String>) {
    let tcx = cx.tcx;
    let mut calls: HashMap<DefId, HashSet<DefId>> = HashMap::new();
    let (mut c, mut io) = (HashSet::new(), HashSet::new());
    struct S<'b, 'tcx> { cx: &'b Cx<'tcx>, tr: &'tcx ty::TypeckResults<'tcx>, calls: HashSet<DefId>, c: bool, io: bool }
    impl<'tcx> S<'_, 'tcx> {
        /// A closure parameter, not a stored function.
        fn is_param(&self, g: &hir::Expr<'_>) -> bool {
            let ExprKind::Path(hir::QPath::Resolved(_, p)) = g.kind else { return matches!(g.kind, ExprKind::Path(_)) };
            let Res::Local(id) = p.res else { return true };
            matches!(self.cx.tcx.parent_hir_node(id), hir::Node::Param(_))
        }
        /// A stored function handed on as a closure is called inside one.
        fn passes(&mut self, d: DefId, args: Vec<&'tcx hir::Expr<'tcx>>) {
            let env = ty::TypingEnv::non_body_analysis(self.cx.tcx, self.tr.hir_owner.to_def_id());
            for (a, t) in args.into_iter().zip(self.cx.sig(d).inputs()) {
                if !self.cx.fn_like_pub(t.peel_refs(), Some(d)) { continue; }
                let mut x = crate::fx::Fx::unblock(a);
                while let ExprKind::AddrOf(_, _, y) | ExprKind::Unary(hir::UnOp::Deref, y) = x.kind { x = crate::fx::Fx::unblock(y); }
                let Some(at) = self.tr.expr_ty_opt(x) else { continue };
                let dy = matches!(at.peel_refs().kind(), ty::Dynamic(..));
                if let Some(u) = self.cx.callable(at).or_else(|| dy.then(|| at.peel_refs())) { if self.cx.stored_fn(u, env).is_some() && !(dy && self.is_param(x)) { self.c = true; self.io = true; } }
            }
        }
        fn land(&mut self, d: DefId, a: ty::GenericArgs<'tcx>) {
            if a.is_empty() { return; }
            let env = ty::TypingEnv::non_body_analysis(self.cx.tcx, self.tr.hir_owner.to_def_id());
            let a = self.cx.tcx.erase_and_anonymize_regions(a);
            if let Ok(Some(i)) = ty::Instance::try_resolve(self.cx.tcx, env, d, a) { if self.cx.ours(i.def_id()) { self.hit(i.def_id()); } }
        }
        fn hit(&mut self, d: DefId) { if self.cx.ours(d) { self.calls.insert(d); if matches!(self.cx.tcx.def_kind(d), DefKind::Static { .. } | DefKind::Const) && in_cx(self.cx, d) { self.c = true; } } else if matches!(self.cx.tcx.def_kind(d), DefKind::Fn | DefKind::AssocFn) && io_call(&self.cx.short(d)) { self.io = true; } }
    }
    impl<'tcx> hir::intravisit::Visitor<'tcx> for S<'_, 'tcx> {
        type NestedFilter = rustc_middle::hir::nested_filter::OnlyBodies;
        fn maybe_tcx(&mut self) -> ty::TyCtxt<'tcx> { self.cx.tcx }
        fn visit_expr(&mut self, e: &'tcx hir::Expr<'tcx>) {
            if let Some(d) = self.tr.type_dependent_def_id(e.hir_id) { self.hit(d); }
            // A std trait method that lands in one of our impls.
            if let ExprKind::Call(c, _) = e.kind { if let (Some(d), ExprKind::Path(_)) = (self.cx.callee(self.tr, e), &c.kind) { if !self.cx.ours(d) && self.cx.tcx.trait_of_assoc(d).is_some() { self.land(d, self.tr.node_args(c.hir_id)); } } }
            if let (ExprKind::MethodCall(..), Some(d)) = (&e.kind, self.tr.type_dependent_def_id(e.hir_id)) { if !self.cx.ours(d) && self.cx.tcx.trait_of_assoc(d).is_some() { self.land(d, self.tr.node_args(e.hir_id)); } }
            // Shared values live in arenas in `cx`.
            if let ExprKind::MethodCall(_, r, ..) = e.kind { if self.tr.type_dependent_def_id(e.hir_id).is_some_and(|d| self.cx.short(d).starts_with("Write::")) && self.tr.expr_ty_adjusted_opt(r).is_some_and(|t| crate::types::is_writer(self.cx, t)) { self.io = true; } }
            let Some(mut t) = self.tr.expr_ty_opt(e) else { return hir::intravisit::walk_expr(self, e) };
            for a in self.tr.expr_adjustments(e) {
                if let ty::adjustment::Adjust::Deref(_) = &a.kind {
                    if matches!(self.cx.kind(t), K::Rc | K::Weak) { self.c = true; }
                    else if let Some(dd) = self.cx.deref_impl(t) { self.hit(dd); }
                }
                t = a.target;
            }
            match e.kind {
                ExprKind::Unary(hir::UnOp::Deref, x) => {
                    let xt = self.tr.expr_ty_adjusted(x);
                    if matches!(self.cx.kind(xt), K::Rc | K::Weak) { self.c = true; }
                    else if let Some(dd) = self.cx.deref_impl(xt) { self.hit(dd); }
                }
                // A stored function is called with everything it may need.
                ExprKind::Call(g, _) if self.cx.callee(self.tr, e).is_none() && self.tr.expr_ty_opt(g).is_some_and(|t| {
                    let u = t.peel_refs();
                    let env = ty::TypingEnv::non_body_analysis(self.cx.tcx, self.tr.hir_owner.to_def_id());
                    self.cx.callable(u).is_some_and(|c| self.cx.stored_fn(c, env).is_some())
                        || matches!(u.kind(), ty::Dynamic(..)) && !self.is_param(crate::fx::Fx::unblock(g)) && self.cx.stored_fn(u, env).is_some()
                }) => { self.c = true; self.io = true; }
                ExprKind::Call(_, args) | ExprKind::MethodCall(_, _, args, _) => if let Some(d) = self.cx.callee(self.tr, e) {
                    if self.cx.ours(d) { let v: Vec<_> = match e.kind { ExprKind::MethodCall(_, r, ..) => std::iter::once(r).chain(args).collect(), _ => args.iter().collect() }; self.passes(d, v); }
                    if !self.cx.ours(d) {
                        let k = self.cx.short(d);
                        if matches!(k.as_str(), "Rc::new" | "Arc::new" | "Rc::new_cyclic" | "Weak::upgrade" | "Rc::strong_count" | "Arc::strong_count" | "Rc::try_unwrap" | "Rc::get_mut" | "Arc::get_mut" | "Rc::make_mut" | "Arc::make_mut" | "Arc::new_cyclic") {
                            let t = self.tr.expr_ty(e);
                            if self.cx.kind(t) != K::Str && self.cx.kind(t) != K::Vec { self.c = true; }
                        } else if k == "Default::default" && self.cx.kind(self.tr.expr_ty(e)) == K::Rc {
                            self.c = true;
                        } else if k == "Option::as_deref" {
                            let recv = match e.kind { ExprKind::MethodCall(_, r, ..) => Some(r), _ => args.first() };
                            if recv.and_then(|r| self.tr.expr_ty_opt(r)).is_some_and(|t| matches!(t.peel_refs().kind(), ty::Adt(_, a) if a.types().next().is_some_and(|u| matches!(self.cx.kind(u.peel_refs()), K::Rc)))) { self.c = true; }
                        } else if matches!(k.as_str(), "AsRef::as_ref" | "Rc::as_ref" | "Arc::as_ref" | "Deref::deref") {
                            let recv = match e.kind { ExprKind::MethodCall(_, r, ..) => Some(r), _ => args.first() };
                            if recv.and_then(|r| self.tr.expr_ty_opt(r)).is_some_and(|rt| matches!(self.cx.kind(rt.peel_refs()), K::Rc | K::Weak)) {
                                self.c = true;
                            }
                        } else if k == "ToString::to_string" {
                            let recv = match e.kind { ExprKind::MethodCall(_, r, ..) => Some(r), _ => args.first() };
                            if let Some(ty::Adt(a, _)) = recv.and_then(|r| self.tr.expr_ty_opt(r)).map(|t| t.peel_refs().kind()) {
                                if self.cx.ours(a.did()) { if let Some(fd) = self.cx.display_fmt(a.did()) { self.hit(fd); } }
                            }
                        } else if self.cx.raw_path(d).ends_with("::new_display") {
                            if let Some(a0) = args.first().and_then(|a| self.tr.expr_ty_opt(a)) {
                                if let ty::Adt(a, _) = a0.peel_refs().kind() {
                                    if self.cx.ours(a.did()) { if let Some(fd) = self.cx.display_fmt(a.did()) { self.hit(fd); } }
                                }
                            }
                        } else if k == "Into::into" {
                            let recv = match e.kind { ExprKind::MethodCall(_, r, ..) => Some(r), _ => args.first() };
                            if let (Some(ft), Some(tt)) = (recv.and_then(|r| self.tr.expr_ty_opt(r)), self.tr.expr_ty_opt(e)) {
                                if let ty::Adt(ta, _) = tt.kind() {
                                    if self.cx.ours(ta.did()) {
                                        if let Some(tr) = self.cx.tcx.get_diagnostic_item(rustc_span::sym::From) {
                                            for imp in self.cx.tcx.all_impls(tr).filter(|i| self.cx.ours(*i)) {
                                                let r = self.cx.tcx.impl_trait_ref(imp).skip_binder();
                                                if matches!(r.self_ty().kind(), ty::Adt(b, _) if b.did() == ta.did()) {
                                                    let a = self.cx.tcx.erase_and_anonymize_regions(r.args.types().nth(1).unwrap());
                                                    let fn_ft = self.cx.tcx.erase_and_anonymize_regions(ft);
                                                    let same_from = a == fn_ft || a.peel_refs() == fn_ft.peel_refs() || matches!((a.peel_refs().kind(), fn_ft.peel_refs().kind()), (ty::Adt(x, _), ty::Adt(y, _)) if x.did() == y.did());
                                                    if same_from {
                                                        if let Some(fd) = self.cx.tcx.associated_items(imp).in_definition_order().next() { self.hit(fd.def_id); }
                                                        break;
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                },
                _ => {}
            }
            if let ExprKind::Path(ref q) = e.kind { if let Res::Def(_, d) = self.tr.qpath_res(q, e.hir_id) { self.hit(d); if !self.cx.ours(d) && matches!(self.cx.tcx.def_kind(d), DefKind::AssocFn) && matches!(self.cx.short(d).as_str(), "Rc::new" | "Arc::new" | "Weak::upgrade") { self.c = true; } if !self.cx.ours(d) && matches!(self.cx.short(d).as_str(), "AsRef::as_ref" | "Deref::deref") && self.tr.node_args(e.hir_id).types().next().is_some_and(|t| matches!(self.cx.kind(t), K::Rc)) { self.c = true; } } }
            hir::intravisit::walk_expr(self, e);
        }
    }
    for id in tcx.hir_body_owners() {
        let k = tcx.def_kind(id);
        if !matches!(k, DefKind::Fn | DefKind::AssocFn) { continue; }
        let mut s = S { cx, tr: tcx.typeck(id), calls: HashSet::new(), c: false, io: false };
        hir::intravisit::Visitor::visit_expr(&mut s, tcx.hir_body_owned_by(id).value);
        let d = id.to_def_id();
        let (ns, n) = cx.raw_name(d);
        let twin = tcx.trait_item_of(d).is_some_and(|t| t != d && cx.ours(t)) && namesake(cx, d);
        if let Some((x, y)) = cx.by_hand(d).filter(|_| !twin) { if let Some(t) = tcx.trait_item_of(d) { if cx.ours(t) && !cx.adopted.contains_key(&cx.raw_name(t).0) { calls.entry(t).or_default().insert(d); } } if x { c.insert(d); } if y { io.insert(d); } continue; }
        // An impl here for a hand-written type of another crate is still ours to translate.
        if let Some(sigs) = cx.adopted.get(&ns).filter(|s| !twin && s.contains_key(&n) || ns.split('.').next() == Some(tcx.crate_name(LOCAL_CRATE).as_str())) {
            if let Some(&(x, y)) = sigs.get(&n) { if x { c.insert(d); } if y { io.insert(d); } }
            continue;
        }
        if s.c { c.insert(d); }
        if s.io { io.insert(d); }
        for x in &s.calls { if !x.is_local() { let (ns, n) = cx.raw_name(*x); let q = format!("{ns}.{n}"); if known_cx.contains(&q) { c.insert(*x); } if known_io.contains(&q) { io.insert(*x); } if let Some(&(a, b)) = cx.adopted.get(&ns).and_then(|m| m.get(&n)) { if a { c.insert(*x); } if b { io.insert(*x); } } } }
        // A trait method needs what any of its impls needs, and the other way round.
        if let Some(t) = tcx.trait_item_of(d) { if cx.ours(t) { if !cx.adopted.contains_key(&cx.raw_name(t).0) { calls.entry(t).or_default().insert(d); } s.calls.insert(t); let (ns, n) = cx.raw_name(t); let q = format!("{ns}.{n}"); if known_cx.contains(&q) { c.insert(t); } if known_io.contains(&q) { io.insert(t); } } }
        calls.entry(d).or_default().extend(s.calls);
    }
    for t in tcx.hir_crate_items(()).trait_items() {
        let d = t.owner_id.to_def_id();
        let (ns, n) = cx.raw_name(d);
        // Another crate's impl may need them.
        let q = format!("{ns}.{n}");
        if known_cx.contains(&q) { c.insert(d); }
        if known_io.contains(&q) { io.insert(d); }
        if let Some(&(x, y)) = cx.adopted.get(&ns).and_then(|s| s.get(&n)) { if x { c.insert(d); } if y { io.insert(d); } }
    }
    for id in tcx.hir_crate_items(()).free_items() {
        if let hir::ItemKind::Impl(im) = tcx.hir_item(id).kind {
            if im.of_trait.is_some() {
                let tr = tcx.impl_trait_ref(id.owner_id.to_def_id()).skip_binder().def_id;
                if !tr.is_local() && cx.ours(tr) {
                    for a in tcx.associated_items(tr).in_definition_order() {
                        let (ns, n) = cx.raw_name(a.def_id);
                        let q = format!("{ns}.{n}");
                        if known_cx.contains(&q) { c.insert(a.def_id); }
                        if known_io.contains(&q) { io.insert(a.def_id); }
                    }
                }
            }
        }
    }
    for set in [&mut c, &mut io] {
        loop {
            let n = set.len();
            for (f, cs) in &calls { if !set.contains(f) && cs.iter().any(|x| set.contains(x)) { set.insert(*f); } }
            if set.len() == n { break; }
        }
        set.retain(|d| matches!(tcx.def_kind(*d), DefKind::Fn | DefKind::AssocFn));
    }
    *cx.needs_cx.borrow_mut() = c;
    *cx.needs_io.borrow_mut() = io;
}

pub struct Out<'a, 'tcx> { pub cx: &'a Cx<'tcx>, pub files: Files, derives: HashMap<DefId, Vec<&'static str>>, text_done: HashSet<DefId>, impls: HashSet<String> }

impl<'a, 'tcx> Out<'a, 'tcx> {
    pub fn new(cx: &'a Cx<'tcx>) -> Self { Out { cx, files: BTreeMap::new(), derives: HashMap::new(), text_done: HashSet::new(), impls: HashSet::new() } }

    fn push(&mut self, ns: &str, s: String) { if s.is_empty() { return; } self.files.entry(ns.to_string()).or_default().push(s); }

    pub fn run(&mut self) {
        let tcx = self.cx.tcx;
        let ids: Vec<LocalDefId> = tcx.hir_crate_items(()).free_items().map(|i| i.owner_id.def_id).collect();
        for &id in &ids { self.collect_derive(id); }
        for &id in &ids {
            let r = catch_unwind(AssertUnwindSafe(|| self.item(id)));
            if r.is_err() { self.set_fn(id.to_def_id()); self.cx.gap("translator panic on an item", tcx.def_span(id)); }
        }
        // Drain monomorphized instances queued during item translation (including transitive calls).
        while let Some((id, subst, mname)) = {
            let mut q = self.cx.mono_queue.borrow_mut();
            if q.is_empty() { None } else { Some(q.remove(0)) }
        } {
            let d = id.to_def_id();
            let (ns, mname) = match mname.split_once('|') { Some((a, b)) => (a.to_string(), b.to_string()), None => (self.cx.mod_ns(d), mname) };
            *self.cx.cur_ns.borrow_mut() = ns.clone();
            let r = catch_unwind(AssertUnwindSafe(|| self.mono_item(id, subst, &mname)));
            match r {
                Ok(s) if !s.is_empty() => self.push(&ns, s),
                Ok(_) => {}
                Err(_) => { self.set_fn(d); self.cx.gap("translator panic on monomorphized item", tcx.def_span(id)); }
            }
        }
        // Empty values the code (or a later crate) leaves behind, until no new type turns up.
        let (mut done, mut named) = (HashSet::new(), HashSet::new());
        loop {
            let want: Vec<LocalDefId> = ids.iter().copied().filter(|i| matches!(tcx.def_kind(*i), DefKind::Struct | DefKind::Enum) && !done.contains(i)).filter(|i| { let (ns, n) = self.cx.name(i.to_def_id()); self.cx.holes.borrow().contains(&format!("{ns}.{n}")) }).collect();
            if want.is_empty() { break; }
            for i in want {
                done.insert(i);
                let (ns, n) = self.cx.name(i.to_def_id());
                // Two types written inside functions can share a name.
                if !named.insert(format!("{ns}.{n}")) { continue; }
                *self.cx.cur_ns.borrow_mut() = ns.clone();
                if n.contains("InternalBitFlags") || self.cx.adopted.get(&ns).is_some_and(|m| m.contains_key(&format!("{n}.hole"))) { continue; }
                let s = self.cx.hole_fn(i.to_def_id()).unwrap_or_else(|| { self.set_fn(i.to_def_id()); let r = self.cx.gap("type without an empty value", tcx.def_span(i)); format!("fn {n}.hole() -> {n} {{ rt.todo({}) }}", crate::lit::str_lit(&r)) });
                self.push(&ns, s);
            }
        }
    }

    fn collect_derive(&mut self, id: LocalDefId) {
        let tcx = self.cx.tcx;
        let hir::Node::Item(it) = tcx.hir_node_by_def_id(id) else { return };
        let ItemKind::Impl(im) = &it.kind else { return };
        let Some(_) = im.of_trait else { return };
        let tr = tcx.impl_trait_ref(id.to_def_id()).skip_binder();
        let ty::Adt(a, _) = tr.self_ty().kind() else { return };
        if !self.cx.ours(a.did()) { return; }
        let auto = tcx.is_automatically_derived(id.to_def_id());
        let n = tcx.item_name(tr.def_id).to_string();
        let d = match n.as_str() {
            "PartialEq" if auto => "Eq", "PartialOrd" | "Ord" if auto => "Ord", "Hash" if auto => "Hash", "Debug" => "Show", "Default" if auto && !a.is_enum() => "Default", "Copy" => "Copy", _ => return,
        };
        let v = self.derives.entry(a.did()).or_default();
        if !v.contains(&d) { v.push(d); }
    }

    fn item(&mut self, id: LocalDefId) {
        let tcx = self.cx.tcx;
        let hir::Node::Item(it) = tcx.hir_node_by_def_id(id) else { return };
        let d = id.to_def_id();
        // Derive output and static assertions live in `const _: () = { .. }`.
        let mut up = Some(d);
        while let Some(p) = up { if tcx.opt_item_name(p).is_some_and(|n| n.as_str().starts_with("__bitflags")) { return; } if tcx.opt_item_name(p).is_some_and(|n| n.as_str() == "_") { if let ItemKind::Impl(im) = it.kind { let serde = im.of_trait.is_some() && matches!(tcx.item_name(tcx.impl_trait_ref(d).skip_binder().def_id).as_str(), "Serialize" | "Deserialize"); if serde { self.set_fn(d); self.cx.gap("serde derive", it.span); } } return; } up = tcx.opt_parent(p); }
        if is_tls_part(self.cx, d) { return; }
        if !matches!(it.kind, ItemKind::Struct(..) | ItemKind::Impl(..)) && from_bitflags(self.cx, it.span) { return; }
        if let Some(p) = tcx.opt_parent(d) { if matches!(tcx.def_kind(p), DefKind::Fn | DefKind::AssocFn) && self.cx.by_hand(p).is_some() { return; } }
        let ns = self.cx.mod_ns(d);
        if let (ItemKind::Trait { .. }, true) = (&it.kind, self.cx.adopted.contains_key(&ns)) { if !self.cx.absent(d) { *self.cx.cur_ns.borrow_mut() = ns.clone(); self.dyn_sigs(d); } return; }
        if self.cx.adopted.contains_key(&ns) || !matches!(it.kind, ItemKind::Impl(_)) && self.cx.by_hand(d).is_some() { return; }
        *self.cx.cur_ns.borrow_mut() = ns.clone();
        match it.kind {
            ItemKind::Struct(..) => { let s = self.struct_(d); self.push(&ns, s); let s = self.by_name(d); self.push(&ns, s); }
            ItemKind::Enum(..) => { let s = self.enum_(d); self.push(&ns, s); let s = self.by_name(d); self.push(&ns, s); }
            ItemKind::Union(..) => { self.cx.gap("union", it.span); }
            ItemKind::Fn { .. } => { let s = self.func(id, None, false); self.push(&ns, s); }
            ItemKind::Const(..) if is_thread_local(self.cx, d) => self.global(id, d),
            ItemKind::Static(..) if !is_const_static(self.cx, d) => { self.global(id, d) }
            ItemKind::Const(..) | ItemKind::Static(..) => { let s = self.const_(id, d); self.push(&ns, s); }
            ItemKind::Trait { .. } => { let s = self.trait_(d); self.push(&ns, s); }
            ItemKind::Impl(ref im) => self.impl_(id, im, &ns),
            _ => {}
        }
    }

    fn derive_text(&self, d: DefId) -> String {
        let mut v = self.derives.get(&d).cloned().unwrap_or_default();
        // An ordering derive needs equality.
        let a = self.cx.tcx.adt_def(d);
        let env = ty::TypingEnv::non_body_analysis(self.cx.tcx, d);
        if v.contains(&"Copy") && self.cx.textual(self.cx.tcx.type_of(d).instantiate_identity().skip_norm_wip(), 0) { v.retain(|x| *x != "Copy"); }
        let _ = env;
        if v.contains(&"Show") && self.bare(d, true) { v.retain(|x| *x != "Show"); }
        if v.contains(&"Default") && self.bare(d, false) { v.retain(|x| *x != "Default"); }
        if v.contains(&"Ord") && !v.contains(&"Eq") && !self.manual_eq(d) { v.push("Eq"); }
        v.sort();
        if v.is_empty() { String::new() } else { format!("@derive({})\n", v.join(", ")) }
    }

    /// Has a field the std derive of `Show` (or `Default`) cannot handle.
    fn bare(&self, d: DefId, show: bool) -> bool {
        let tcx = self.cx.tcx;
        if show && !self.cx.generics(d).is_empty() { return true; }
        tcx.adt_def(d).all_fields().any(|f| tcx.type_of(f.did).instantiate_identity().skip_norm_wip().walk().any(|x| x.as_type().is_some_and(|t| match t.kind() {
            ty::Array(..) | ty::FnPtr(..) | ty::RawPtr(..) => true,
            ty::Tuple(ts) => ts.len() > 4,
            ty::Dynamic(..) => self.cx.dyn_trait(t).is_none() || !show,
            _ => matches!(self.cx.kind(t), K::Rc | K::Weak | K::Iter | K::Heap) || show && self.cx.kind(t) == K::Deque || self.cx.ty(t, ty::TypingEnv::non_body_analysis(tcx, d)).starts_with("rt."),
        })) || show && self.cx.ty(tcx.type_of(f.did).instantiate_identity().skip_norm_wip(), ty::TypingEnv::non_body_analysis(tcx, d)).replace("view str", "").contains("view "))
    }

    /// Traits a derive cannot give this type.
    fn by_name(&self, d: DefId) -> String {
        if !self.derives.get(&d).is_some_and(|v| v.contains(&"Show")) || !self.bare(d, true) { return String::new(); }
        let (n, g) = (self.cx.name(d).1, self.cx.generics(d));
        let args = if g.is_empty() { String::new() } else { format!("<{}>", g[1..g.len() - 1].split(", ").map(|p| p.split(':').next().unwrap()).collect::<Vec<_>>().join(", ")) };
        format!("impl{g} std.Show for {n}{args} {{\nfn show(x: Self, mut s: str) {{ s.push(\"{n}\") }}\n}}")
    }

    fn manual_eq(&self, d: DefId) -> bool {
        let tcx = self.cx.tcx;
        tcx.lang_items().eq_trait().is_some_and(|t| tcx.all_impls(t).any(|i| matches!(tcx.impl_trait_ref(i).skip_binder().self_ty().kind(), ty::Adt(a, _) if a.did() == d)))
    }

    fn fields(&self, d: DefId, v: &ty::VariantDef, args: ty::GenericArgs<'tcx>) -> Vec<(String, String)> {
        let env = ty::TypingEnv::non_body_analysis(self.cx.tcx, d);
        v.fields.iter().filter_map(|f| {
            let raw = f.ty(self.cx.tcx, args).skip_norm_wip();
            let t = self.cx.norm(raw, env);
            if self.cx.kind(t) == K::Phantom { return None; }
            // Text and slices behind references are the struct's own copy here.
            let s = match t.kind() { ty::Ref(_, u, m) if !m.is_mut() && matches!(u.kind(), ty::Slice(_)) => { let s = self.cx.ty(raw, env); format!("Vec<{}>", &s[1..s.len() - 1]) } _ => self.cx.ty(raw, env) };
            let s = if let (K::Opt, ty::Adt(_, a)) = (self.cx.kind(t), t.kind()) { match a.types().next().unwrap().kind() { ty::Ref(_, u, _) if matches!(u.kind(), ty::Slice(_)) => { let s = self.cx.ty(raw, env); format!("Option<Vec<{}>>", &s[8..s.len() - 2]) } _ => s } } else { s };
            let s = if self.cx.tcx.adt_def(d).is_enum() && crate::expr::enum_owns(t) && s.starts_with('[') { format!("Vec<{}>", &s[1..s.len() - 1]) } else { s };
            let s = if self.cx.static_field(f.did).is_some() { self.cx.strip_view(s) } else { s };
            Some((field(f.name.as_str()), if s.starts_with("fn(") { s } else { s.replace("view str", "str") }))
        }).collect()
    }

    fn struct_(&self, d: DefId) -> String {
        self.set_fn(d);
        let a = self.cx.tcx.adt_def(d);
        if let Some(t) = flags_type(self.cx, d) { return include_str!("flags.txt").replace("@N", &self.cx.name(d).1).replace("@T", &self.cx.ty(t, ty::TypingEnv::non_body_analysis(self.cx.tcx, d))).trim_end().to_string(); }
        let args = ty::GenericArgs::identity_for_item(self.cx.tcx, d);
        let fs = self.fields(d, a.non_enum_variant(), args);
        let head = format!("{}struct {}{}", self.derive_text(d), self.cx.name(d).1, self.cx.generics(d));
        if fs.is_empty() { return format!("{head} {{}}"); }
        let one = fs.iter().map(|(n, t)| format!("{n}: {t}")).collect::<Vec<_>>().join(", ");
        if one.len() < 80 { format!("{head} {{ {one} }}") } else { format!("{head} {{\n{},\n}}", fs.iter().map(|(n, t)| format!("{n}: {t}")).collect::<Vec<_>>().join(",\n")) }
    }

    fn enum_(&self, d: DefId) -> String {
        self.set_fn(d);
        let tcx = self.cx.tcx;
        let a = tcx.adt_def(d);
        let args = ty::GenericArgs::identity_for_item(tcx, d);
        let name = self.cx.name(d).1;
        let vs: Vec<String> = a.variants().iter().map(|v| {
            let n = kw(v.name.as_str());
            let fs = self.fields(d, v, args);
            if fs.is_empty() { return n; }
            if v.ctor.is_some() { format!("{n}({})", fs.iter().map(|f| f.1.clone()).collect::<Vec<_>>().join(", ")) } else { format!("{n} {{ {} }}", fs.iter().map(|(n, t)| format!("{n}: {t}")).collect::<Vec<_>>().join(", ")) }
        }).collect();
        let g = self.cx.generics(d);
        let mut s = format!("{}enum {name}{g} {{\n{},\n}}", self.derive_text(d), vs.join(",\n"));
        if a.variants().iter().all(|v| v.fields.is_empty()) && g.is_empty() && !a.variants().is_empty() {
            let pairs: Vec<(String, String)> = a.discriminants(tcx).map(|(i, x)| {
                let v = x.to_string();
                let v: String = v.chars().take_while(|c| c.is_ascii_digit() || *c == '-').collect();
                (kw(a.variant(i).name.as_str()), v)
            }).collect();
            let arms: Vec<String> = pairs.iter().map(|(vn, v)| format!(".{vn} => {v}")).collect();
            let rev: Vec<String> = pairs.iter().map(|(vn, v)| format!("{v} => {name}.{vn}")).collect();
            s.push_str(&format!("\n\nfn {name}.discr(x: {name}) -> i64 {{\nmatch x {{\n{}\n}}\n}}", arms.join("\n")));
            s.push_str(&format!("\n\nfn {name}.from_discr(d: i64) -> {name} {{\nmatch d {{\n{}\n_ => rt.panic(\"invalid discriminant for {name}\")\n}}\n}}", rev.join("\n")));
        }
        s
    }

    fn set_fn(&self, d: DefId) { let (ns, n) = self.cx.name(d); *self.cx.cur_fn.borrow_mut() = format!("{ns}.{n}"); self.cx.owner.set(Some(d)); }

    fn const_(&mut self, id: LocalDefId, d: DefId) -> String {
        let tcx = self.cx.tcx;
        self.set_fn(d);
        let env = ty::TypingEnv::non_body_analysis(tcx, d);
        let t = self.cx.norm(tcx.type_of(d).instantiate_identity().skip_norm_wip(), env);
        let v = self.init(id, t);
        let ts = self.cx.ty(t, env);
        let ts = ts.strip_prefix("view ").map(|s| s.to_string()).unwrap_or(ts);
        let ts = if let ty::Ref(_, u, _) = t.kind() { if let ty::Slice(_) = u.kind() { array_type(&v, &ts) } else { ts } } else { ts };
        if matches!(tcx.def_kind(d), DefKind::AssocConst) {
            let g = self.cx.generics(d);
            if !g.is_empty() {
                return format!("fn {}{g}() -> {} {{ {v} }}", self.cx.name(d).1, const_ret(ts));
            }
        }
        format!("const {}: {ts} = {v}", self.cx.name(d).1)
    }

    fn init(&self, id: LocalDefId, _t: Ty<'tcx>) -> String {
        let tcx = self.cx.tcx;
        let r = catch_unwind(AssertUnwindSafe(|| {
            let mut f = Fx::new(self.cx, id);
            let b = tcx.hir_body_owned_by(id);
            f.nested(|f| V::bin(f.val(b.value, true), 1)).s
        }));
        r.unwrap_or_else(|_| { let r = self.cx.gap("translator panic", tcx.def_span(id)); format!("rt.todo({})", crate::lit::str_lit(&r)) })
    }

    /// Statics and thread locals become fields of the context.
    fn global(&mut self, id: LocalDefId, d: DefId) {
        let tcx = self.cx.tcx;
        self.set_fn(d);
        let env = ty::TypingEnv::non_body_analysis(tcx, d);
        let t = tcx.type_of(d).instantiate_identity().skip_norm_wip();
        let (ns, n) = self.cx.name(d);
                let tls = is_thread_local(self.cx, d);
        let arg = |t: Ty<'tcx>| match t.kind() { ty::Adt(_, a) => a.types().next().unwrap(), _ => t };
        let (ts, v) = if tls {
            let u = arg(t);
            let mut got = None;
            for n in tcx.hir_crate_items(()).definitions() {
                if tcx.opt_local_parent(n) == Some(id) || tcx.opt_local_parent(n).and_then(|p| tcx.opt_local_parent(p)) == Some(id) {
                    if tcx.opt_item_name(n.to_def_id()).is_some_and(|n| n.as_str().to_lowercase().contains("internal_init")) && matches!(tcx.def_kind(n), DefKind::Fn | DefKind::Const) { got = Some(n); }
                }
            }
            (self.cx.ty(u, env), match got { Some(g) => self.init(g, u), None => { let r = self.cx.gap("thread_local initialiser", tcx.def_span(d)); format!("rt.todo({})", crate::lit::str_lit(&r)) } })
        } else if self.cx.kind(t) == K::Once && matches!(t.kind(), ty::Adt(a, _) if tcx.item_name(a.did()).as_str().starts_with("Lazy")) {
            let u = arg(t);
            let b = tcx.hir_body_owned_by(id).value;
            let v = if let ExprKind::Call(_, [x]) = Fx::unblock(b).kind { let mut f = Fx::new(self.cx, id); f.nested(|f| crate::call::call_fn(f, x, vec![])).at(1) } else { "rt.todo(\"lazy static\")".into() };
            (self.cx.ty(u, env), v)
        } else {
            let ts = self.cx.strip_view(self.cx.ty(t, env));
            let mut v = self.init(id, t);
            if let ty::Ref(_, u, _) = t.kind() {
                if self.cx.dyn_trait(u).is_some() {
                    let b = tcx.hir_body_owned_by(id).value;
                    let init_ty = self.cx.norm(tcx.typeck(id).expr_ty(b).peel_refs(), env);
                    if self.cx.dyn_trait(init_ty).is_none() {
                        v = format!("{ts}.{}([{v}])", self.cx.dyn_variant(init_ty, env));
                    }
                }
            }
            (ts, v)
        };
        let ts = self.cx.strip_view(ts);
        let v = if v.contains("mut cx") || v.contains("cx.") { let r = self.cx.gap("global that needs the context", tcx.def_span(d)); format!("rt.todo({})", crate::lit::str_lit(&r)) } else { v };
        self.cx.statics.borrow_mut().push((ns, n.replace('.', "_").to_lowercase(), ts, v));
    }

    /// Emits a concrete monomorphized instance of a local function or associated constant.
    fn mono_item(&self, id: LocalDefId, subst: ty::GenericArgs<'tcx>, mname: &str) -> String {
        let tcx = self.cx.tcx;
        let d = id.to_def_id();
        self.set_fn(d);
        let env = ty::TypingEnv::fully_monomorphized();
        if matches!(tcx.def_kind(d), DefKind::AssocConst | DefKind::Const) {
            let Some(body) = tcx.hir_maybe_body_owned_by(id) else { return String::new() };
            let raw_t = tcx.type_of(d).instantiate(tcx, subst).skip_norm_wip();
            let t = self.cx.norm(raw_t, env);
            let ts = const_ret(self.cx.strip_view(self.cx.ty(t, env)));
            let mut f = Fx::new_mono(self.cx, id, subst);
            let v = f.nested(|f| V::bin(f.val(body.value, true), 1)).s;
            return format!("fn {mname}() -> {ts} {{ {v} }}");
        }
        let Some(body) = tcx.hir_maybe_body_owned_by(id) else { return String::new() };
        let raw_sig = self.cx.sig(d);
        let sig = ty::EarlyBinder::bind(tcx, raw_sig).instantiate(tcx, subst).skip_norm_wip();
        let out = self.cx.norm(sig.output(), env);
        let (cx, io) = (self.cx.needs_cx.borrow().contains(&d), self.cx.needs_io.borrow().contains(&d));
        let mut f = Fx::new_mono(self.cx, id, subst);
        f.ret_ty = out;
        f.ret = if self.cx.fails_of(out).is_some() { Ret::Fails(self.cx.fails_of(out).unwrap().1) } else if self.cx.is_fmt_result(out) { Ret::Fmt } else { Ret::Plain };
        f.mutated = mutated(&f, body);
        let mut ps = vec![];
        let mut later = vec![];
        let mut dg = vec![];
        for (i, (p, t)) in body.params.iter().zip(sig.inputs()).enumerate() {
            let t = self.cx.norm(*t, env);
            if self.cx.kind(t) == K::Phantom { continue; }
            let pr = dyn_param(self.cx, self.cx.param(t, None, env), t, i, &mut dg, (d, i));
            let n = match p.pat.kind {
                PatKind::Binding(m, bid, n, None) => {
                    if dg.last().is_some_and(|g| g.starts_with(&format!("{}: ", pr.ty))) { f.dyn_names.insert(bid, pr.ty.clone()); }
                    let n = f.declare(bid, n.as_str(), pr.ty == "view str");
                    if m.1.is_mut() && pr.mode.is_empty() && !pr.ty.starts_with('(') { later.push(format!("let {n} = {n}")); }
                    n
                }
                PatKind::Wild => f.t("p"),
                _ => { let n = f.t("p"); crate::pat::conds(&mut f, p.pat, &V::place(n.clone())); n }
            };
            ps.push(format!("{}{n}: {}", if pr.mode.is_empty() { String::new() } else { format!("{} ", pr.mode) }, pr.ty));
        }
        let recv = tcx.opt_associated_item(d).is_some_and(|a| a.is_method());
        if cx { ps.insert(recv as usize, "mut cx: rs.Cx".into()); }
        let mut h = format!("fn {mname}{}({})", with_generics(String::new(), &dg), ps.join(", "));
        let (rt, fails) = match self.cx.fails_of(out) { Some((t, e)) => (t, Some(self.cx.ty(e, env))), None => (out, None) };
        if !(rt.is_unit() || rt.is_never() || matches!(f.ret, Ret::Fmt | Ret::Me)) { h.push_str(&format!(" -> {}", self.cx.ret(rt, env))); }
        if io { h.push_str(" needs { std.sys.Host }"); }
        if let Some(e) = fails { h.push_str(&format!(" fails {{ {e} }}")); }
        let gaps = self.cx.gaps.borrow().len();
        let r = catch_unwind(AssertUnwindSafe(|| {
            f.lines.extend(later);
            f.tail(body.value, Dst::Ret);
            f.lines.join("\n")
        }));
        let b = match r {
            Ok(b) => b,
            Err(_) => { self.cx.gaps.borrow_mut().truncate(gaps); let r = self.cx.gap("translator panic", tcx.def_span(d)); format!("rt.todo({})", crate::lit::str_lit(&r)) }
        };
        if b.is_empty() { return format!("{h} {{}}"); }
        let b = if h.contains("-> view ") || h.contains("-> Option<view ") { name_reads(&b) } else { b };
        let b = if h.split_once(") -> ").is_some_and(|x| x.1.contains("view ")) { view_reads(&b) } else { b };
        if !b.contains('\n') && !b.starts_with("let ") && h.len() + b.len() < 110 { format!("{h} {{ {b} }}") } else { format!("{h} {{\n{b}\n}}") }
    }

    /// The type of this trait impl has an inherent method of the same name.
    fn namesake(&self, d: DefId) -> bool { namesake(self.cx, d) }

    /// One function. `head` replaces the name inside trait impls.
    pub fn func(&self, id: LocalDefId, head: Option<&str>, in_impl: bool) -> String {
        if self.cx.by_hand(id.to_def_id()).is_none() && self.cx.fact(id.to_def_id()) == crate::facts::Fact::Pair {
            let a = self.func_in(id, head, in_impl, Some(crate::lend::Half::Take));
            return format!("{a}\n\n{}", self.func_in(id, head, in_impl, Some(crate::lend::Half::Put)));
        }
        let s = self.func_in(id, head, in_impl, None);
        if s.is_empty() || !self.cx.by_handle(id.to_def_id()) { return s; }
        self.cx.by_h.set(true);
        let h = self.func_in(id, head, in_impl, None);
        self.cx.by_h.set(false);
        format!("{s}\n\n{h}")
    }

    fn func_in(&self, id: LocalDefId, head: Option<&str>, in_impl: bool, half: Option<crate::lend::Half>) -> String {
        let tcx = self.cx.tcx;
        let d = id.to_def_id();
        self.set_fn(d);
        if self.cx.by_hand(d).is_some() && !(in_impl && self.namesake(d)) { return String::new(); }
        let fact = self.cx.fact(d);
        // Pasted at every call.
        if matches!(&fact, crate::facts::Fact::Place { pre, .. } if pre.is_empty()) { return String::new(); }
        let env = ty::TypingEnv::non_body_analysis(tcx, d);
        let sig = self.cx.sig(d);
        let out = self.cx.norm(sig.output(), env);
        let body = tcx.hir_body_owned_by(id);
        let (cx, io) = (self.cx.needs_cx.borrow().contains(&d), self.cx.needs_io.borrow().contains(&d));
        self.cx.fns.set(self.cx.fns.get() + 1);
        let mut f = Fx::new(self.cx, id);
        f.ret_ty = out;
        f.ret = if fact == crate::facts::Fact::Me { Ret::Me } else if self.cx.fails_of(out).is_some() { Ret::Fails(self.cx.fails_of(out).unwrap().1) } else if self.cx.is_fmt_result(out) { Ret::Fmt } else { Ret::Plain };
        f.mutated = mutated(&f, body);
        let mut ps = vec![];
        let mut later = vec![];
        let mut dg = vec![];
        let kept = self.cx.kept(d);
        for (i, (p, t)) in body.params.iter().zip(sig.inputs()).enumerate() {
            let t = self.cx.norm(*t, env);
            if kept.get(i) == Some(&true) {
                let n = match crate::lend::simple(p.pat) { Some(b) => { let PatKind::Binding(_, _, n, _) = p.pat.kind else { unreachable!() }; let n = f.declare(b, n.as_str(), false); f.bind(b, V { seq: 3, ..V::place(format!("{n}[0]")) }); n } None => { let n = f.t("p"); crate::pat::conds(&mut f, p.pat, &V { seq: 3, ..V::place(format!("{n}[0]")) }); n } };
                ps.push(format!("mut {n}: {}", self.cx.ty(t, env)));
                continue;
            }
            if i == 0 && self.cx.by_h.get() {
                let ty::Ref(_, u, _) = t.kind() else { unreachable!() };
                let PatKind::Binding(_, bid, _, _) = p.pat.kind else { unreachable!() };
                let a = self.cx.arena_of(u, env);
                f.bind(bid, V::place(format!("cx.{a}.at(me_h)")).viewed());
                ps.push(format!("me_h: rt.Handle<{}>", self.cx.ty(u, env)));
                continue;
            }
            let pr = dyn_param(self.cx, self.cx.param(t, Some(d), env), t, ps.len(), &mut dg, (d, i));
            if self.cx.kind(t) == K::Phantom { continue; }
            let slice = matches!(t.kind(), ty::Ref(_, u, _) if matches!(u.kind(), ty::Slice(_)));
            let n = match p.pat.kind {
                PatKind::Binding(m, bid, n, None) => {
                    if dg.last().is_some_and(|g| g.starts_with(&format!("{}: ", pr.ty))) { f.dyn_names.insert(bid, pr.ty.clone()); }
                    let n = f.declare(bid, n.as_str(), pr.ty == "view str");
                    if m.1.is_mut() && pr.mode.is_empty() && !pr.ty.starts_with('(') { later.push(format!("let {n} = {n}")); }
                    n
                }
                PatKind::Wild => f.t("p"),
                _ => { let n = f.t("p"); crate::pat::conds(&mut f, p.pat, &V::place(n.clone())); n }
            };
            let _ = slice;
            ps.push(format!("{}{n}: {}", if pr.mode.is_empty() { String::new() } else { format!("{} ", pr.mode) }, pr.ty));
        }
        let recv = tcx.opt_associated_item(d).is_some_and(|a| a.is_method());
        if cx { ps.insert(recv as usize, "mut cx: rs.Cx".into()); }
        let (suffix, out) = match half { None => ("", out), Some(h) => { let (put, sfx, o) = half_sig(self.cx, out, h, env); if let Some(p) = put { ps.push(p); } (sfx, o) } };
        f.half_of = half;
        if half == Some(crate::lend::Half::Put) { f.ret = Ret::Plain; }
        let suffix = if self.cx.by_h.get() { "_h" } else { suffix };
        let mut h = format!("fn {}{suffix}{}({})", head.map(|s| s.to_string()).unwrap_or_else(|| self.cx.name(d).1), with_generics(if in_impl { own_generics(self.cx, d) } else { self.cx.generics(d) }, &dg), ps.join(", "));
        let (rt, fails) = match self.cx.fails_of(out) { Some((t, e)) => (t, Some(self.cx.ty(e, env))), None => (out, None) };
        let place = matches!(fact, crate::facts::Fact::Place { .. });
        f.own_ret = self.cx.gives_text(d);
        let own = self.cx.gives_own(d) && half.is_none() && !place;
        if own { f.own_ret = true; h.push_str(&format!(" -> {}", crate::cx::Cx::owned_text(&self.cx.ret(rt, env)))); }
        else if f.own_ret { h.push_str(" -> str"); }
        else if !(rt.is_unit() || rt.is_never() || place || matches!(f.ret, Ret::Fmt | Ret::Me)) { h.push_str(&format!(" -> {}", self.cx.ret(rt, env))); }
        if io { h.push_str(" needs { std.sys.Host }"); }
        if let Some(e) = fails { h.push_str(&format!(" fails {{ {e} }}")); }
        if let Some(c) = f.mode.strip_prefix("stub:") {
            self.cx.stubbed.set(self.cx.stubbed.get() + 1);
            let r = self.cx.gap(format!("check:{c}"), tcx.def_span(d));
            return format!("{h} {{ rt.todo({}) }}", crate::lit::str_lit(&r));
        }
        if let crate::facts::Fact::Place { pre, .. } = &fact {
            let mut b = pre.join("\n");
            for (i, p) in body.params.iter().enumerate() { if let PatKind::Binding(_, _, n, _) = p.pat.kind { b = crate::facts::subst(&b, &format!("__p{i}"), &self.cx.var_name(n.as_str())); } }
            return format!("{h} {{\n{b}\n}}");
        }
        if half == Some(crate::lend::Half::Put) && crate::facts::effects(self.cx, f.tr, body.value) {
            let r = self.cx.gap("mutable result of a function with side effects", tcx.def_span(d));
            return format!("{h} {{ rt.todo({}) }}", crate::lit::str_lit(&r));
        }
        let gaps = self.cx.gaps.borrow().len();
        self.cx.lacks.borrow_mut().clear();
        let r = catch_unwind(AssertUnwindSafe(|| {
            f.lines.extend(later);
            f.tail(body.value, Dst::Ret);
            f.lines.join("\n")
        }));
        let b = match r {
            Ok(b) => b,
            Err(_) => { self.cx.gaps.borrow_mut().truncate(gaps); let r = self.cx.gap("translator panic", tcx.def_span(d)); format!("rt.todo({})", crate::lit::str_lit(&r)) }
        };
        let lacks = std::mem::take(&mut *self.cx.lacks.borrow_mut());
        if !lacks.is_empty() {
            self.cx.gaps.borrow_mut().truncate(gaps);
            let r = self.cx.gap(format!("hand-written module lacks {}", lacks.into_iter().collect::<Vec<_>>().join(", ")), tcx.def_span(d));
            return format!("{h} {{ rt.todo({}) }}", crate::lit::str_lit(&r));
        }
        if b.is_empty() { return format!("{h} {{}}"); }
        let b = if h.contains("-> view ") || h.contains("-> Option<view ") { name_reads(&b) } else { b };
        let b = if h.split_once(") -> ").is_some_and(|x| x.1.contains("view ")) { view_reads(&b) } else { b };
        if !b.contains('\n') && !b.starts_with("let ") && h.len() + b.len() < 110 { format!("{h} {{ {b} }}") } else { format!("{h} {{\n{b}\n}}") }
    }

    fn trait_(&mut self, d: DefId) -> String {
        let tcx = self.cx.tcx;
        let env = ty::TypingEnv::non_body_analysis(tcx, d);
        let mut out = vec![];
        for a in tcx.associated_items(d).in_definition_order() {
            let n = kw(a.name().as_str());
            match a.kind {
                ty::AssocKind::Fn { .. } if crate::expr::is_any(self.cx, a.def_id) => {}
                ty::AssocKind::Fn { .. } => {
                    if a.defaultness(tcx).has_value() { if poly(self.cx, a.def_id) { if !own_generics(self.cx, a.def_id).is_empty() { self.cx.gap("default trait method with type parameters", tcx.def_span(a.def_id)); } else if let Some(l) = a.def_id.as_local() {
                        let me = self.cx.tcx.mk_args_trait(self.cx.tcx.types.self_param, []);
                        if tcx.generics_of(d).own_params.len() == 1 {
                            let cx = self.cx;
                            let was = cx.gaps.borrow().len();
                            let r = catch_unwind(AssertUnwindSafe(|| cx.abs(|| self.mono_item(l, me, &format!("SELF__.{}", crate::cx::cap_ident(&format!("{}{}", kw(a.name().as_str()), cx.poly_suffix(a.def_id))))))));
                            cx.gaps.borrow_mut().truncate(was);
                            if let Ok(s) = r { let (ns, tn) = cx.name(d); cx.defaults.borrow_mut().push((format!("{ns}.{tn}.{}", a.name()), s)); }
                        }
                    } continue; } if let Some(l) = a.def_id.as_local() { out.push(self.func(l, Some(&n), true)); continue; } }
                    if poly(self.cx, a.def_id) { continue; }
                    self.cx.owner.set(Some(a.def_id));
                    let sig = self.cx.sig(a.def_id);
                    let names = tcx.fn_arg_idents(a.def_id);
                    let mut dg = vec![];
                    let kept = self.cx.kept(a.def_id);
                    let mut ps: Vec<String> = sig.inputs().iter().enumerate().map(|(i, t)| { let p = kept_param(self.cx, &kept, i, *t, env, || dyn_param(self.cx, self.cx.param(*t, Some(a.def_id), env), *t, i, &mut dg, (a.def_id, i))); format!("{}{}: {}", if p.mode.is_empty() { String::new() } else { format!("{} ", p.mode) }, names.get(i).copied().flatten().map(|n| self.cx.var_name(n.as_str())).unwrap_or(format!("a{i}")), p.ty) }).collect();
                    if self.cx.needs_cx.borrow().contains(&a.def_id) { ps.insert(a.is_method() as usize, "mut cx: rs.Cx".into()); }
                    let o = self.cx.norm(sig.output(), env);
                    for (sfx, o, ps) in halves(self.cx, a.def_id, o, ps, env) {
                    let (rt, fl) = match self.cx.fails_of(o) { Some((t, e)) => (t, Some(self.cx.ty(e, env))), None => (o, None) };
                    let mut h = format!("fn {n}{sfx}{}({})", with_generics(own_generics(self.cx, a.def_id), &dg), ps.join(", "));
                    if self.cx.gives_own(a.def_id) { h.push_str(&format!(" -> {}", crate::cx::Cx::owned_text(&self.cx.ty(rt, env)))); } else if self.cx.gives_text(a.def_id) { h.push_str(" -> str"); } else if !(rt.is_unit() || self.cx.is_fmt_result(rt)) { h.push_str(&format!(" -> {}", self.cx.ty(rt, env))); }
                    if self.cx.needs_io.borrow().contains(&a.def_id) { h.push_str(" needs { std.sys.Host }"); }
                    if let Some(e) = fl { h.push_str(&format!(" fails {{ {e} }}")); }
                    out.push(h);
                    }
                }
                ty::AssocKind::Const { .. } => {
                    let t = tcx.type_of(a.def_id).instantiate_identity().skip_norm_wip();
                    let rt = const_ret(self.cx.strip_view(self.cx.ty(t, env)));
                    if a.defaultness(tcx).has_value() {
                        if let Some(l) = a.def_id.as_local() {
                            self.set_fn(a.def_id);
                            let v = self.init(l, t);
                            out.push(format!("fn {n}() -> {rt} {{ {v} }}"));
                            continue;
                        }
                    }
                    out.push(format!("fn {n}() -> {rt}"));
                }
                ty::AssocKind::Type { .. } => { self.cx.gap("associated type in a trait", tcx.def_span(a.def_id)); }
            }
        }
        self.dyn_sigs(d);
        format!("trait {}{} {{\n{}\n}}", self.cx.name(d).1, self.cx.generics(d), out.join("\n"))
    }

    /// What a `<Trait>Dyn` enum needs to forward every method.
    fn dyn_sigs(&self, d: DefId) {
        let tcx = self.cx.tcx;
        let env = ty::TypingEnv::non_body_analysis(tcx, d);
        let mut rows = vec![];
        self.cx.abs(|| {
            let q = self.cx.qual(d);
            let (ns, n) = self.cx.name(d);
            if !self.cx.generics(d).is_empty() { return; }
            rows.push(format!("trait\t{q}\t{ns}\t{n}"));
            for a in tcx.associated_items(d).in_definition_order() {
                let n = kw(a.name().as_str());
                if let ty::AssocKind::Const { .. } = a.kind { let t = tcx.type_of(a.def_id).instantiate_identity().skip_norm_wip(); rows.push(format!("sig\t{q}\t{n}\t() -> {}\tnone\t\t", const_ret(self.cx.strip_view(self.cx.ty(t, env))))); }
                let ty::AssocKind::Fn { .. } = a.kind else { continue };
                if crate::expr::is_any(self.cx, a.def_id) { continue; }
                let io = poly(self.cx, a.def_id);
                if !own_generics(self.cx, a.def_id).is_empty() { continue; }
                let (n, target) = if io {
                    let base = self.cx.name(a.def_id).1.rsplit('.').next().unwrap().to_string();
                    let t = crate::cx::cap_ident(&format!("{base}{}", self.cx.poly_suffix(a.def_id)));
                    (base, Some(t))
                } else { (n, None) };
                self.cx.owner.set(Some(a.def_id));
                let sig = self.cx.sig(a.def_id);
                let mut dg = vec![];
                let kept = self.cx.kept(a.def_id);
                let pr: Vec<_> = sig.inputs().iter().enumerate().map(|(i, t)| kept_param(self.cx, &kept, i, *t, env, || dyn_param(self.cx, self.cx.param(*t, Some(a.def_id), env), *t, i, &mut dg, (a.def_id, i)))).collect();
                let me = if !a.is_method() { "none" } else if pr[0].mode.is_empty() { "view" } else { pr[0].mode };
                let mut ps: Vec<String> = pr.iter().enumerate().map(|(i, p)| format!("{}{}: {}", if p.mode.is_empty() { String::new() } else { format!("{} ", p.mode) }, if i == 0 && a.is_method() { "me".into() } else { format!("a{i}") }, p.ty)).collect();
                let mut args: Vec<String> = pr.iter().enumerate().skip(a.is_method() as usize).map(|(i, p)| if p.mode.is_empty() { format!("a{i}") } else { format!("{} a{i}", p.mode) }).collect();
                if self.cx.needs_cx.borrow().contains(&a.def_id) { ps.insert(a.is_method() as usize, "mut cx: rs.Cx".into()); args.insert(0, "mut cx".into()); }
                let o = self.cx.norm(sig.output(), env);
                let extra = |sfx: &str| if sfx == "_put" { let u = crate::lend::mut_out(self.cx, o).unwrap().1; if self.cx.is_copy(u, env) { "a_v" } else { "move a_v" } } else { "" };
                for (sfx, o, ps) in halves(self.cx, a.def_id, o, ps, env) {
                let mut args = args.clone();
                if !extra(sfx).is_empty() { args.push(extra(sfx).into()); }
                let ps: Vec<String> = ps.into_iter().map(|p| p.replace("put_v: ", "a_v: ")).collect();
                let (rt, fl) = match self.cx.fails_of(o) { Some((t, e)) => (t, Some(self.cx.ty(e, env))), None => (o, None) };
                let unit = rt.is_unit() || self.cx.is_fmt_result(rt);
                let mut h = format!("{}({})", with_generics(own_generics(self.cx, a.def_id), &dg), ps.join(", "));
                if self.cx.gives_own(a.def_id) { h.push_str(&format!(" -> {}", crate::cx::Cx::owned_text(&self.cx.ty(rt, env)))); } else if self.cx.gives_text(a.def_id) { h.push_str(" -> str"); } else if !unit { h.push_str(&format!(" -> {}", self.cx.ty(rt, env))); }
                if self.cx.needs_io.borrow().contains(&a.def_id) { h.push_str(" needs { std.sys.Host }"); }
                if let Some(e) = &fl { h.push_str(&format!(" fails {{ {e} }}")); }
                let col = match &target { Some(t) => format!("{n}{sfx}:{t}{sfx}"), None => format!("{n}{sfx}") };
                let ios: Vec<String> = dg.iter().filter_map(|g| g.split_once(": io ")).map(|g| format!("{0}={0}", g.0)).collect();
                rows.push(format!("sig\t{q}\t{col}\t{h}\t{me}\t{}\t{}{}{}\t{}", args.join(", "), if fl.is_some() { "f" } else { "" }, if unit { "u" } else { "" }, if io { "i" } else { "" }, ios.join(";")));
                }
            }
        });
        // Method order is the trait's: number the rows.
        for (i, r) in rows.into_iter().enumerate() { self.cx.dyns.borrow_mut().insert(if let Some(x) = r.strip_prefix("sig\t") { format!("sig{i:03}\t{x}") } else { r }); }
    }

    fn impl_(&mut self, id: LocalDefId, im: &'tcx hir::Impl<'tcx>, ns: &str) {
        let tcx = self.cx.tcx;
        let d = id.to_def_id();
        if let ty::Adt(a, _) = tcx.type_of(d).instantiate_identity().skip_norm_wip().kind() {
            if flags_type(self.cx, a.did()).is_some() && tcx.def_span(d).from_expansion() {
                if im.of_trait.is_some() { return; }
                let all: Vec<LocalDefId> = im.items.iter().map(|i| i.owner_id.def_id).filter(|i| tcx.def_kind(*i) == DefKind::AssocConst).collect();
                if all.is_empty() { return; }
                for i in &all { let s = self.const_(*i, i.to_def_id()); self.push(ns, s); }
                let n = self.cx.name(a.did()).1;
                let bits: Vec<String> = all.iter().map(|i| format!("{}.f0", self.cx.name(i.to_def_id()).1)).collect();
                self.push(ns, format!("fn {n}.all() -> {n} {{ {n} {{ f0: {} }} }}", bits.join(" | ")));
                return;
            }
        }
        let items: Vec<LocalDefId> = im.items.iter().map(|i| i.owner_id.def_id).collect();
        if im.of_trait.is_some() {
            let tr = tcx.impl_trait_ref(d).skip_binder();
            let tn = tcx.item_name(tr.def_id).to_string();
            let auto = tcx.is_automatically_derived(d);
            let st = tr.self_ty();
            let env = ty::TypingEnv::non_body_analysis(tcx, d);
            if matches!(tn.as_str(), "Serialize" | "Deserialize" | "Visitor" | "DeserializeSeed") && im.of_trait.is_some() && it_expanded(tcx, d) { if tn == "Deserialize" || tn == "Serialize" { self.cx.gap(format!("serde derive {tn}"), tcx.def_span(d)); } return; }
            if self.cx.ours(tr.def_id) {
                if self.cx.by_hand(tr.def_id).is_some() { return; }
                if self.cx.absent(tr.def_id) { self.cx.gap(format!("impl of {}, which the hand-written module lacks", self.cx.name(tr.def_id).1), tcx.def_span(d)); return; }
                let mut out = vec![];
                for i in items {
                    let n = kw(tcx.item_name(i.to_def_id()).as_str());
                    if crate::expr::is_any(self.cx, i.to_def_id()) { continue; }
                    match tcx.def_kind(i) {
                        DefKind::AssocFn if tcx.trait_item_of(i.to_def_id()).is_some_and(|t| poly(self.cx, t)) => {
                            // Traits cannot have such methods: it stays a plain companion function.
                            let s = self.func(i, None, false);
                            self.push(ns, s);
                        }
                        DefKind::AssocFn => out.push(self.func(i, Some(&n), true)),
                        DefKind::AssocConst => { self.set_fn(i.to_def_id()); let t = tcx.type_of(i.to_def_id()).instantiate_identity().skip_norm_wip(); let v = self.init(i, t); out.push(format!("fn {n}() -> {} {{ {v} }}", const_ret(self.cx.strip_view(self.cx.ty(t, env))))); }
                        _ => { self.cx.gap("associated type in an impl", tcx.def_span(i)); }
                    }
                }
                // Defaults the trait cannot hold are written out for this type.
                let args = tcx.erase_and_anonymize_regions(tr.args);
                if let ty::Adt(sa, _) = st.kind() { if self.cx.ours(sa.did()) && self.cx.generics(d).is_empty() && !args.iter().any(|a| a.as_type().is_some_and(|t| t.walk().any(|x| matches!(x.as_type().map(|t| t.kind()), Some(ty::Param(_)))))) {
                    for a in tcx.associated_items(tr.def_id).in_definition_order() {
                        if !matches!(a.kind, ty::AssocKind::Fn { .. }) || !a.defaultness(tcx).has_value() || crate::expr::is_any(self.cx, a.def_id) || !poly(self.cx, a.def_id) || !own_generics(self.cx, a.def_id).is_empty() { continue; }
                        if tcx.associated_items(d).in_definition_order().any(|i| i.name() == a.name()) { continue; }
                        let (sns, sn) = self.cx.name(sa.did());
                        let n = crate::cx::cap_ident(&format!("{}{}", kw(a.name().as_str()), self.cx.poly_suffix(a.def_id)));
                        match a.def_id.as_local() {
                            Some(l) => self.cx.mono_queue.borrow_mut().push((l, args, format!("{sns}|{sn}.{n}"))),
                            None if self.cx.adopted.contains_key(&self.cx.raw_name(tr.def_id).0) => {}
                            None if self.cx.their_defaults.contains_key(&{ let (a1, a2) = self.cx.name(tr.def_id); format!("{a1}.{a2}.{}", a.name()) }) => {
                                let (a1, a2) = self.cx.name(tr.def_id);
                                let s = self.cx.their_defaults[&format!("{a1}.{a2}.{}", a.name())].clone();
                                let s = whole_word(&s.replace("SELF__", &sn), "Self", &sn);
                                self.push(&sns, s);
                            }
                            None => { self.cx.gap("default method of another crate's trait", tcx.def_span(d)); }
                        }
                    }
                } }
                let g = self.cx.generics(d);
                if matches!(st.peel_refs().kind(), ty::Param(_)) { self.cx.gap("blanket impl of our trait", tcx.def_span(d)); return; }
                let st_blood = self.cx.ty(st, env).replace("view ", "");
                let st_abs = self.cx.abs(|| self.cx.ty(st, env)).replace("view ", "");
                if st_blood.starts_with(['[', '(', '&']) || st_blood.contains("fn(") || st_blood == "rt.Opaque" {
                    self.cx.gap(format!("impl of our trait for non-named type {st_blood}"), tcx.def_span(d));
                    return;
                }
                let has_lt = tcx.generics_of(d).own_params.iter().any(|p| matches!(p.kind, ty::GenericParamDefKind::Lifetime))
                    || matches!(st.kind(), ty::Adt(a, _) if tcx.generics_of(a.did()).own_params.iter().any(|p| matches!(p.kind, ty::GenericParamDefKind::Lifetime)));
                if g.is_empty() && !has_lt { self.cx.dyns.borrow_mut().insert(self.cx.abs(|| format!("impl\t{}\t{}\t{st_abs}", self.cx.qual(tr.def_id), self.cx.dyn_variant(st, env)))); }
                // `String`/`&str`, `u128`/`u64`, and distinct std iterators mapping to `rs.Iter` share one Blood impl.
                let tr_abs = self.cx.abs(|| self.cx.qual(tr.def_id));
                let st_head = st_abs.split('<').next().unwrap_or(&st_abs);
                if !self.impls.insert(format!("{tr_abs} for {st_head}")) { return; }
                let s = format!("impl{g} {} for {} {{\n{}\n}}", self.cx.trait_text(tr, env), st_blood, out.join("\n"));
                self.push(ns, s);
                return;
            }
            match tn.as_str() {
                "Clone" | "Copy" | "StructuralPartialEq" | "Eq" | "Send" | "Sync" | "Error" | "Debug" | "Freeze" | "UnwindSafe" => { if tn == "Debug" && !auto { self.cx.gap("hand-written Debug becomes derived Show", tcx.def_span(d)); } return; }
                "PartialEq" | "PartialOrd" | "Ord" | "Hash" if auto => return,
                "Default" if auto && !matches!(st.kind(), ty::Adt(a, _) if a.is_enum() || self.cx.ours(a.did()) && self.bare(a.did(), false)) => return,
                "PartialOrd" => { if tcx.get_diagnostic_item(rustc_span::sym::Ord).is_some_and(|o| tcx.all_impls(o).any(|i| tcx.impl_trait_ref(i).skip_binder().self_ty() == st)) { return; } self.cx.gap("hand-written PartialOrd without Ord", tcx.def_span(d)); return; }
                "Hash" => { self.cx.gap("hand-written Hash", tcx.def_span(d)); return; }
                "Default" if items.iter().any(|i| self.cx.needs_cx.borrow().contains(&i.to_def_id()) || self.cx.needs_io.borrow().contains(&i.to_def_id())) => {}
                "PartialEq" | "Ord" | "Default" => {
                    if tn == "PartialEq" && tr.args.types().nth(1).unwrap() != st { } else {
                        let st_blood = self.cx.ty(st, env).replace("view ", "");
                        let st_abs = self.cx.abs(|| self.cx.ty(st, env)).replace("view ", "");
                        if st_blood.starts_with(['[', '(', '&']) || st_blood.contains("fn(") || st_blood == "rt.Opaque" || st.is_ref() {
                            return;
                        }
                        let bt = match tn.as_str() { "PartialEq" => "Eq", x => x }.to_string();
                        let st_head = st_abs.split('<').next().unwrap_or(&st_abs);
                        if !self.impls.insert(format!("{bt} for {st_head}")) { return; }
                        let mut out = vec![];
                        for i in items { let n = tcx.item_name(i.to_def_id()).to_string(); if matches!(n.as_str(), "eq" | "cmp" | "default") { out.push(self.func(i, Some(&n), true)); } }
                        if tn == "Ord" { out.push(format!("fn unordered(v: {}) -> bool {{ false }}", st_blood)); }
                        let s = format!("impl{} {bt} for {} {{\n{}\n}}", self.cx.generics(d), st_blood, out.join("\n"));
                        self.push(ns, s);
                        return;
                    }
                }
                _ => {}
            }
            let own = match st.peel_refs().kind() { ty::Adt(a, _) if self.cx.ours(a.did()) => self.cx.name(a.did()).0, _ => ns.to_string() };
            *self.cx.cur_ns.borrow_mut() = own.clone();
            for i in &items { if tcx.def_kind(*i) == DefKind::AssocFn { let s = self.func(*i, None, false); self.push(&own, s); } }
            if tn == "Display" {
                if let ty::Adt(a, _) = st.kind() {
                    if self.text_done.insert(a.did()) {
                        let n = self.cx.name(a.did()).1;
                        let g = self.cx.generics(d);
                        let ts = self.cx.ty(st, env);
                        let need_cx = items.iter().any(|i| self.cx.needs_cx.borrow().contains(&i.to_def_id()));
                        let need_io = items.iter().any(|i| self.cx.needs_io.borrow().contains(&i.to_def_id()));
                        let cx_p = if need_cx { ", mut cx: rs.Cx" } else { "" };
                        let cx_a = if need_cx { "mut cx, " } else { "" };
                        let eff = if need_io { " needs { std.sys.Host }" } else { "" };
                        self.push(&own, format!("fn {n}.to_text{g}(me: {ts}{cx_p}) -> str{eff} {{\nlet s = \"\"\nme.fmt({cx_a}mut s)\ns\n}}"));
                    }
                }
            }
            return;
        }
        let own = match tcx.type_of(d).instantiate_identity().skip_norm_wip().peel_refs().kind() { ty::Adt(a, _) if self.cx.ours(a.did()) => self.cx.name(a.did()).0, _ => ns.to_string() };
        *self.cx.cur_ns.borrow_mut() = own.clone();
        for i in items {
            let s = match tcx.def_kind(i) { DefKind::AssocFn => self.func(i, None, false), DefKind::AssocConst => self.const_(i, i.to_def_id()), _ => continue };
            self.push(&own, s);
        }
    }
}

/// Suffix, result and extra parameter of one half of a `&mut` result.
fn half_sig<'tcx>(cx: &Cx<'tcx>, out: Ty<'tcx>, h: crate::lend::Half, env: ty::TypingEnv<'tcx>) -> (Option<String>, &'static str, Ty<'tcx>) {
    let (k, u) = crate::lend::mut_out(cx, out).unwrap();
    if h == crate::lend::Half::Put { return (Some(format!("{}put_v: {}", if cx.is_copy(u, env) { "" } else { "move " }, cx.ty(u, env))), "_put", cx.tcx.types.unit); }
    let ty::Adt(a, args) = out.kind() else { return (None, "_take", u) };
    let _ = k;
    let mut v: Vec<ty::GenericArg<'tcx>> = args.iter().collect();
    v[0] = u.into();
    (None, "_take", Ty::new_adt(cx.tcx, a, cx.tcx.mk_args(&v)))
}

fn halves<'tcx>(cx: &Cx<'tcx>, d: DefId, out: Ty<'tcx>, ps: Vec<String>, env: ty::TypingEnv<'tcx>) -> Vec<(&'static str, Ty<'tcx>, Vec<String>)> {
    if cx.fact(d) != crate::facts::Fact::Pair { return vec![("", out, ps)]; }
    [crate::lend::Half::Take, crate::lend::Half::Put].into_iter().map(|h| { let (p, s, o) = half_sig(cx, out, h, env); let mut ps = ps.clone(); ps.extend(p); (s, o, ps) }).collect()
}

/// `mut x: [T]` for a borrow the callee keeps.
fn kept_param<'tcx>(cx: &Cx<'tcx>, kept: &[bool], i: usize, t: Ty<'tcx>, env: ty::TypingEnv<'tcx>, or: impl FnOnce() -> crate::types::Param) -> crate::types::Param {
    if kept.get(i) == Some(&true) { crate::types::Param { mode: "mut", ty: cx.ty(t, env) } } else { or() }
}

/// The integer behind a `bitflags!` type.
fn flags_type<'tcx>(cx: &Cx<'tcx>, d: DefId) -> Option<Ty<'tcx>> {
    let a = cx.tcx.adt_def(d);
    if !a.is_struct() { return None; }
    let f = a.non_enum_variant().fields.iter().next()?;
    let t = cx.tcx.type_of(f.did).instantiate_identity().skip_norm_wip();
    let t = cx.norm(t, ty::TypingEnv::fully_monomorphized());
    let ty::Adt(i, _) = t.kind() else { return None };
    if cx.tcx.item_name(i.did()).as_str() != "InternalBitFlags" && !cx.tcx.item_name(i.did()).as_str().contains("InternalBitFlags") { return None; }
    let g = i.non_enum_variant().fields.iter().next()?;
    Some(cx.tcx.type_of(g.did).instantiate_identity().skip_norm_wip())
}

/// `&dyn Trait` parameters are generic ones: any implementing type fits, `<Trait>Dyn` included.
fn dyn_param<'tcx>(cx: &Cx<'tcx>, p: crate::types::Param, t: Ty<'tcx>, i: usize, dg: &mut Vec<String>, of: (DefId, usize)) -> crate::types::Param {
    let ty::Ref(_, u, _) = t.kind() else { return p };
    let Some(d) = cx.dyn_trait(u) else { return p };
    let ty::Dynamic(preds, _) = u.kind() else { return p };
    if cx.generics(d).is_empty() && cx.keeps_dyn(of.0, of.1) { return p; }
    let ts: Vec<String> = preds.principal().map(|x| x.skip_binder().args.types().map(|t| cx.ty(t, ty::TypingEnv::fully_monomorphized())).collect()).unwrap_or_default();
    dg.push(format!("D{i}: {}{}{}", if cx.inst(of.0, 1000 + of.1) { "io " } else { "" }, cx.qual(d), if ts.is_empty() { String::new() } else { format!("<{}>", ts.join(", ")) }));
    crate::types::Param { mode: p.mode, ty: format!("D{i}") }
}

/// A trait method with type parameters of its own or doing I/O, which Blood traits cannot have.
pub fn poly(cx: &Cx<'_>, d: DefId) -> bool {
    if !own_generics(cx, d).is_empty() || cx.needs_io.borrow().contains(&d) { return true; }
    cx.sig(d).inputs().iter().any(|t| matches!(t.kind(), ty::Ref(_, u, _) if cx.dyn_trait(u).is_some()))
}

/// An associated constant is a function, which cannot answer a slice of its own.
fn const_ret(s: String) -> String { if s.starts_with('[') && s.ends_with(']') && !s.contains("; ") { format!("Vec<{}>", &s[1..s.len() - 1]) } else { s } }

fn with_generics(g: String, dg: &[String]) -> String {
    if dg.is_empty() { return g; }
    if g.is_empty() { format!("<{}>", dg.join(", ")) } else { format!("{}, {}>", &g[..g.len() - 1], dg.join(", ")) }
}

fn it_expanded(tcx: ty::TyCtxt<'_>, d: DefId) -> bool { tcx.def_span(d).from_expansion() }

fn is_tls_part(cx: &Cx<'_>, d: DefId) -> bool {
    let mut p = cx.tcx.opt_parent(d);
    while let Some(q) = p { if matches!(cx.tcx.def_kind(q), DefKind::Const) && is_thread_local(cx, q) { return true; } p = cx.tcx.opt_parent(q); }
    false
}

fn from_bitflags(cx: &Cx<'_>, s: rustc_span::Span) -> bool { let mut s = s; while s.from_expansion() { let x = s.ctxt().outer_expn_data(); if x.macro_def_id.is_some_and(|d| cx.crate_ns(d.krate) == "bitflags") { return true; } s = x.call_site; } false }

/// Parameters of the item itself, without its impl's.
pub fn own_generics(cx: &Cx<'_>, d: DefId) -> String {
    let all = cx.generics(d);
    let Some(p) = cx.tcx.generics_of(d).parent else { return all };
    let up = cx.generics(p);
    if up.is_empty() { return all; }
    let n = up[1..up.len() - 1].split(", ").count();
    let rest: Vec<&str> = if all.is_empty() { vec![] } else { all[1..all.len() - 1].split(", ").skip(n).collect() };
    if rest.is_empty() { String::new() } else { format!("<{}>", rest.join(", ")) }
}

/// `&[T]` constants are arrays: a slice cannot be a constant's own storage.
fn array_type(v: &str, ts: &str) -> String {
    if !v.starts_with('[') { return ts.to_string(); }
    let inner = &v[1..v.len() - 1];
    let (mut d, mut n, mut any, mut q) = (0, 0, false, false);
    let b: Vec<char> = inner.chars().collect();
    let mut i = 0;
    while i < b.len() {
        match b[i] {
            '\\' if q => i += 1,
            '"' => { q = !q; any = true; }
            '\'' if !q => { any = true; if b.get(i + 1) == Some(&'\\') { i += 3 } else { i += 2 } }
            '[' | '(' | '{' if !q => d += 1, ']' | ')' | '}' if !q => d -= 1,
            ',' if !q && d == 0 => n += 1,
            c if !c.is_whitespace() => any = true,
            _ => {}
        }
        i += 1;
    }
    if any { n += 1; }
    // A list inside a row is the table's own.
    let (mut el, mut from) = (ts[1..ts.len() - 1].to_string(), 0);
    while let Some(i) = el[from..].find('[').map(|i| i + from) {
        let mut d = 0;
        let Some(j) = el[i..].char_indices().find(|(_, c)| { if *c == '[' { d += 1 } else if *c == ']' { d -= 1 } d == 0 }).map(|x| x.0 + i) else { break };
        if !el[i..j].contains("; ") { el = format!("{}Vec<{}>{}", &el[..i], &el[i + 1..j], &el[j + 1..]); }
        from = i + 1;
    }
    format!("[{el}; {n}]")
}

/// Bindings that borrow mutably and are used.
pub fn mutated<'tcx>(f: &Fx<'_, 'tcx>, body: &'tcx hir::Body<'tcx>) -> HashSet<hir::HirId> {
    struct S<'b, 'a, 'tcx> { f: &'b Fx<'a, 'tcx>, out: HashSet<hir::HirId> }
    impl<'tcx> hir::intravisit::Visitor<'tcx> for S<'_, '_, 'tcx> {
        type NestedFilter = rustc_middle::hir::nested_filter::OnlyBodies;
        fn maybe_tcx(&mut self) -> ty::TyCtxt<'tcx> { self.f.cx.tcx }
        fn visit_path(&mut self, p: &hir::Path<'tcx>, _: hir::HirId) { if let Res::Local(id) = p.res { if self.f.tr.node_type_opt(id).is_some_and(|t| t.ref_mutability().is_some_and(|m| m.is_mut())) { self.out.insert(id); } } }
    }
    let mut s = S { f, out: HashSet::new() };
    hir::intravisit::Visitor::visit_expr(&mut s, body.value);
    s.out
}

pub fn crate_name(cx: &Cx<'_>) -> String { cx.crate_ns(LOCAL_CRATE) }

/// `s` with every whole word `w` replaced.
fn whole_word(s: &str, w: &str, by: &str) -> String {
    let mut o = String::new();
    let mut last = ' ';
    let mut i = 0;
    while i < s.len() {
        let c = s[i..].chars().next().unwrap();
        if s[i..].starts_with(w) && !(last.is_alphanumeric() || last == '_') && !s[i + w.len()..].starts_with(|c: char| c.is_alphanumeric() || c == '_') { o.push_str(by); i += w.len(); last = '_'; continue; }
        o.push(c); last = c; i += c.len_utf8();
    }
    o
}
