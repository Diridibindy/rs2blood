//! Rust types to Blood types.
use crate::cx::{kw, Cx};
use rustc_middle::ty::{self, Ty, TypeVisitableExt};
use rustc_span::def_id::DefId;

/// What a std type means to the translator.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum K { Str, Vec, Slice, Array, Deque, Map, Set, BMap, BSet, Heap, Opt, Res, Box, Rc, Weak, Cell, Lock, Guard, Once, Atomic, Iter, Phantom, Ordering, Range, IoError, AnyError, Args, Fmtr, Nanos, Other }

pub struct Param { pub mode: &'static str, pub ty: String }

impl<'tcx> Cx<'tcx> {
    pub fn norm(&self, t: Ty<'tcx>, env: ty::TypingEnv<'tcx>) -> Ty<'tcx> {
        let t = self.tcx.erase_and_anonymize_regions(self.unbind(t));
        if !t.has_aliases() { return t; }
        self.tcx.try_normalize_erasing_regions(env, ty::Unnormalized::new_wip(t)).unwrap_or(t)
    }

    /// A higher-ranked type with its bound lifetimes erased.
    pub fn unbind(&self, t: Ty<'tcx>) -> Ty<'tcx> {
        if !t.has_escaping_bound_vars() { return t; }
        struct D<'tcx>(rustc_middle::ty::TyCtxt<'tcx>);
        impl<'tcx> ty::BoundVarReplacerDelegate<rustc_middle::ty::TyCtxt<'tcx>> for D<'tcx> {
            fn replace_region(&mut self, _: ty::BoundRegion<'tcx>) -> ty::Region<'tcx> { self.0.lifetimes.re_erased }
            fn replace_ty(&mut self, _: ty::BoundTy<'tcx>) -> Ty<'tcx> { self.0.types.unit }
            fn replace_const(&mut self, _: ty::BoundConst<'tcx>) -> ty::Const<'tcx> { unreachable!() }
        }
        self.tcx.replace_escaping_bound_vars_uncached(t, D(self.tcx))
    }

    pub fn sig(&self, d: DefId) -> ty::FnSig<'tcx> {
        let mut s = self.tcx.instantiate_bound_regions_with_erased(self.tcx.fn_sig(d).instantiate_identity().skip_norm_wip());
        let at = if d.is_local() { self.lent_mut.borrow().get(&d).cloned().unwrap_or_default() } else if self.known_mut.is_empty() || !self.ours(d) { vec![] } else { let (ns, n) = self.raw_name(d); (0..s.inputs().len()).filter(|i| self.known_mut.contains(&format!("{ns}.{n}#{i}"))).collect() };
        if at.is_empty() { return s; }
        let mut v = s.inputs_and_output.to_vec();
        for i in at { if let ty::Ref(r, u, m) = v[i].kind() { if !m.is_mut() { v[i] = Ty::new_mut_ref(self.tcx, r, u); } } }
        s.inputs_and_output = self.tcx.mk_type_list(&v);
        s
    }

    pub fn clauses(&self, d: DefId) -> Vec<ty::Clause<'tcx>> {
        self.tcx.clauses_of(d).instantiate_identity(self.tcx).clauses.into_iter().map(|c| c.skip_norm_wip()).collect()
    }

    pub fn kind(&self, t: Ty<'tcx>) -> K {
        match t.kind() {
            ty::Param(_) if self.owner.get().is_some_and(|d| matches!(self.conv_bound(t, d), Some(("iter", _)))) => K::Vec,
            ty::Str => K::Str,
            ty::Slice(_) => K::Slice,
            ty::Array(..) => K::Array,
            ty::Adt(a, args) => {
                if self.ours(a.did()) { return K::Other; }
                let n = self.tcx.item_name(a.did());
                match n.as_str() {
                    "String" | "Path" | "PathBuf" | "OsStr" | "OsString" => K::Str,
                    "ParseIntError" | "ParseFloatError" | "ParseBoolError" | "ParseCharError" | "Utf8Error" | "FromUtf8Error" | "TryFromIntError" | "StripPrefixError" | "VarError" | "ToLowercase" | "ToUppercase" => if n.as_str().starts_with("To") { K::Iter } else { K::Str },
                    "Display" if self.raw_path(a.did()).contains("path") => K::Str,
                    "Cow" => self.kind(args.types().nth(0).unwrap()),
                    "Vec" => K::Vec,
                    "VecDeque" => K::Deque,
                    "HashMap" | "IndexMap" => K::Map,
                    "HashSet" | "IndexSet" => K::Set,
                    "BTreeMap" => K::BMap,
                    "BTreeSet" => K::BSet,
                    "BinaryHeap" => K::Heap,
                    "Option" => K::Opt,
                    "Result" => K::Res,
                    "Box" => match self.kind(args.types().nth(0).unwrap()) { K::Str => K::Str, K::Slice => K::Vec, _ => K::Box },
                    "Rc" | "Arc" => match self.kind(args.types().nth(0).unwrap()) { K::Str => K::Str, K::Slice => K::Vec, _ => K::Rc },
                    "Weak" => K::Weak,
                    "RefCell" | "Cell" => K::Cell,
                    "Mutex" | "RwLock" => K::Lock,
                    "Ref" | "RefMut" | "MutexGuard" | "RwLockReadGuard" | "RwLockWriteGuard" => K::Guard,
                    "OnceLock" | "LazyLock" | "OnceCell" | "LazyCell" => K::Once,
                    "PhantomData" => K::Phantom,
                    // Moments and spans are plain i64 nanoseconds.
                    "SystemTime" | "Instant" | "Duration" | "SystemTimeError" | "Timestamp" => K::Nanos,
                    "Ordering" if self.crate_ns(a.did().krate) == "core" && self.raw_path(a.did()).contains("cmp") => K::Ordering,
                    "Range" | "RangeInclusive" | "RangeFrom" | "RangeTo" | "RangeFull" | "RangeToInclusive" => K::Range,
                    "Arguments" => K::Args,
                    "Formatter" => K::Fmtr,
                    s if s.starts_with("Atomic") => K::Atomic,
                    "Error" if self.raw_path(a.did()).contains("::io::") => K::IoError,
                    "Error" if self.tcx.crate_name(a.did().krate).as_str() == "anyhow" => K::AnyError,
                    _ if self.iter_item(t).is_some() => K::Iter,
                    _ => K::Other,
                }
            }
            ty::Alias(..) if self.iter_item(t).is_some() => K::Iter,
            _ => K::Other,
        }
    }

    /// `T` for a type that implements `Iterator<Item = T>` outside our crates.
    /// The text of a function type.
    fn fn_text(&self, t: Ty<'tcx>, env: ty::TypingEnv<'tcx>) -> Option<String> {
        let (i, o) = self.fn_bound(t, rustc_span::def_id::CRATE_DEF_ID.to_def_id())?;
        Some(if self.setter(t) { format!("fn({}, {}) -> ()", self.closure_args(&i, env), self.ty(o.peel_refs(), env)) } else { format!("fn({}) -> {}", self.closure_args(&i, env), self.ret(o, env)) })
    }

    /// Function values cannot be kept, so a function type that a value has (`fn(..)`, or `dyn Fn` in a box or `Rc`)
    /// is an enum over the functions that become one: its name and the function type.
    pub fn stored_fn(&self, t: Ty<'tcx>, env: ty::TypingEnv<'tcx>) -> Option<(String, String)> {
        struct DepthGuard<'a>(&'a std::cell::Cell<u8>, u8);
        impl Drop for DepthGuard<'_> { fn drop(&mut self) { self.0.set(self.1); } }
        let d = self.ty_depth.get();
        if d > 12 { return None; }
        self.ty_depth.set(d + 1);
        let _g = DepthGuard(&self.ty_depth, d);
        match t.kind() { ty::FnPtr(..) => {} ty::Dynamic(p, _) if p.principal_def_id().is_some_and(|d| !self.ours(d)) && !is_writer(self, t) => {} _ => return None }
        if t.has_param() { return None; }
        let s = self.abs(|| self.fn_text(t, env))?;
        if s.contains("rt.Opaque") || self.lift.first().is_some_and(|l| l.1 == s) { return None; }
        let mut n = String::from("F");
        for w in s.split(|c: char| !c.is_alphanumeric() && c != '_' && c != '.').filter(|w| !w.is_empty() && *w != "fn" && *w != "mut" && *w != "view") { let l = w.rsplit('.').next().unwrap(); n.extend(l.chars().next().map(|c| c.to_ascii_uppercase())); n.push_str(&l[1..].replace('_', "")); }
        n.truncate(40);
        let h = s.bytes().fold(0xcbf29ce484222325u64, |h, b| (h ^ b as u64).wrapping_mul(0x100000001b3));
        let n = format!("fns.{n}{:04x}", h & 0xffff);
        self.stored.borrow_mut().insert(n.clone(), s.clone());
        Some((n, s))
    }

    /// The function type behind a value one can call: `fn(..)`, `Box<dyn Fn(..)>` or `Rc<dyn Fn(..)>`.
    pub fn callable(&self, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
        let t = t.peel_refs();
        match t.kind() { ty::FnPtr(..) => Some(t), ty::Adt(_, a) if matches!(self.kind(t), K::Box | K::Rc | K::Guard) => { let u = self.shared_ty(a.types().next()?); if matches!(u.kind(), ty::Dynamic(..)) { Some(u) } else { self.callable(u) } } _ => None }
    }

    /// `fn(&mut S) -> &mut f32`.
    pub fn setter(&self, t: Ty<'tcx>) -> bool {
        matches!(t.kind(), ty::FnPtr(s, _) if matches!(s.skip_binder().output().kind(), ty::Ref(_, u, m) if m.is_mut() && u.is_numeric()))
    }

    pub fn iter_item(&self, t: Ty<'tcx>) -> Option<Ty<'tcx>> {
        let tcx = self.tcx;
        let it = tcx.get_diagnostic_item(rustc_span::sym::Iterator)?;
        // `impl Iterator<Item = T>` in a result.
        if let ty::Alias(_, ty::AliasTy { kind: ty::Opaque { def_id }, args, .. }) = t.kind() {
            for c in tcx.explicit_item_bounds(def_id).iter_instantiated_copied(tcx, args).map(|x| x.skip_norm_wip()) {
                if let ty::ClauseKind::Projection(p) = c.0.kind().skip_binder() { if tcx.opt_item_name(p.def_id()).is_some_and(|n| n.as_str() == "Item") { return p.term.as_type().map(|t| tcx.erase_and_anonymize_regions(self.unbind(t))); } }
            }
            return None;
        }
        let t = tcx.erase_and_anonymize_regions(t);
        if t.has_escaping_bound_vars() || t.has_non_region_infer() || t.walk().any(|a| matches!(a.kind(), ty::GenericArgKind::Const(c) if c.has_param() || c.has_escaping_bound_vars())) { return None; }
        if t.has_param() && !matches!(t.kind(), ty::Adt(..) | ty::Alias(..)) { return None; }
        let env = if t.has_param() {
            ty::TypingEnv::non_body_analysis(tcx, self.owner.get()?)
        } else {
            ty::TypingEnv::fully_monomorphized()
        };
        if let ty::Adt(a, _) = t.kind() { if self.ours(a.did()) { return None; } }
        match t.kind() {
            ty::Adt(a, _) => if !tcx.all_impls(it).any(|i| matches!(tcx.impl_trait_ref(i).skip_binder().self_ty().kind(), ty::Adt(b, _) if a == b)) { return None; },
            _ => return None,
        }
        let item = tcx.associated_items(it).in_definition_order().next()?.def_id;
        // An `impl Iterator` of another crate that the body kept opaque is known here.
        let t = { use rustc_middle::ty::TypeFoldable; t.fold_with(&mut ty::BottomUpFolder { tcx, ty_op: |x: Ty<'tcx>| if let ty::Alias(_, a) = x.kind() { Ty::new_alias(tcx, ty::IsRigid::No, a) } else { x }, lt_op: |x| x, ct_op: |x| x }) };
        let p = Ty::new_projection(tcx, ty::IsRigid::No, item, [t]);
        let n = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| tcx.try_normalize_erasing_regions(env, ty::Unnormalized::new_wip(p)).ok())).ok()??;
        (!matches!(n.kind(), ty::Alias(..))).then_some(n)
    }

    /// `(args, output)` when a type parameter is bounded by `Fn*`.
    pub fn fn_bound(&self, t: Ty<'tcx>, owner: DefId) -> Option<(Vec<Ty<'tcx>>, Ty<'tcx>)> {
        let tcx = self.tcx;
        match t.kind() {
            ty::Param(_) => {
                let (mut a, mut o) = (None, None);
                for c in self.clauses(owner) {
                    match c.kind().skip_binder() {
                        ty::ClauseKind::Trait(p) if p.self_ty() == t && tcx.fn_trait_kind_from_def_id(p.def_id()).is_some() => {
                            if let ty::Tuple(ts) = p.trait_ref.args.types().nth(1).unwrap().kind() { a = Some(ts.to_vec()); }
                        }
                        ty::ClauseKind::Projection(p) if p.self_ty() == t && a.is_some() | tcx.lang_items().fn_once_output().is_some_and(|d| d == p.def_id()) => o = p.term.as_type(),
                        _ => {}
                    }
                }
                Some((a?, o.unwrap_or(tcx.types.unit)))
            }
            ty::Dynamic(preds, _) => {
                let tr = preds.principal()?.skip_binder();
                tcx.fn_trait_kind_from_def_id(tr.def_id)?;
                let ty::Tuple(ts) = tr.args.types().nth(0).unwrap().kind() else { return None };
                let out = preds.projection_bounds().next().and_then(|p| p.skip_binder().term.as_type());
                Some((ts.to_vec(), out.unwrap_or(tcx.types.unit)))
            }
            ty::FnPtr(sig, _) => { let s = sig.skip_binder(); Some((s.inputs().to_vec(), s.output())) }
            ty::FnDef(d, _) => { let s = self.sig(d); Some((s.inputs().to_vec(), s.output())) }
            _ => None,
        }
    }

    /// `impl AsRef<str>`, `impl Into<String>`, `S: AsRef<Path>`: the type the bound names.
    pub fn conv_bound(&self, t: Ty<'tcx>, owner: DefId) -> Option<(&'static str, Ty<'tcx>)> {
        if !matches!(t.kind(), ty::Param(_)) { return None; }
        let tcx = self.tcx;
        let cyclic = |c: Ty<'tcx>| c == t || c.walk().any(|a| a.as_type() == Some(t));
        for c in self.clauses(owner) {
            if let ty::ClauseKind::Trait(p) = c.kind().skip_binder() {
                if p.self_ty() != t { continue; }
                let mode = match tcx.item_name(p.def_id()).as_str() {
                    "AsRef" | "Borrow" => "",
                    "Into" => "move",
                    _ => continue,
                };
                if let Some(target) = p.trait_ref.args.types().nth(1) {
                    if !cyclic(target) { return Some((mode, target)); }
                }
            }
            if let ty::ClauseKind::Projection(p) = c.kind().skip_binder() {
                if p.self_ty() == t && tcx.opt_item_name(p.def_id()).is_some_and(|n| n.as_str() == "Item") {
                    let i = p.term.as_type()?;
                    if !cyclic(i) { return Some(("iter", i)); }
                }
            }
        }
        None
    }

    /// The error type when `Result<T, E>` becomes `-> T fails { E }`.
    pub fn fails_of(&self, ret: Ty<'tcx>) -> Option<(Ty<'tcx>, Ty<'tcx>)> {
        if let ty::Adt(a, args) = ret.kind() {
            if self.kind(ret) == K::Res && a.is_enum() {
                let (t, e) = (args.types().nth(0).unwrap(), args.types().nth(1).unwrap());
                if let ty::Adt(ea, ea_args) = e.kind() { if ea_args.types().next().is_none() && (self.ours(ea.did()) || self.kind(e) == K::IoError) { return Some((t, e)); } }
            }
        }
        None
    }

    /// `fmt::Result` carries nothing: writing into a `str` cannot fail.
    pub fn is_fmt_result(&self, t: Ty<'tcx>) -> bool {
        matches!(t.kind(), ty::Adt(_, args) if self.kind(t) == K::Res && matches!(args.types().nth(1).unwrap().kind(), ty::Adt(e, _) if self.raw_path(e.did()) == "core::fmt::Error"))
    }

    /// A type inside a container: borrowed text is stored as its own (mostly inline) copy, because
    /// Blood cannot keep `view str` of another container's element.
    pub fn elem(&self, t: Ty<'tcx>, env: ty::TypingEnv<'tcx>) -> String {
        if let ty::Ref(r, u, m) = t.kind() {
            if r.is_static() && !m.is_mut() && matches!(u.kind(), ty::Adt(..)) { return self.strip_view(self.ty(u, env)); }
        }
        let s = self.ty(t, env);
        if s == "view str" { "str".into() } else { s }
    }

    /// The general spelling: fields, locals, type arguments, results.
    pub fn ty(&self, t: Ty<'tcx>, env: ty::TypingEnv<'tcx>) -> String {
        struct DepthGuard<'a>(&'a std::cell::Cell<u8>, u8);
        impl Drop for DepthGuard<'_> { fn drop(&mut self) { self.0.set(self.1); } }
        let d = self.ty_depth.get();
        if d > 16 { return "rt.Opaque".into(); }
        self.ty_depth.set(d + 1);
        let _g = DepthGuard(&self.ty_depth, d);
        self.ty_inner(t, env)
    }

    fn ty_inner(&self, raw: Ty<'tcx>, env: ty::TypingEnv<'tcx>) -> String {
        let t = self.norm(raw, env);
        let a = |i: usize| {
            if let ty::Adt(_, raw_args) = raw.kind() {
                if let Some(rt) = raw_args.types().nth(i) {
                    if let ty::Ref(r, u, m) = rt.kind() {
                        if r.is_static() && !m.is_mut() && matches!(u.kind(), ty::Adt(..)) {
                            return self.strip_view(self.ty(u, env));
                        }
                    }
                }
            }
            match t.kind() { ty::Adt(_, args) => self.elem(args.types().nth(i).unwrap(), env), _ => unreachable!() }
        };
        let o = |i: usize| match t.kind() { ty::Adt(_, args) => self.ty(args.types().nth(i).unwrap(), env), _ => unreachable!() };
        match t.kind() {
            ty::Bool => "bool".into(),
            ty::Char => "u32".into(),
            ty::Int(i) => match i { ty::IntTy::Isize | ty::IntTy::I128 => "i64".into(), _ => i.name_str().into() },
            ty::Uint(i) => match i { ty::UintTy::Usize | ty::UintTy::U128 => "u64".into(), _ => i.name_str().into() },
            ty::Float(f) => f.name_str().into(),
            ty::Str => "str".into(),
            ty::Never => "()".into(),
            ty::Param(p) => {
                let d = self.owner.get();
                if let Some(d) = d {
                    if let Some((m, c)) = self.conv_bound(t, d) { return if m == "iter" { format!("Vec<{}>", self.elem(c, env)) } else { self.strip_view(self.ty(c, env)) }; }
                    if let Some((i, o)) = self.fn_bound(t, d) { return format!("fn({}) -> {}", self.closure_args(&i, env), self.ret(o, env)); }
                    if let Some(s) = self.sole_param(t, d) { return s; }
                }
                param_name(p)
            }
            ty::Tuple(ts) => format!("({})", ts.iter().map(|t| self.elem(t, env)).collect::<Vec<_>>().join(", ")),
            ty::Array(e, n) => match n.try_to_target_usize(self.tcx) {
                Some(n) => format!("[{}; {n}]", self.elem(e, env)),
                None => format!("Vec<{}>", self.elem(e, env)),
            },
            ty::Slice(e) => format!("[{}]", self.elem(e, env)),
            ty::Ref(_, u, m) => {
                let k = self.kind(u);
                if let Some(s) = self.dyn_trait(u).and_then(|d| self.sole(d)) { return if m.is_mut() { format!("[{s}]") } else { format!("view {s}") }; }
                if m.is_mut() { return if k == K::Slice { self.ty(u, env) } else { format!("[{}]", self.ty(u, env)) }; }
                match k {
                    K::Slice => self.ty(u, env),
                    K::Str => "view str".into(),
                    _ if self.is_copy(u, env) || matches!(k, K::Rc | K::Weak) => self.ty(u, env),
                    _ => { let s = self.ty(u, env); if s.starts_with("view ") { s } else { format!("view {s}") } }
                }
            }
            ty::FnPtr(..) => {
                let (i, o) = self.fn_bound(t, rustc_span::def_id::CRATE_DEF_ID.to_def_id()).unwrap();
                if let Some((n, _)) = self.stored_fn(t, env) { return n; }
                // A function that answers one number's place writes to it instead.
                if self.setter(t) { return format!("fn({}, {}) -> ()", self.closure_args(&i, env), self.ty(o.peel_refs(), env)); }
                format!("fn({}) -> {}", self.closure_args(&i, env), self.ret(o, env))
            }
            ty::Dynamic(p, _) => match p.principal_def_id() {
                Some(d) if self.ours(d) && (self.absent(d) || !self.generics(d).is_empty()) => "rt.Opaque".into(),
                Some(d) if self.ours(d) => { let q = self.abs(|| self.qual(d)); self.dyns.borrow_mut().insert(format!("use\t{q}")); format!("{}Dyn", self.qual(d)) }
                Some(d) if matches!(self.tcx.item_name(d).as_str(), "Error" | "Any") => "str".into(),
                Some(_) if is_writer(self, t) => "rs.Writer".into(),
                _ if self.stored_fn(t, env).is_some() => self.stored_fn(t, env).unwrap().0,
                _ => { let f = self.fn_text(t, env); match f { Some(s) if self.lift.first().is_some_and(|l| l.1 == self.abs(|| self.fn_text(t, env)).unwrap_or_default()) => s, _ => "rt.Opaque".into() } }
            },
            ty::Adt(d, _) if !self.ours(d.did()) && self.tcx.item_name(d.did()).as_str() == "DefaultHasher" => "u64".into(),
            ty::Adt(d, _) if !self.ours(d.did()) && matches!(self.tcx.item_name(d.did()).as_str(), "BorrowError" | "BorrowMutError") => "()".into(),
            ty::Adt(d, args) => { if matches!(self.kind(t), K::Box | K::Rc | K::Weak) { if let Some(d) = args.types().next().and_then(|u| self.dyn_trait(self.shared_ty(u))) { self.impl_rows.borrow_mut().insert(format!("{}\t-\n", self.abs(|| self.qual(d)))); } } match self.kind(t) {
                K::Str => "str".into(),
                K::Vec => match t.kind() { ty::Adt(d, args) if self.tcx.item_name(d.did()).as_str() != "Vec" => { let ty::Slice(e) = args.types().nth(0).unwrap().kind() else { return "rt.Opaque".into() }; format!("Vec<{}>", self.ty(e, env)) } _ => format!("Vec<{}>", a(0)) },
                K::Slice => { let ty::Slice(e) = args.types().nth(0).unwrap().kind() else { return "rt.Opaque".into() }; format!("Vec<{}>", self.ty(e, env)) }
                K::Deque => format!("std.VecDeque<{}>", a(0)),
                K::Map => format!("Map<{}, {}>", a(0), a(1)),
                K::Set => format!("Set<{}>", a(0)),
                K::BMap => format!("std.BTreeMap<{}, {}>", a(0), a(1)),
                K::BSet => format!("std.BTreeSet<{}>", a(0)),
                K::Heap => format!("rs.Heap<{}>", a(0)),
                K::Opt => format!("Option<{}>", o(0)),
                K::Res => format!("Result<{}, {}>", o(0), a(1)),
                K::Box if is_writer(self, t) => "rs.Writer".into(),
                K::Box => match args.types().nth(0).unwrap().kind() { ty::Dynamic(..) => a(0), _ => format!("Vec<{}>", a(0)) },
                K::Rc | K::Weak => { let u = self.shared_ty(args.types().nth(0).unwrap()); format!("rt.Handle<{}>", self.ty(u, env)) }
                K::Cell | K::Lock => o(0),
                K::Guard => o(args.types().count() - 1),
                // Empty until set, so the value can be written in place.
                K::Once => format!("Vec<{}>", a(0)),
                K::Nanos => "i64".into(),
                K::Atomic => match args.types().next() { Some(x) => self.ty(x, env), None => match self.tcx.item_name(d.did()).as_str() {
                    "AtomicBool" => "bool".into(), "AtomicUsize" => "u64".into(), "AtomicIsize" => "i64".into(),
                    n => n.trim_start_matches("Atomic").to_lowercase(),
                } },
                K::Iter => format!("rs.Iter<{}>", self.iter_item(t).map(|i| self.elem(i, env)).unwrap_or("rt.Opaque".into())),
                K::Phantom => "()".into(),
                K::Ordering => "Ordering".into(),
                K::Range => format!("rs.Range<{}>", args.types().next().map(|x| self.ty(x, env)).unwrap_or("u64".into())),
                K::IoError => "std.sys.IoError".into(),
                K::AnyError => "rs.AnyError".into(),
                K::Args => "str".into(),
                K::Fmtr => "str".into(),
                K::Other if self.absent(d.did()) => "rt.Opaque".into(),
                K::Other if self.ours(d.did()) => {
                    let g = self.tcx.generics_of(d.did());
                    let ts: Vec<String> = g.own_params.iter()
                        .filter(|p| matches!(p.kind, ty::GenericParamDefKind::Type { .. }))
                        .filter(|p| {
                            let pt = Ty::new_param(self.tcx, p.index, p.name);
                            self.fn_bound(pt, d.did()).is_none() && self.conv_bound(pt, d.did()).is_none() && self.sole_param(pt, d.did()).is_none()
                        })
                        .filter_map(|p| args.get(p.index as usize).and_then(|a| a.as_type()))
                        .map(|x| self.ty(x, env))
                        .collect();
                    let n = self.qual(d.did());
                    if ts.is_empty() { n } else { format!("{n}<{}>", ts.join(", ")) }
                }
                _ => match self.tcx.item_name(d.did()).as_str() {
                    "Cow" => a(0),
                    "Reverse" => format!("rs.Reverse<{}>", a(0)), "Wrapping" => format!("rs.Wrapping<{}>", a(0)), "DirEntry" => "rs.DirEntry".into(), "Stdout" | "Stderr" | "StdoutLock" | "StderrLock" => "rs.Writer".into(), "Metadata" => "rs.Metadata".into(), "FileType" => "std.sys.FileKind".into(), "ErrorKind" => "std.sys.IoKind".into(),
                    n if self.rt.contains(&format!("type {n}")) => format!("rt.{n}"),
                    _ => "rt.Opaque".into(),
                },
            } },
            ty::Alias(_, ty::AliasTy { kind: ty::Projection { def_id }, .. }) if self.sole_type(def_id).is_some() => self.sole_type(def_id).unwrap(),
            ty::Alias(..) => match self.iter_item(t) { Some(i) => format!("rs.Iter<{}>", self.elem(i, env)), None => "rt.Opaque".into() },
            _ => "rt.Opaque".into(),
        }
    }

    pub fn closure_args(&self, i: &[Ty<'tcx>], env: ty::TypingEnv<'tcx>) -> String {
        i.iter().map(|t| {
            let mut p = self.param(*t, None, env);
            if p.mode.is_empty() && matches!(self.norm(*t, env).kind(), ty::Ref(_, u, _) if self.has_interior_mut(u, 0)) { p.mode = "mut"; }
            format!("{}{}{}", p.mode, if p.mode.is_empty() { "" } else { " " }, p.ty)
        }).collect::<Vec<_>>().join(", ")
    }

    pub fn ret(&self, t: Ty<'tcx>, env: ty::TypingEnv<'tcx>) -> String { if self.is_fmt_result(t) { "()".into() } else { self.ty(t, env) } }

    /// A parameter's convention and type.
    pub fn param(&self, t: Ty<'tcx>, owner: Option<DefId>, env: ty::TypingEnv<'tcx>) -> Param {
        let t = self.norm(t, env);
        if let ty::Ref(_, u, m) = t.kind() {
            let mut u = u;
            if !m.is_mut() { while let ty::Ref(_, v, hir_m) = u.kind() { if hir_m.is_mut() { break; } u = v; } }
            if let Some((a, o)) = self.fn_like(u, owner) { return Param { mode: "", ty: self.closure_ty(&a, o, env) }; }
            let lent = |s: String| if s == "str" && !m.is_mut() { "view str".into() } else { self.strip_view(s) };
            if let Some(o) = owner { if let Some((_, c)) = self.conv_bound(u, o) { return Param { mode: if m.is_mut() { "mut" } else { "" }, ty: lent(self.strip_view(self.ty(c, env))) }; } }
            return Param { mode: if m.is_mut() { "mut" } else { "" }, ty: lent(self.ty(u, env)) };
        }
        if let Some((a, o)) = self.fn_like(t, owner) { return Param { mode: "", ty: self.closure_ty(&a, o, env) }; }
        if let Some(o) = owner {
            match self.conv_bound(t, o) {
                Some(("iter", i)) => return Param { mode: "move", ty: format!("Vec<{}>", self.ty(i, env)) },
                Some((m, c)) => { let copy = self.is_copy(c, env); return Param { mode: if copy { "" } else { m }, ty: { let s = self.strip_view(self.ty(c, env)); if m.is_empty() && s == "str" { "view str".into() } else { s } } } }
                None => {}
            }
        }
        let s = self.ty(t, env);
        Param { mode: if self.is_copy(t, env) { "" } else { "move" }, ty: s }
    }

    pub fn fn_like_pub(&self, t: Ty<'tcx>, owner: Option<DefId>) -> bool { self.fn_like(t, owner).is_some() }

    fn fn_like(&self, t: Ty<'tcx>, owner: Option<DefId>) -> Option<(Vec<Ty<'tcx>>, Ty<'tcx>)> {
        match t.kind() {
            ty::FnPtr(..) => None,
            ty::Param(_) => self.fn_bound(t, owner?),
            ty::Adt(_, args) if self.kind(t) == K::Box && self.stored_fn(args.types().nth(0).unwrap(), ty::TypingEnv::fully_monomorphized()).is_some() => None,
            ty::Adt(_, args) if self.kind(t) == K::Box => self.fn_like(args.types().nth(0).unwrap(), owner),
            _ => self.fn_bound(t, rustc_span::def_id::CRATE_DEF_ID.to_def_id()),
        }
    }

    pub fn closure_ty(&self, a: &[Ty<'tcx>], o: Ty<'tcx>, env: ty::TypingEnv<'tcx>) -> String { format!("({}) -> {}", self.closure_args(a, env), self.ret(o, env)) }

    /// `Trait<Args>` without its `Self`.
    /// The one type behind trait `d`, when its methods cannot live in a Blood trait: generic code over it is written for that type.
    pub fn sole(&self, d: DefId) -> Option<String> {
        if self.soles.is_empty() || !self.ours(d) { return None; }
        let s = self.soles.get(&self.abs(|| self.qual(d)))?;
        if !self.tcx.associated_items(d).in_definition_order().any(|a| matches!(a.kind, ty::AssocKind::Fn { .. }) && crate::items::poly(self, a.def_id)) { return None; }
        let ns = self.cur_ns.borrow();
        Some(match s.rsplit_once('.') { Some((n, t)) if *n == **ns => t.into(), _ => s.clone() })
    }

    /// The same for a type parameter of `owner`.
    pub fn sole_param(&self, t: Ty<'tcx>, owner: DefId) -> Option<String> {
        if !matches!(t.kind(), ty::Param(p) if p.name.as_str() != "Self") || self.soles.is_empty() { return None; }
        self.clauses(owner).iter().find_map(|c| match c.kind().skip_binder() { ty::ClauseKind::Trait(b) if b.self_ty() == t => self.sole(b.def_id()), _ => None })
    }

    /// An associated type of such a trait.
    fn sole_type(&self, a: DefId) -> Option<String> {
        let t = self.tcx.trait_of_assoc(a)?;
        self.sole(t)?;
        let s = self.soles.get(&format!("{}::{}", self.abs(|| self.qual(t)), self.tcx.item_name(a)))?;
        let ns = self.cur_ns.borrow();
        Some(match s.rsplit_once('.') { Some((n, t)) if *n == **ns => t.into(), _ => s.clone() })
    }

    /// The same for what a method is called on.
    pub fn sole_recv(&self, t: Ty<'tcx>) -> bool {
        match t.peel_refs().kind() { ty::Param(_) => self.owner.get().is_some_and(|d| self.sole_param(t.peel_refs(), d).is_some()), ty::Dynamic(..) => self.dyn_trait(t.peel_refs()).is_some_and(|d| self.sole(d).is_some()), _ => false }
    }

    pub fn trait_text(&self, r: ty::TraitRef<'tcx>, env: ty::TypingEnv<'tcx>) -> String {
        let ts: Vec<String> = r.args.types().skip(1).map(|t| self.ty(t, env)).collect();
        if ts.is_empty() { self.qual(r.def_id) } else { format!("{}<{}>", self.qual(r.def_id), ts.join(", ")) }
    }

    pub fn strip_view(&self, s: String) -> String { s.strip_prefix("view ").map(|x| x.to_string()).unwrap_or(s) }

    /// `<T: Bound>` for the parameters Blood keeps; closure-typed and conversion ones vanish.
    pub fn generics(&self, d: DefId) -> String {
        let tcx = self.tcx;
        let g = tcx.generics_of(d);
        let mut out = vec![];
        let mut all: Vec<&ty::GenericParamDef> = vec![];
        if let Some(p) = g.parent { all.extend(tcx.generics_of(p).own_params.iter()); }
        all.extend(g.own_params.iter());
        // A trait whose methods take the context would join the context's own type family, which may hold no traits.
        let header = matches!(tcx.def_kind(d), rustc_hir::def::DefKind::Struct | rustc_hir::def::DefKind::Enum);
        for p in all {
            if p.name.as_str() == "Self" || !matches!(p.kind, ty::GenericParamDefKind::Type { .. }) { continue; }
            let t = Ty::new_param(tcx, p.index, p.name);
            if self.fn_bound(t, d).is_some() || self.conv_bound(t, d).is_some() || self.sole_param(t, d).is_some() { continue; }
            let mut bs: Vec<String> = if matches!(tcx.def_kind(d), rustc_hir::def::DefKind::Fn | rustc_hir::def::DefKind::AssocFn | rustc_hir::def::DefKind::Impl { .. }) { vec!["std.Storable".into()] } else { vec![] };
            for c in self.clauses(d) {
                if let ty::ClauseKind::Trait(b) = c.kind().skip_binder() {
                    if b.self_ty() != t || self.absent(b.def_id()) || header && self.ours(b.def_id()) { continue; }
                    let n = tcx.item_name(b.def_id());
                    let s = if self.ours(b.def_id()) { self.trait_text(b.trait_ref, ty::TypingEnv::non_body_analysis(tcx, d)) } else { match n.as_str() {
                        "Clone" => "std.Clone".into(), "Copy" => "std.Copy".into(), "PartialEq" | "Eq" => "Eq".into(), "Hash" => "Hash".into(),
                        "Ord" | "PartialOrd" => "Ord".into(), "Default" => "Default".into(), "Display" | "Debug" | "ToString" => "std.Show".into(), _ => continue,
                    } };
                    if self.ours(b.def_id()) {
                        for c in self.clauses(b.def_id()) { if let ty::ClauseKind::Trait(x) = c.kind().skip_binder() { if x.self_ty().is_param(0) { let s = match tcx.item_name(x.def_id()).as_str() { "Copy" => "std.Copy", "Clone" => "std.Clone", _ => continue }; if !bs.contains(&s.to_string()) { bs.push(s.into()); } } } }
                    }
                    let base = s.split('<').next().unwrap();
                    let is_ord = base == "Ord";
                    if !bs.iter().any(|x| x.split('<').next().unwrap() == base) { bs.push(s); }
                    if is_ord && !bs.iter().any(|x| x.split('<').next().unwrap() == "Eq") { bs.push("Eq".into()); }
                }
            }
            let ty::Param(pp) = t.kind() else { continue };
            let n = param_name(pp);
            out.push(if bs.is_empty() { n } else { format!("{n}: {}", bs.join(" + ")) });
        }
        if out.is_empty() { String::new() } else { format!("<{}>", out.join(", ")) }
    }
}

/// `dyn io::Write` and the process streams.
pub fn is_writer<'tcx>(cx: &Cx<'tcx>, t: Ty<'tcx>) -> bool {
    match t.peel_refs().kind() {
        ty::Dynamic(p, _) => p.principal_def_id().is_some_and(|d| cx.raw_path(d).contains("io::") && cx.tcx.item_name(d).as_str() == "Write"),
        ty::Adt(a, _) if matches!(cx.tcx.item_name(a.did()).as_str(), "Stdout" | "Stderr" | "StdoutLock" | "StderrLock") => true,
        ty::Adt(a, args) if cx.tcx.item_name(a.did()).as_str() == "Box" => is_writer(cx, args.types().nth(0).unwrap()),
        _ => false,
    }
}

/// `impl Trait` parameters have no name of their own.
fn param_name(p: ty::ParamTy) -> String { if p.name.as_str().starts_with("impl ") { format!("P{}", p.index) } else { kw(p.name.as_str()) } }
