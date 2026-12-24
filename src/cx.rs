//! Crate-wide state: names, gaps, runtime requests and per-function modes.
use rustc_hir as hir;
use rustc_hir::def::DefKind;
use rustc_middle::ty::{self, Ty, TyCtxt, TypeVisitableExt};
use rustc_span::def_id::{CrateNum, DefId, LocalDefId, LOCAL_CRATE};
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, HashMap, HashSet};

const KEYWORDS: &str = " namespace priv fn struct enum const test requires ensures view mut move let if else match loop for recur continue while return break region self true false assert fail try provide scope fork all race quote dyn buf simd is as in where from needs fails catch extern service layer bundle default trait impl type linear defer copy errdefer shareable pub prop std rt cx me str bool u8 u16 u32 u64 i8 i16 i32 i64 f32 f64 ";

pub fn kw(s: &str) -> String {
    let s = s.trim_start_matches("r#");
    if s == "self" { return "me".into(); }
    let r = if KEYWORDS.contains(&format!(" {s} ")) || s == "_" { format!("{s}_") } else { s.to_string() };
    cap_ident(&r)
}

/// Blood limits identifiers to 128 bytes; deterministically hash-truncate longer names.
pub fn cap_ident(s: &str) -> String {
    if s.len() <= 112 { return s.to_string(); }
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in s.as_bytes() { h ^= *b as u64; h = h.wrapping_mul(0x100_0000_01b3); }
    let mut cut = 94;
    while !s.is_char_boundary(cut) { cut -= 1; }
    format!("{}_{h:016x}", s[..cut].trim_end_matches('_'))
}

/// Field names live in their own scope, so only true reserved words need a new spelling.
pub fn field(s: &str) -> String {
    if s.as_bytes().first().is_some_and(|b| b.is_ascii_digit()) { return format!("f{s}"); }
    kw(s)
}

pub struct Gap { pub cat: String, pub func: String, pub loc: String }

pub struct Cx<'tcx> {
    pub tcx: TyCtxt<'tcx>,
    pub gaps: RefCell<Vec<Gap>>,
    /// Missing runtime functions: name -> (signature, uses).
    pub wants: RefCell<BTreeMap<String, (String, usize)>>,
    pub rt: HashSet<String>,
    /// Function path -> strategy from the last check (`alias`, `clone`, `stub:<code>`).
    pub modes: HashMap<String, String>,
    pub cur_ns: RefCell<String>,
    pub cur_fn: RefCell<String>,
    pub needs_cx: RefCell<HashSet<DefId>>,
    /// Functions that reach the file system, clock or console, and whether the current one did.
    pub needs_io: RefCell<HashSet<DefId>>,
    pub io_used: Cell<bool>,
    /// The item whose bounds explain type parameters.
    pub owner: Cell<Option<DefId>>,
    /// Module, field, type and first value of every global.
    pub statics: RefCell<Vec<(String, String, String, String)>>,
    /// Modules written by hand in `src/`: function -> (takes `cx`, does I/O).
    pub adopted: HashMap<String, HashMap<String, (bool, bool)>>,
    /// Single items written by hand in `tools/rs2blood/hand/`, by the same rule.
    pub hand: HashMap<String, HashMap<String, (bool, bool)>>,
    pub fns: Cell<usize>,
    pub stubbed: Cell<usize>,
    pub tests: bool,
    pub facts: RefCell<HashMap<String, crate::facts::Fact>>,
    /// Arena field in `rs.Cx` -> element type.
    pub arenas: RefCell<BTreeMap<String, String>>,
    /// Rows of dyn.tsv: traits, their methods, implementing types and uses of `dyn`.
    pub dyns: RefCell<std::collections::BTreeSet<String>>,
    pub todo_n: Cell<usize>,
    /// Parameters declared `&T` whose interior the function writes.
    pub lent_mut: RefCell<HashMap<DefId, Vec<usize>>>,
    /// `ns.fn#i` of the same in crates translated earlier.
    pub known_mut: HashSet<String>,
    pub owns: HashSet<String>,
    /// Items of hand-written modules the current function wants and does not find.
    pub lacks: RefCell<std::collections::BTreeSet<String>>,
    /// Types some crate leaves an empty value of (`ns.Name`).
    /// Types behind an `Rc` somewhere: their `&self` methods that need `cx` get a version that takes the handle.
    pub held: HashSet<String>,
    /// `//lift <enum> <fn type>` lines of the hand-written modules: closures of that type become variants of an enum
    /// `Fn` in their module, wrapped in `<enum>`. `//alias <name> <type>` lines rename a type in the output.
    pub lift: Vec<(String, String)>,
    pub alias: Vec<(String, String)>,
    /// Function types that values have, by the enum they become.
    pub stored: RefCell<BTreeMap<String, String>>,
    /// Default bodies of this crate's traits that later crates write out for their own types: `trait.method`, text.
    pub defaults: RefCell<Vec<(String, String)>>,
    pub their_defaults: std::collections::HashMap<String, String>,
    pub lifted: RefCell<BTreeMap<(String, String), Vec<Lifted>>>,
    pub by_h: Cell<bool>,
    /// Traits with methods Blood traits cannot hold, and `&dyn` parameters that end up in a value.
    pub io_memo: RefCell<HashMap<DefId, bool>>,
    pub keeps_memo: RefCell<HashMap<(DefId, usize), bool>>,
    pub known_keeps: HashSet<String>,
    pub inst: RefCell<HashSet<(DefId, usize)>>,
    pub known_inst: HashSet<String>,
    pub holes: RefCell<std::collections::BTreeSet<String>>,
    /// Workspace crate names or `prefix*` patterns treated as translated peers (`RS2BLOOD_OURS` / `RS2BLOOD_CRATES`).
    pub workspace_crates: Vec<String>,
    pub ty_depth: Cell<u8>,
    pub ambig_adts: HashSet<String>,
    /// Monomorphized instances to emit after free items: (def, concrete args, Blood fn name).
    pub mono_queue: RefCell<Vec<(LocalDefId, ty::GenericArgs<'tcx>, String)>>,
    pub mono_done: RefCell<HashSet<String>>,
}

pub fn matches_crate_pattern(name: &str, patterns: &[String]) -> bool {
    let norm = name.replace('-', "_");
    patterns.iter().any(|p| {
        let p = p.trim();
        if p.is_empty() { return false; }
        if p == "*" { return true; }
        let p = p.replace('-', "_");
        if let Some(prefix) = p.strip_suffix('*') { norm.starts_with(prefix) } else { norm == p }
    })
}

impl<'tcx> Cx<'tcx> {
    pub fn gap(&self, cat: impl Into<String>, span: rustc_span::Span) -> String {
        let cat = cat.into().replace(['\t', '\n'], " ");
        let sm = self.tcx.sess.source_map();
        let lo = sm.lookup_char_pos(span.source_callsite().lo());
        let f = lo.file.name.prefer_local_unconditionally().to_string();
        let f = f.rsplit_once("src/").map(|x| x.1.to_string()).unwrap_or(f);
        self.gaps.borrow_mut().push(Gap { cat: cat.clone(), func: self.cur_fn.borrow().clone(), loc: format!("{f}:{}", lo.line) });
        self.todo_n.set(self.todo_n.get() + 1);
        cat
    }

    pub fn crate_ns(&self, k: CrateNum) -> String { self.tcx.crate_name(k).to_string() }
    pub fn ours(&self, d: DefId) -> bool { !self.tcx.is_foreign_item(d) && (d.krate == LOCAL_CRATE || matches_crate_pattern(&self.crate_ns(d.krate), &self.workspace_crates)) }

    /// Stable key for foreign definitions, e.g. `alloc::vec::Vec` or `Vec::push`.
    pub fn raw_path(&self, d: DefId) -> String {
        let mut s = self.crate_ns(d.krate);
        for p in self.tcx.def_path(d).data {
            let n = p.data.get_opt_name().map(|n| n.to_string()).unwrap_or_else(|| "{}".into());
            s.push_str("::"); s.push_str(&n);
        }
        s
    }

    fn head_name(&self, t: Ty<'tcx>) -> String {
        match t.kind() {
            ty::Adt(a, _) => self.tcx.item_name(a.did()).to_string(),
            ty::Slice(_) => "slice".into(),
            ty::Array(..) => "array".into(),
            ty::Str => "str".into(),
            ty::Ref(_, t, _) => self.head_name(t),
            ty::Tuple(_) => "tuple".into(),
            ty::Param(p) => p.name.to_string(),
            ty::Dynamic(..) => "dyn".into(),
            ty::FnPtr(..) => "fn".into(),
            ty::RawPtr(..) => "ptr".into(),
            _ => t.to_string(),
        }
    }

    /// Short key of a foreign function: `Vec::push`, `str::trim`, `Iterator::map`, `mem::take`.
    pub fn short(&self, d: DefId) -> String {
        let name = self.tcx.opt_item_name(d).map(|s| s.to_string()).unwrap_or_default();
        if let Some(imp) = self.tcx.inherent_impl_of_assoc(d) {
            let t = self.tcx.type_of(imp).instantiate_identity().skip_norm_wip();
            return format!("{}::{name}", self.head_name(t));
        }
        if let Some(tr) = self.tcx.trait_of_assoc(d) { return format!("{}::{name}", self.tcx.opt_item_name(tr).unwrap_or(rustc_span::sym::empty)); }
        if let Some(imp) = self.tcx.trait_impl_of_assoc(d) {
            let tr = self.tcx.impl_trait_ref(imp).skip_binder().def_id;
            return format!("{}::{name}", self.tcx.opt_item_name(tr).unwrap_or(rustc_span::sym::empty));
        }
        match self.tcx.opt_parent(d) {
            Some(p) if self.tcx.opt_item_name(p).is_some() => format!("{}::{name}", self.tcx.opt_item_name(p).unwrap_or(rustc_span::sym::empty)),
            Some(p) => format!("{}::{name}", self.crate_ns(p.krate)),
            None => name,
        }
    }

    /// Namespace and in-namespace name of one of our definitions.
    /// Trait methods Blood's traits cannot hold are companion functions named after the trait too.
    pub fn name(&self, d: DefId) -> (String, String) {
        let (ns, n) = self.raw_name(d);
        if self.tcx.def_kind(d) != DefKind::AssocFn { return (ns, n); }
        let Some(t) = self.tcx.trait_item_of(d) else { return (ns, n) };
        if !self.ours(t) || !crate::items::poly(self, t) { return (ns, n); }
        (ns, format!("{n}{}", self.poly_suffix(t)))
    }

    /// What a companion of trait method `t` adds to its name.
    pub fn poly_suffix(&self, t: DefId) -> String {
        let tr = self.tcx.item_name(self.tcx.trait_of_assoc(t).unwrap()).to_string();
        let mut l = String::new();
        for (i, c) in tr.chars().enumerate() { if c.is_uppercase() && i > 0 && !l.ends_with('_') { l.push('_'); } l.extend(c.to_lowercase()); }
        // Two traits of one crate may share a name.
        if self.tcx.traits(t.krate).iter().filter(|x| self.tcx.item_name(**x).as_str() == tr).count() > 1 { let m = self.mod_ns(self.tcx.trait_of_assoc(t).unwrap()); l = format!("{}_{l}", m.rsplit('.').next().unwrap()); }
        // So may traits of two crates; the crate that sorts first says its name.
        let own = self.tcx.crate_name(t.krate).to_string();
        if self.tcx.crates(()).iter().chain([&LOCAL_CRATE]).any(|c| *c != t.krate && self.ours(c.as_def_id()) && self.tcx.crate_name(*c).as_str() > own.as_str() && self.tcx.traits(*c).iter().any(|x| self.tcx.item_name(*x).as_str() == tr)) { l = format!("{own}_{l}"); }
        format!("_{l}")
    }

    /// The type behind a field that is a `&'static T`: the struct holds its own copy, or it could not leave its place.
    pub fn static_field(&self, f: DefId) -> Option<Ty<'tcx>> {
        let ty::Ref(r, u, m) = self.tcx.type_of(f).instantiate_identity().skip_norm_wip().kind() else { return None };
        (r.is_static() && !m.is_mut() && matches!(u.kind(), ty::Adt(..))).then_some(u)
    }

    /// Local/parameter name safe from Blood keywords and root crate namespaces (which would shadow qualified calls).
    pub fn var_name(&self, name: &str) -> String {
        let s = kw(name);
        if s == "rs" || s == "fns" || s == self.crate_ns(LOCAL_CRATE) || self.tcx.crates(()).iter().any(|c| self.ours(c.as_def_id()) && self.crate_ns(*c) == s) {
            return cap_ident(&format!("{s}_"));
        }
        s
    }

    pub fn raw_name(&self, d: DefId) -> (String, String) {
        let tcx = self.tcx;
        // Items of a type live beside the type, whichever module the impl is in.
        let assoc_parent = match tcx.def_kind(d) {
            DefKind::AssocFn | DefKind::AssocConst | DefKind::AssocTy => tcx.opt_parent(d),
            _ => None,
        };
        if let Some(p) = assoc_parent {
            let item = kw(tcx.opt_item_name(d).unwrap_or(rustc_span::sym::empty).as_str());
            if matches!(tcx.def_kind(p), DefKind::Impl { .. }) {
                let t = tcx.type_of(p).instantiate_identity().skip_norm_wip();
                let suffix = self.trait_suffix(p);
                let item = cap_ident(&format!("{item}{suffix}"));
                if let ty::Adt(a, _) = t.peel_refs().kind() {
                    if self.ours(a.did()) {
                        let (ns, n) = self.name(a.did());
                        return (ns, format!("{n}.{item}"));
                    }
                }
                let ns = self.mod_ns(p);
                return (ns, format!("{}_{item}", self.head_name(t).to_lowercase()));
            }
            let (ns, n) = self.name(p);
            return (ns, format!("{n}.{item}"));
        }
        let mut names = vec![kw(tcx.opt_item_name(d).unwrap_or(rustc_span::sym::empty).as_str())];
        let mut cur = d;
        while let Some(p) = tcx.opt_parent(cur) {
            if matches!(tcx.def_kind(p), DefKind::Mod) { break; }
            if let Some(n) = tcx.opt_item_name(p) { names.push(n.to_string()); }
            else if let DefKind::Impl { .. } = tcx.def_kind(p) { names.push(self.head_name(tcx.type_of(p).instantiate_identity().skip_norm_wip())); }
            cur = p;
            // Blocks may hold items of the same name.
            let k = tcx.def_key(d).disambiguated_data.disambiguator;
            if k > 0 && names.len() == 2 { names[0] = format!("{}{k}", names[0]); }
        }
        names.reverse();
        // Blood tells types from values by the first letter.
        if names.len() > 1 && matches!(tcx.def_kind(d), DefKind::Struct | DefKind::Enum | DefKind::Trait | DefKind::Union | DefKind::TyAlias) { let l = names.pop().unwrap(); names.insert(0, l); }
        (self.mod_ns(d), names.join("_"))
    }

    pub fn type_tag(&self, t: Ty<'tcx>) -> String {
        self.type_tag_in(t, 0)
    }

    fn type_tag_in(&self, t: Ty<'tcx>, depth: usize) -> String {
        if depth > 3 { return self.head_name(t).to_lowercase(); }
        if let ty::Ref(_, u, m) = t.kind() {
            let pfx = if m.is_mut() { "mut" } else { "ref" };
            return cap_ident(&format!("{pfx}_{}", self.type_tag_in(u, depth + 1)));
        }
        if self.kind(t) == crate::types::K::IoError { return "io_error".into(); }
        let s = match t.kind() {
            ty::Slice(e) => format!("slice_{}", self.type_tag_in(e, depth + 1)),
            ty::Array(e, _) => format!("array_{}", self.type_tag_in(e, depth + 1)),
            ty::Tuple(ts) if ts.is_empty() => "unit".into(),
            ty::Tuple(ts) => format!("tuple_{}", ts.iter().map(|x| self.type_tag_in(x, depth + 1)).collect::<Vec<_>>().join("_")),
            ty::Adt(a, args) => {
                let short = self.tcx.item_name(a.did()).to_string().to_lowercase();
                let mut base = short.clone();
                if !self.ours(a.did()) {
                    let kr = self.crate_ns(a.did().krate);
                    if !matches!(kr.as_str(), "core" | "alloc" | "std") {
                        base = format!("{kr}_{base}");
                    }
                } else if self.ambig_adts.contains(&short) || (a.did().krate != LOCAL_CRATE && short.ends_with("error")) {
                    let ns = self.mod_ns(a.did());
                    if let Some((_, sub)) = ns.split_once('.') {
                        base = format!("{}_{base}", sub.replace('.', "_"));
                    }
                }
                let ts: Vec<String> = args.types().filter(|x| !matches!(x.kind(), ty::Param(_))).map(|x| self.type_tag_in(x, depth + 1)).collect();
                if !ts.is_empty() && depth < 2 { base.push('_'); base.push_str(&ts.join("_")); }
                base
            }
            _ => self.head_name(t).to_lowercase().chars().map(|c| if c.is_alphanumeric() { c } else { '_' }).collect(),
        };
        cap_ident(&s)
    }

    /// `From<A>` and friends can be implemented many times for one type: keep the names apart.
    fn trait_suffix(&self, imp: DefId) -> String {
        let tcx = self.tcx;
        let t = tcx.type_of(imp).instantiate_identity().skip_norm_wip();
        if !matches!(tcx.def_kind(imp), DefKind::Impl { of_trait: true }) {
            // Inherent impl specialized on concrete generic arguments, e.g. `impl Libm<f32>`.
            if let ty::Adt(_, args) = t.peel_refs().kind() {
                let concrete: Vec<String> = args.types().filter(|x| !matches!(x.kind(), ty::Param(_))).map(|x| self.type_tag(x)).collect();
                if !concrete.is_empty() { return format!("_{}", concrete.join("_")); }
            }
            return String::new();
        }
        let tr = tcx.impl_trait_ref(imp).skip_binder();
        let n = tcx.item_name(tr.def_id).to_string();
        let mut s = String::new();
        if self.ours(tr.def_id) {
            if let ty::Ref(_, _, m) = tr.self_ty().kind() {
                s.push_str(if m.is_mut() { "_mut" } else { "_ref" });
            }
            if let ty::Adt(_, args) = tr.self_ty().peel_refs().kind() {
                let concrete: Vec<String> = args.types().filter(|x| !matches!(x.kind(), ty::Param(_))).map(|x| self.type_tag(x)).collect();
                if !concrete.is_empty() { s.push('_'); s.push_str(&concrete.join("_")); }
            }
            return s;
        }
        if n == "Debug" { s.push_str("_debug"); }
        else if matches!(n.as_str(), "LowerHex" | "UpperHex" | "LowerExp" | "UpperExp" | "Binary" | "Octal" | "Pointer")
            || !matches!(self.crate_ns(tr.def_id.krate).as_str(), "core" | "alloc" | "std")
        {
            s.push('_');
            s.push_str(&n.to_lowercase());
        }
        if let ty::Ref(_, _, m) = tr.self_ty().kind() {
            s.push_str(if m.is_mut() { "_mut" } else { "_ref" });
        }
        if let ty::Adt(_, args) = tr.self_ty().peel_refs().kind() {
            let concrete: Vec<String> = args.types().filter(|x| !matches!(x.kind(), ty::Param(_))).map(|x| self.type_tag(x)).collect();
            if !concrete.is_empty() { s.push('_'); s.push_str(&concrete.join("_")); }
        }
        for a in tr.args.iter().skip(1) {
            if let Some(t) = a.as_type() { if t != tr.self_ty() || n == "From" { s.push('_'); s.push_str(&self.type_tag(t)); } }
        }
        s
    }

    pub fn by_hand(&self, d: DefId) -> Option<(bool, bool)> { let (ns, n) = self.name(d); self.hand.get(&ns)?.get(&n).copied() }

    pub fn mod_ns(&self, d: DefId) -> String {
        let tcx = self.tcx;
        let mut m = d;
        while !matches!(tcx.def_kind(m), DefKind::Mod) { match tcx.opt_parent(m) { Some(p) => m = p, None => break } }
        let mut parts = vec![];
        while let Some(p) = tcx.opt_parent(m) { parts.push(kw(tcx.opt_item_name(m).unwrap_or(rustc_span::sym::empty).as_str())); m = p; }
        parts.push(self.crate_ns(d.krate));
        parts.reverse();
        parts.join(".")
    }

    /// Whether `d` belongs to a hand-written module that has no such item.
    pub fn absent(&self, d: DefId) -> bool {
        if !self.ours(d) { return false; }
        let (ns, n) = self.name(d);
        let Some(m) = self.adopted.get(&ns) else { return false };
        let n = match self.tcx.def_kind(d) { DefKind::Variant | DefKind::Ctor(..) => n.rsplit_once('.').map_or(n.clone(), |x| x.0.to_string()), _ => n };
        // Derived and trait methods are not listed by name.
        !m.contains_key(&n) && self.tcx.trait_impl_of_assoc(d).is_none()
    }

    pub fn qual(&self, d: DefId) -> String {
        let (ns, n) = self.name(d);
        if self.absent(d) { self.lacks.borrow_mut().insert(format!("{ns}.{n}")); }
        if ns == *self.cur_ns.borrow() { n } else { format!("{ns}.{n}") }
    }

    /// A runtime function by its derived name; `None` (and a request) while `rt` lacks it.
    pub fn rt_fn(&self, name: &str, sig: impl FnOnce() -> String) -> Option<String> {
        if self.rt.contains(name) { return Some(format!("rt.{name}")); }
        let mut w = self.wants.borrow_mut();
        let e = w.entry(name.to_string()).or_insert_with(|| (sig(), 0));
        e.1 += 1;
        None
    }

    pub fn is_copy(&self, t: Ty<'tcx>, env: ty::TypingEnv<'tcx>) -> bool {
        if let ty::Param(_) = t.kind() {
            if let Some(d) = self.owner.get() {
                if let Some((_, c)) = self.conv_bound(t, d) {
                    return self.is_copy(c, env);
                }
            }
        }
        match self.kind(t) {
            crate::types::K::Rc | crate::types::K::Weak | crate::types::K::Atomic => return true,
            crate::types::K::Cell | crate::types::K::Lock => {
                if let ty::Adt(_, a) = t.kind() { if let Some(u) = a.types().next() { return self.is_copy(u, env); } }
            }
            _ => {}
        }
        self.rust_copy(t, env) && !self.textual(t, 0)
    }

    pub fn rust_copy(&self, t: Ty<'tcx>, env: ty::TypingEnv<'tcx>) -> bool { self.tcx.type_is_copy_modulo_regions(env, self.tcx.erase_and_anonymize_regions(self.unbind(t))) }

    /// Plain data in Rust, but it holds borrowed text or slices, which our structs and tuples own.
    /// Whether `tr` is one of our traits that uses associated types (directly or via supertraits)
    /// or generic type parameters (which Blood 0.0.20 cannot represent polymorphically).
    pub fn trait_needs_mono(&self, tr: DefId) -> bool {
        self.trait_needs_mono_in(tr, 0)
    }

    fn trait_needs_mono_in(&self, tr: DefId, depth: usize) -> bool {
        if depth > 6 || !self.ours(tr) { return false; }
        let tcx = self.tcx;
        let has_assoc_ty = tcx.associated_items(tr).in_definition_order().any(|a| matches!(a.kind, ty::AssocKind::Type { .. }));
        let has_ty_params = tcx.generics_of(tr).own_params.iter().any(|p| p.name.as_str() != "Self" && matches!(p.kind, ty::GenericParamDefKind::Type { .. }));
        if has_assoc_ty || has_ty_params { return true; }
        for c in self.clauses(tr) {
            if let ty::ClauseKind::Trait(p) = c.kind().skip_binder() {
                if p.def_id() != tr && self.trait_needs_mono_in(p.def_id(), depth + 1) { return true; }
            }
        }
        false
    }

    /// Whether a local generic function has trait bounds or projections that require monomorphization.
    pub fn needs_mono(&self, d: DefId) -> bool {
        if !d.is_local() || !matches!(self.tcx.def_kind(d), DefKind::Fn | DefKind::AssocFn) { return false; }
        let tcx = self.tcx;
        let g = tcx.generics_of(d);
        let has_own_ty = g.own_params.iter().any(|p| p.name.as_str() != "Self" && matches!(p.kind, ty::GenericParamDefKind::Type { .. }));
        let has_parent_ty = g.parent.is_some_and(|p| tcx.generics_of(p).own_params.iter().any(|p| p.name.as_str() != "Self" && matches!(p.kind, ty::GenericParamDefKind::Type { .. })));
        if !has_own_ty && !has_parent_ty { return false; }
        for c in self.clauses(d) {
            if let ty::ClauseKind::Trait(p) = c.kind().skip_binder() {
                if self.trait_needs_mono(p.def_id()) { return true; }
            }
        }
        let sig = self.sig(d);
        sig.inputs_and_output.iter().any(|t| t.walk().any(|a| matches!(a.as_type().map(|x| x.kind()), Some(ty::Alias(_, ty::AliasTy { kind: ty::Projection { .. }, .. })))))
    }

    /// Registers a concrete monomorphized instance of a local fn or assoc const and returns its Blood path.
    pub fn request_mono(&self, d: DefId, args: ty::GenericArgs<'tcx>) -> Option<String> {
        let local = d.as_local()?;
        let args = self.tcx.erase_and_anonymize_regions(args);
        if args.has_param() || args.has_escaping_bound_vars() || args.has_non_region_infer() { return None; }
        if args.types().any(|t| t.walk().any(|a| matches!(a.as_type().map(|x| x.kind()), Some(ty::FnDef(..) | ty::Closure(..) | ty::Coroutine(..))))) { return None; }
        let env = ty::TypingEnv::fully_monomorphized();
        let mut tags: Vec<String> = vec![];
        if let Some(imp) = self.tcx.trait_impl_of_assoc(d) {
            let tr = self.tcx.impl_trait_ref(imp).instantiate_identity().skip_norm_wip();
            for t in tr.args.types() {
                let t = if t.has_param() { ty::EarlyBinder::bind(self.tcx, t).instantiate(self.tcx, args).skip_norm_wip() } else { t };
                tags.push(self.type_tag(self.norm(t, env)));
            }
        } else {
            for t in args.types() {
                tags.push(self.type_tag(self.norm(t, env)));
            }
        }
        let base = self.name(d).1.replace('.', "_");
        let sfx = if tags.is_empty() { "mono".to_string() } else { tags.join("_") };
        let mname = cap_ident(&format!("{base}__{sfx}"));
        let ns = self.mod_ns(d);
        let key = format!("{ns}.{mname}");
        if self.mono_done.borrow_mut().insert(key.clone()) {
            self.mono_queue.borrow_mut().push((local, args, mname.clone()));
        }
        Some(if ns == *self.cur_ns.borrow() { mname } else { key })
    }

    pub fn textual(&self, t: Ty<'tcx>, depth: usize) -> bool {
        if self.kind(t) == crate::types::K::Args || matches!(t.kind(), ty::FnPtr(..)) { return true; }
        let held = |t: Ty<'tcx>| matches!(t.kind(), ty::Ref(_, u, m) if !m.is_mut() && matches!(self.kind(u), crate::types::K::Str | crate::types::K::Slice)) || self.textual(t, depth + 1);
        if depth > 6 { return false; }
        match t.kind() {
            ty::Adt(a, args) if self.ours(a.did()) => a.all_fields().any(|f| { let t = f.ty(self.tcx, args).skip_norm_wip(); held(t) || self.kind(t) == crate::types::K::Opt && matches!(t.kind(), ty::Adt(_, a) if held(a.types().nth(0).unwrap())) }),
            ty::Adt(_, args) => args.types().any(|t| self.textual(t, depth + 1)),
            ty::Tuple(ts) => ts.iter().any(held),
            ty::Array(t, _) => held(t),
            _ => false,
        }
    }

    /// Whether `t` has direct or transitive interior mutability (`Cell`, `RefCell`, locks, atomics),
    /// stopping at `Rc`/`Weak` (which mutate through `cx`'s arena rather than through the handle).
    pub fn has_interior_mut(&self, t: Ty<'tcx>, depth: u8) -> bool {
        if depth > 6 { return false; }
        let k = self.kind(t);
        if matches!(k, crate::types::K::Cell | crate::types::K::Lock | crate::types::K::Atomic | crate::types::K::Once) { return true; }
        if matches!(k, crate::types::K::Rc | crate::types::K::Weak) { return false; }
        match t.kind() {
            ty::Adt(a, args) if self.ours(a.did()) => a.all_fields().any(|f| self.has_interior_mut(f.ty(self.tcx, args).skip_norm_wip(), depth + 1)),
            ty::Tuple(ts) => ts.iter().any(|u| self.has_interior_mut(u, depth + 1)),
            ty::Array(u, _) => self.has_interior_mut(u, depth + 1),
            _ => false,
        }
    }

    /// The `Deref::deref` impl method for one of our own ADT types, if any.
    pub fn deref_impl(&self, t: Ty<'tcx>) -> Option<DefId> {
        let ty::Adt(a, _) = t.kind() else { return None };
        if !self.ours(a.did()) { return None; }
        let tr = self.tcx.lang_items().deref_trait()?;
        let imp = self.tcx.all_impls(tr).find(|i| matches!(self.tcx.type_of(*i).instantiate_identity().skip_norm_wip().kind(), ty::Adt(b, _) if b.did() == a.did()))?;
        self.tcx.associated_items(imp).in_definition_order().find(|it| it.name().as_str() == "deref").map(|it| it.def_id)
    }

    /// The `Display::fmt` impl for one of our ADTs, if it implements `Display`.
    pub fn display_fmt(&self, adt: DefId) -> Option<DefId> {
        let tr = self.tcx.get_diagnostic_item(rustc_span::sym::Display)?;
        for imp in self.tcx.all_impls(tr) {
            if let ty::Adt(b, _) = self.tcx.type_of(imp).skip_binder().kind() {
                if b.did() == adt {
                    return self.tcx.associated_items(imp).in_definition_order().next().map(|i| i.def_id);
                }
            }
        }
        None
    }

    pub fn display_needs_cx(&self, adt: DefId) -> bool {
        self.display_fmt(adt).is_some_and(|d| self.needs_cx.borrow().contains(&d))
    }

    /// The field a `Deref` impl of ours only names, kept in `facts` for other crates.
    /// Prefixed with `@rc:` when the field is an `Rc`/`Arc` that must be dereferenced through its arena.
    pub fn deref_field(&self, t: Ty<'tcx>) -> Option<String> {
        let d = self.deref_impl(t)?;
        let (ns, n) = self.raw_name(d);
        let key = format!("{ns}.{n}#deref");
        if let Some(f) = self.facts.borrow().get(&key) { return match f { crate::facts::Fact::Place { tpl, .. } => Some(tpl.clone()), _ => None }; }
        let lid = d.as_local()?;
        let body = self.tcx.hir_maybe_body_owned_by(lid)?;
        let tr = self.tcx.typeck(lid);
        let val = crate::fx::Fx::unblock(body.value);
        let hir::ExprKind::AddrOf(_, _, inner) = val.kind else { return None };
        let mut x = inner;
        let mut names = vec![];
        while let hir::ExprKind::Field(b, n) = x.kind { names.push(crate::cx::field(n.as_str())); x = b; }
        let hir::ExprKind::Path(hir::QPath::Resolved(None, p)) = x.kind else { return None };
        if names.is_empty() || p.segments.last()?.ident.as_str() != "self" { return None; }
        names.reverse();
        let inner_ty = tr.expr_ty(inner);
        let rc = self.kind(inner_ty) == crate::types::K::Rc;
        if !rc && (tr.expr_adjustments(body.value).iter().any(|a| matches!(a.kind, ty::adjustment::Adjust::Deref(_)))
            || tr.expr_adjustments(inner).iter().any(|a| matches!(a.kind, ty::adjustment::Adjust::Deref(_)))
            || matches!(self.kind(inner_ty), crate::types::K::Box | crate::types::K::Weak)) {
            return None;
        }
        let f = if rc { format!("@rc:{}", names.join(".")) } else { names.join(".") };
        self.facts.borrow_mut().insert(key, crate::facts::Fact::Place { tpl: f.clone(), pre: vec![] });
        Some(f)
    }

    /// Return type of `d` normalized in its own typing environment (matching its Blood signature).
    pub fn fn_out(&self, d: DefId) -> Ty<'tcx> {
        self.norm(self.sig(d).output(), ty::TypingEnv::non_body_analysis(self.tcx, d))
    }

    /// A function whose borrowed result Blood cannot tie to an argument (`own` in a modes file): it answers a copy.
    pub fn gives_own(&self, d: DefId) -> bool {
        if self.owns.is_empty() || !self.ours(d) { return false; }
        let (ns, n) = self.raw_name(d);
        self.owns.contains(&format!("{ns}.{n}"))
    }

    pub fn owned_text(s: &str) -> String {
        let s = s.replace("view ", "");
        if let Some(x) = s.strip_prefix('[').and_then(|x| x.strip_suffix(']')) { if !x.contains(';') { return format!("Vec<{x}>"); } }
        if let Some(x) = s.strip_prefix("Option<[").and_then(|x| x.strip_suffix("]>")) { if !x.contains(';') { return format!("Option<Vec<{x}>>"); } }
        s
    }

    /// A function whose `&'static str` is its own to give away.
    pub fn gives_text(&self, d: DefId) -> bool {
        let o = self.tcx.fn_sig(d).instantiate_identity().skip_norm_wip().skip_binder().output();
        matches!(o.kind(), ty::Ref(r, u, m) if !m.is_mut() && r.is_static() && self.kind(u) == crate::types::K::Str)
    }

}

/// Every `pub fn` that `rt` defines today, by name after `rt.`.
pub fn scan_rt(dir: &std::path::Path, out: &mut HashSet<String>) {
    let Ok(rd) = std::fs::read_dir(dir) else { return };
    for e in rd.flatten() {
        let p = e.path();
        if p.is_dir() { scan_rt(&p, out); continue; }
        if p.extension().is_none_or(|x| x != "blood") || p.to_string_lossy().contains("_tests") { continue; }
        let mut ns = String::new();
        for l in std::fs::read_to_string(&p).unwrap_or_default().lines() {
            if let Some(n) = l.strip_prefix("namespace ") { ns = n.trim().trim_start_matches("rt").trim_start_matches('.').to_string(); }
            if let Some(r) = l.strip_prefix("pub struct ").or_else(|| l.strip_prefix("pub enum ")) { let n: String = r.trim_start_matches("rt.").chars().take_while(|c| c.is_alphanumeric()).collect(); out.insert(format!("type {n}")); }
            if let Some(r) = l.trim_start_matches("@inline ").strip_prefix("pub fn ") {
                let n: String = r.chars().take_while(|c| c.is_alphanumeric() || "._".contains(*c)).collect();
                let n = n.trim_start_matches("rt.").to_string();
                out.insert(if ns.is_empty() { n } else { format!("{ns}.{n}") });
            }
        }
    }
}

/// Signatures of the hand-written modules, which win over generated ones.
pub struct Lifted { pub name: String, pub caps: Vec<(String, String)>, pub text: String }

/// The `//lift` or `//alias` lines (`tag`) below `dir`.
pub fn scan_lines(dir: &std::path::Path, tag: &str, out: &mut Vec<(String, String)>) {
    for e in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        let p = e.path();
        if p.is_dir() { scan_lines(&p, tag, out); continue; }
        for l in std::fs::read_to_string(&p).unwrap_or_default().lines() { if let Some((a, b)) = l.strip_prefix(tag).and_then(|r| r.split_once(' ')) { out.push((a.to_string(), b.to_string())); } }
    }
}

pub fn scan_adopted(dir: &std::path::Path, out: &mut HashMap<String, HashMap<String, (bool, bool)>>) {
    for e in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        let p = e.path();
        if p.is_dir() { scan_adopted(&p, out); continue; }
        if p.extension().is_none_or(|x| x != "blood") || p.to_string_lossy().contains("_tests") { continue; }
        let text = std::fs::read_to_string(&p).unwrap_or_default();
        let Some(ns) = text.lines().find_map(|l| l.strip_prefix("namespace ")) else { continue };
        let m = out.entry(ns.trim().to_string()).or_default();
        let mut tr = String::new();
        for l in text.lines() {
            let l = l.strip_prefix("pub ").unwrap_or(l);
            let word = |s: &str| s.chars().take_while(|c| c.is_alphanumeric() || "._".contains(*c)).collect::<String>();
            if let Some(r) = l.strip_prefix("trait ") { tr = word(r); }
            if l.starts_with('}') { tr.clear(); }
            for k in ["struct ", "enum ", "const ", "trait "] { if let Some(r) = l.strip_prefix(k) { m.insert(word(r), (false, false)); } }
            let (name, r) = if let Some(r) = l.strip_prefix("fn ") { (word(r), r) } else if let (Some(r), false) = (l.strip_prefix("    fn "), tr.is_empty()) { (format!("{tr}.{}", word(r)), r) } else { continue };
            let head = r.split(" {").next().unwrap_or(r);
            m.insert(name, (head.contains("cx: rs.Cx"), r.contains("needs { std.sys.Host }") || std::env::var("RS2BLOOD_ROW").is_ok_and(|w| !w.is_empty() && r.contains(&format!("needs {{ {w} }}")))));
        }
    }
}
