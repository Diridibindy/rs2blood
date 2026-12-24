//! Std library calls: a table of templates, plus the shapes a template cannot say.
use crate::fx::{Fx, E, V};
use crate::types::K;
use rustc_hir as hir;
use rustc_hir::ExprKind;
use rustc_middle::ty::{self, Ty};
use rustc_span::def_id::DefId;

/// Method, template (`$0` receiver, `$1`.. arguments), flags: `v` the result is a view, `f` the
/// Blood function fails where Rust answers `None`, `=` the call is the receiver itself.
const TABLE: &[(&str, &str, &str)] = &[
    ("str::len", "$0.len()", ""), ("str::is_empty", "$0.is_empty()", ""), ("str::trim", "std.text.trim_view($0)", "v"), ("str::trim_start", "std.text.trim_start_view($0)", "v"), ("str::trim_end", "std.text.trim_end_view($0)", "v"),
    ("str::to_lowercase", "$0.lower()", ""), ("str::to_uppercase", "$0.upper()", ""), ("str::to_ascii_lowercase", "rs.ascii_lower($0)", ""), ("str::to_ascii_uppercase", "rs.ascii_upper($0)", ""),
    ("str::eq_ignore_ascii_case", "$0.eq_ignore_ascii_case($1)", ""), ("str::as_bytes", "rs.bytes($0)", "v"), ("str::is_char_boundary", "$0.is_char_boundary($1)", ""), ("str::repeat", "$0.repeat($1)", ""), ("str::is_ascii", "$0.is_ascii()", ""),
    ("str::push_str", "$0.push($1)", ""), ("str::push", "$0.push_scalar($1)", ""), ("str::clear", "$0.clear()", ""), ("str::truncate", "rs.truncate(mut $0, $1)", ""), ("str::pop", "rs.pop_char(mut $0)", ""), ("str::insert_str", "rs.insert_str(mut $0, $1, $2)", ""), ("str::insert", "rs.insert_str(mut $0, $1, rs.char_text($2))", ""), ("str::remove", "rs.remove_char(mut $0, $1)", ""), ("str::reserve", "$0.reserve($1)", ""), ("str::capacity", "$0.len()", ""),
    ("str::with_capacity", "std.text.with_capacity($1)", ""), ("str::encode_utf16", "rs.Iter.of(rs.utf16($0))", ""), ("str::split_at", "rs.split_at($0, $1)", ""), ("str::from_utf8", "rs.from_utf8($1)", ""), ("str::from_utf8_lossy", "std.text.from_utf8_lossy($1)", ""), ("str::into_bytes", "$0.as_bytes().to_vec()", ""), ("str::from_utf8_slice", "rs.from_utf8_slice($1)", ""), ("str::make_ascii_lowercase", "$0 = rs.ascii_lower($0)", ""), ("str::make_ascii_uppercase", "$0 = rs.ascii_upper($0)", ""),
    ("Path::join", "rs.path_join($0, $1)", ""), ("Path::parent", "rs.path_parent($0)", "v"), ("Path::file_name", "rs.path_file_name($0)", "v"), ("Path::file_stem", "rs.path_file_stem($0)", "v"), ("Path::extension", "rs.path_extension($0)", "v"), ("Path::with_extension", "rs.path_with_extension($0, $1)", ""), ("Path::with_file_name", "rs.path_with_file_name($0, $1)", ""), ("Path::push", "rs.path_push(mut $0, $1)", ""), ("Path::pop", "rs.path_pop(mut $0)", ""), ("Path::is_absolute", "rs.path_is_absolute($0)", ""), ("Path::components", "rs.Iter.of(rs.path_components($0))", ""), ("Path::strip_prefix", "rs.path_strip_prefix($0, $1)", "v"), ("Path::starts_with", "rs.path_starts_with($0, $1)", ""), ("Path::ends_with", "rs.path_ends_with($0, $1)", ""),
    ("Path::exists", "rs.path_exists($0)", "i"), ("Path::is_file", "rs.path_is_file($0)", "i"), ("Path::is_dir", "rs.path_is_dir($0)", "i"), ("Path::canonicalize", "rs.path_canonicalize($0)", "i"),
    ("fs::read_to_string", "rs.fs_read_to_string($1)", "i"), ("fs::read", "rs.fs_read($1)", "i"), ("fs::write", "rs.fs_write($1, $2)", "i"), ("fs::create_dir_all", "rs.fs_create_dir_all($1)", "i"), ("fs::create_dir", "rs.fs_create_dir($1)", "i"), ("fs::remove_file", "rs.fs_remove_file($1)", "i"), ("fs::remove_dir_all", "rs.fs_remove_dir_all($1)", "i"), ("fs::copy", "rs.fs_copy($1, $2)", "i"), ("fs::rename", "rs.fs_rename($1, $2)", "i"), ("env::temp_dir", "rs.temp_dir()", "i"), ("env::current_dir", "rs.current_dir()", "i"), ("env::var", "rs.env_var($1)", "i"), ("env::var_os", "rs.env_var($1).ok()", "i"), ("process::id", "rs.process_id()", "i"),
    ("Vec::new", "[]", ""), ("Vec::len", "$0.len()", ""), ("slice::len", "$0.len()", ""), ("slice::is_empty", "$0.len() == 0", "5"), ("Vec::is_empty", "$0.is_empty()", ""), ("Vec::push", "$0.push($1)", ""), ("Vec::pop", "$0.try_pop()", ""), ("Vec::clear", "$0.clear()", ""), ("Vec::truncate", "$0.truncate($1)", ""), ("Vec::insert", "rs.insert(mut $0, $1, $2)", ""), ("Vec::remove", "rs.remove(mut $0, $1)", ""), ("Vec::swap_remove", "rs.swap_remove(mut $0, $1)", ""), ("Vec::append", "rs.move_all(mut $0, $1)", ""), ("Vec::resize", "rs.resize(mut $0, $1, $2)", ""), ("Vec::reserve", "$0.reserve($1)", ""), ("Vec::shrink_to_fit", "()", ""), ("Vec::capacity", "$0.cap()", ""), ("Vec::split_off", "rs.split_off(mut $0, $1)", ""), ("Vec::dedup", "$0.dedup()", ""), ("slice::swap", "std.slice.swap(mut $0, $1, $2)", ""), ("slice::reverse", "rs.reverse_slice(mut $0)", ""), ("slice::sort", "std.slice.sort(mut $0)", ""), ("slice::sort_unstable", "std.slice.sort_unstable(mut $0)", ""), ("slice::contains", "rs.has($0, $1)", ""), ("slice::starts_with", "rs.starts($0, $1)", ""), ("slice::ends_with", "rs.ends($0, $1)", ""), ("slice::copy_from_slice", "rs.copy_from(mut $0, $1)", ""), ("slice::clone_from_slice", "rs.copy_from(mut $0, $1)", ""), ("slice::fill", "rs.fill(mut $0, $1)", ""), ("slice::binary_search", "rs.search($0, $1)", ""), ("slice::concat", "rs.concat($0)", ""),
    ("slice::sort_by", "std.slice.sort_by(mut $0, $1)", ""), ("slice::sort_unstable_by", "std.slice.sort_unstable_by(mut $0, $1)", ""), ("slice::sort_by_key", "std.slice.sort_by_key(mut $0, $1)", ""), ("slice::sort_unstable_by_key", "std.slice.sort_by_key(mut $0, $1)", ""), ("slice::sort_by_cached_key", "std.slice.sort_by_key(mut $0, $1)", ""), ("Vec::retain", "$0.retain($1)", ""), ("slice::binary_search_by", "rs.search_by($0, $1)", ""), ("slice::partition_point", "std.slice.partition_point($0, $1)", ""), ("Vec::dedup_by", "$0.dedup_by($1)", ""),
    ("VecDeque::new", "std.VecDeque.new()", ""), ("VecDeque::with_capacity", "std.VecDeque.with_capacity($1)", ""), ("VecDeque::push_back", "$0.push_back($1)", ""), ("VecDeque::push_front", "$0.push_front($1)", ""), ("VecDeque::pop_front", "$0.pop_front()", ""), ("VecDeque::pop_back", "$0.pop_back()", ""), ("VecDeque::len", "$0.len()", ""), ("VecDeque::is_empty", "$0.is_empty()", ""), ("VecDeque::clear", "$0.clear()", ""),
    ("HashMap::new", "Map.new()", ""), ("HashMap::with_capacity", "Map.with_capacity($1)", ""), ("HashMap::len", "$0.len()", ""), ("HashMap::is_empty", "$0.is_empty()", ""), ("HashMap::clear", "$0.clear()", ""), ("HashMap::contains_key", "$0.contains($1)", ""), ("HashMap::remove", "$0.remove($1)", ""), ("HashMap::shift_remove", "$0.shift_remove($1)", ""), ("HashMap::swap_remove", "$0.remove($1)", ""), ("HashMap::reserve", "$0.reserve($1)", ""), ("HashMap::get_index_of", "$0.index_of_opt($1)", ""), ("HashMap::retain", "$0.retain($1)", ""),
    ("BTreeMap::new", "std.BTreeMap.new()", ""), ("BTreeMap::len", "$0.len()", ""), ("BTreeMap::is_empty", "$0.is_empty()", ""), ("BTreeMap::clear", "$0.clear()", ""), ("BTreeMap::contains_key", "$0.contains($1)", ""), ("BTreeMap::remove", "$0.remove($1)", ""), ("BTreeMap::pop_first", "$0.pop_first()", ""), ("BTreeMap::pop_last", "$0.pop_last()", ""),
    ("HashSet::new", "Set.new()", ""), ("HashSet::with_capacity", "Set.with_capacity($1)", ""), ("HashSet::len", "$0.len()", ""), ("HashSet::is_empty", "$0.is_empty()", ""), ("HashSet::clear", "$0.clear()", ""), ("HashSet::contains", "$0.contains($1)", ""), ("HashSet::insert", "$0.insert($1)", ""), ("HashSet::remove", "$0.remove($1)", ""), ("HashSet::shift_remove", "$0.shift_remove($1)", ""), ("HashSet::retain", "$0.retain($1)", ""), ("HashSet::is_subset", "$0.is_subset($1)", ""),
    ("BTreeSet::new", "std.BTreeSet.new()", ""), ("BTreeSet::len", "$0.len()", ""), ("BTreeSet::is_empty", "$0.is_empty()", ""), ("BTreeSet::clear", "$0.clear()", ""), ("BTreeSet::contains", "$0.contains($1)", ""), ("BTreeSet::insert", "$0.insert($1)", ""), ("BTreeSet::remove", "$0.remove($1)", ""), ("BTreeSet::pop_first", "$0.pop_first()", ""),
    ("mem::take", "std.mem.take($1)", ""), ("mem::replace", "std.mem.replace($1, $2)", ""), ("mem::swap", "std.mem.swap($1, $2)", ""), ("mem::drop", "()", ""), ("cmp::min", "std.num.min($1, $2)", ""), ("cmp::max", "std.num.max($1, $2)", ""),
    ("Ordering::then", "rs.then($0, $1)", ""), ("Ordering::reverse", "rs.reverse($0)", ""), ("Ordering::is_lt", "($0 is .Less)", ""), ("Ordering::is_gt", "($0 is .Greater)", ""), ("Ordering::is_eq", "($0 is .Equal)", ""), ("Ordering::is_ne", "!($0 is .Equal)", ""), ("Ordering::is_le", "!($0 is .Greater)", ""), ("Ordering::is_ge", "!($0 is .Less)", ""),
    ("stdio::stdout", "rs.Writer.Out", ""), ("stdio::stderr", "rs.Writer.Err", ""), ("Stdout::lock", "$0", ""), ("Stderr::lock", "$0", ""),
    ("BinaryHeap::new", "rs.Heap.new()", ""), ("BinaryHeap::push", "$0.push($1)", ""), ("BinaryHeap::pop", "$0.pop()", ""), ("BinaryHeap::len", "$0.v.len()", ""), ("BinaryHeap::is_empty", "$0.v.is_empty()", ""), ("BinaryHeap::clear", "$0.v.clear()", ""), ("BinaryHeap::peek", "rs.first($0.v)", "v"),
    ("Range::is_empty", "($0.start >= $0.end)", ""),
    ("str::new", "\"\"", ""), ("RangeInclusive::new", "rs.Range { start: $1, end: $2 }", ""), ("RangeInclusive::start", "$0.start", ""), ("RangeInclusive::end", "$0.end", ""),
    ("SystemTime::now", "rs.now()", "i"), ("Timestamp::now", "rs.now()", "i"), ("Instant::now", "rs.instant()", "i"), ("Instant::elapsed", "(rs.instant() - $0)", "i"), ("SystemTime::elapsed", "rs.since(rs.now(), $0)", "i"), ("SystemTime::duration_since", "rs.since($0, $1)", ""), ("Instant::duration_since", "($0 - $1)", ""), ("Instant::saturating_duration_since", "std.num.max($0 - $1, 0)", ""), ("Duration::saturating_sub", "std.num.max($0 - $1, 0)", ""),
    ("Duration::from_nanos", "$1.to_i64()", ""), ("Duration::from_micros", "($1.to_i64() * 1000)", ""), ("Duration::from_millis", "($1.to_i64() * 1000000)", ""), ("Duration::from_secs", "($1.to_i64() * 1000000000)", ""), ("Duration::from_secs_f64", "($1 * 1000000000.0).to_i64()", ""), ("Duration::from_secs_f32", "($1.to_f64() * 1000000000.0).to_i64()", ""),
    ("Duration::as_nanos", "$0.to_u64()", ""), ("Duration::as_micros", "($0 / 1000).to_u64()", ""), ("Duration::as_millis", "($0 / 1000000).to_u64()", ""), ("Duration::as_secs", "($0 / 1000000000).to_u64()", ""), ("Duration::as_secs_f64", "($0.to_f64() / 1000000000.0)", ""), ("Duration::as_secs_f32", "($0.to_f64() / 1000000000.0).to_f32()", ""), ("Duration::subsec_nanos", "($0 % 1000000000).to_u32()", ""), ("Duration::subsec_millis", "($0 / 1000000 % 1000).to_u32()", ""), ("thread::sleep", "rs.sleep($1)", "i"),
    ("fs::read_dir", "rs.fs_read_dir($1)", "i"), ("Path::read_dir", "rs.fs_read_dir($0)", "i"), ("fs::metadata", "rs.fs_metadata($1)", "i"), ("Path::metadata", "rs.fs_metadata($0)", "i"), ("DirEntry::path", "$0.path.clone()", ""), ("DirEntry::file_name", "$0.name.clone()", ""), ("DirEntry::file_type", "Result<std.sys.FileKind, std.sys.IoError>.Ok($0.kind)", ""), ("DirEntry::metadata", "rs.fs_metadata($0.path)", "i"),
    ("FileType::is_dir", "($0 is .Dir)", ""), ("FileType::is_file", "($0 is .File)", ""), ("FileType::is_symlink", "($0 is .Symlink)", ""), ("Metadata::is_dir", "($0.kind is .Dir)", ""), ("Metadata::is_file", "($0.kind is .File)", ""), ("Metadata::len", "$0.len", ""), ("Metadata::modified", "Result<i64, std.sys.IoError>.Ok($0.modified)", ""),
    ("Weak::new", "rt.Handle.dangling()", ""),
    ("hint::black_box", "$1", ""), ("ptr::read_volatile", "$1", ""), ("Arguments::from_str", "rs.own($1)", ""), ("Error::kind", "$0.kind", ""), ("io::Error::kind", "$0.kind", ""),
];

/// Calls that answer their own receiver once borrows are gone.
const SAME: &[&str] = &["str::as_str", "str::as_ref", "str::as_mut_str", "Path::as_path", "Path::display", "Path::to_string_lossy", "Path::as_os_str", "Path::as_mut_os_str", "str::to_string_lossy", "Vec::as_slice", "Vec::as_mut_slice", "array::as_slice", "array::each_ref", "AsRef::as_ref", "AsMut::as_mut", "Borrow::borrow", "Deref::deref", "DerefMut::deref_mut", "Option::as_deref", "Option::as_deref_mut", "Option::as_ref", "Option::as_mut", "Result::as_ref", "Result::as_mut", "Cow::as_ref", "Rc::as_ref", "Arc::as_ref", "Box::as_ref", "Box::as_mut", "Path::as_ref", "Path::new", "Box::leak", "convert::identity", "Cell::into_inner", "RefCell::into_inner", "RefCell::get_mut", "Cell::get_mut", "Mutex::get_mut", "Mutex::into_inner", "PoisonError::into_inner", "Cell::new", "RefCell::new", "Mutex::new", "RwLock::new", "Cell::get", "RefCell::borrow", "RefCell::borrow_mut", "Mutex::lock", "RwLock::read", "RwLock::write", "str::into_string", "str::into_boxed_str", "slice::into_vec", "Vec::into_boxed_slice", "str::into_os_string", "Path::into_os_string", "Path::into_path_buf", "Path::to_str", "str::to_str", "AsDisplay::as_display", "AsDynError::as_dyn_error", "SystemTimeError::duration", "Rc::downgrade", "Arc::downgrade", "DirEntry::file_type_", "str::into_owned"];

fn canon(k: &str) -> String {
    let (a, b) = k.split_once("::").unwrap_or(("", k));
    let a = match a { "String" | "Cow" | "OsStr" | "OsString" => "str", "PathBuf" => "Path", "IndexMap" => "HashMap", "IndexSet" => "HashSet", "ptr" if b == "swap" => "mem", "empty" if b == "empty" => "iter", "once" if b == "once" => "iter", a => a };
    let a = if a == "Path" && matches!(b, "len" | "is_empty") { "str" } else { a };
    format!("{a}::{b}")
}

fn fill(t: &str, a: &[V]) -> String {
    let mut o = String::new();
    let b: Vec<char> = t.chars().collect();
    let mut i = 0;
    while i < b.len() {
        if b[i] == '$' && b.get(i + 1).is_some_and(|c| c.is_ascii_digit()) {
            let n = b[i + 1] as usize - '0' as usize;
            let dot = b.get(i + 2) == Some(&'.') || b.get(i + 2) == Some(&' ') && !matches!(b.get(i + 3), Some('=')) ;
            o.push_str(&a.get(n).map(|v| if dot { v.post() } else { v.s.clone() }).unwrap_or_default());
            i += 2;
            continue;
        }
        o.push(b[i]);
        i += 1;
    }
    o
}

struct Call<'tcx> { d: DefId, recv: Option<E<'tcx>>, args: &'tcx [hir::Expr<'tcx>], inputs: Vec<Ty<'tcx>>, e: E<'tcx>, typed: bool }

impl<'tcx> Call<'tcx> {
    /// Argument `i` (receiver not counted), passed the way the std signature takes it.
    fn arg(&self, f: &mut Fx<'_, 'tcx>, i: usize) -> V {
        let w = self.inputs.get(i + self.recv.is_some() as usize).copied();
        let a = &self.args[i];
        // `impl AsRef<Path>` only looks.
        if let Some(("", to)) = w.and_then(|w| f.cx.conv_bound(w, self.d)) { let x = crate::pat::strip(f, a); let v = f.op(x, true); return if f.k(to) == K::Slice && f.k(f.ety(x)) == K::Str { V::atom(format!("rs.bytes({})", v.s)) } else { v }; }
        { let s = crate::call::arg_in(f, a, w, None); V::bin(s, 1) }
    }
    fn r(&self) -> E<'tcx> { self.recv.unwrap_or_else(|| &self.args[0]) }
}

fn c128(inputs: &[Ty<'_>], out: Ty<'_>) -> bool { inputs.iter().any(|t| crate::expr::wide(t.peel_refs())) || crate::expr::wide(out) }

pub fn call<'tcx>(f: &mut Fx<'_, 'tcx>, e: E<'tcx>, d: DefId, k: &str, recv: Option<E<'tcx>>, args: &'tcx [hir::Expr<'tcx>], typed: bool) -> V {
    let unused = std::mem::take(&mut f.unused);
    let tcx = f.cx.tcx;
    let inputs: Vec<Ty<'tcx>> = f.cx.sig(d).inputs().to_vec();
    // `Trait::method(x, ..)` reads like `x.method(..)`.
    let (recv, args) = if recv.is_none() && !args.is_empty() && (tcx.trait_of_assoc(d).is_some() && tcx.associated_item(d).is_method() || tcx.inherent_impl_of_assoc(d).is_some() && tcx.associated_item(d).is_method()) { (Some(&args[0]), &args[1..]) } else { (recv, args) };
    if c128(&inputs, f.ety(e)) && ["wrapping_", "overflowing_", "saturating_", "checked_", "carrying_", "widening_", "leading_", "count_zeros", "swap_bytes", "reverse_bits", "rotate_", "_bytes", "isqrt"].iter().any(|m| k.contains(m)) { return f.todo(&format!("128-bit {}", k.rsplit("::").next().unwrap()), e); }
    if crate::slot::opt_mut(f, e) && !f.cx.ours(d) && !k.ends_with("::downcast_mut") && crate::slot::slot_probe(f, e) {
        // `v.get_mut(i)` handed on as `Option<&mut T>`.
        if let Some(sl) = crate::slot::slot(f, e) {
            let u = payload(f.ety(e), 0);
            if let Some(s) = u.and_then(|u| crate::iter::slice_of(&V { seq: sl.seq, ..V::place(sl.place.clone()) }, u)) {
                let ts = f.ty(f.ety(e));
                let n = f.t("got");
                f.emit(format!("let {n}: {ts} = .None"));
                let pre = sl.pre.iter().map(|l| format!("{l}\n")).collect::<String>();
                let c = match sl.test { crate::pat::Test::Bool(b) => b, crate::pat::Test::Some(x, i) => format!("{x} is .Some({i})") };
                f.emit(format!("if {c} {{\n{pre}{n} = .Some({s})\n}}"));
                return V::place(n);
            }
        }
    }
    let c = Call { d, recv, args, inputs, e, typed };
    let k = canon(k);
    let t = f.ety(e);
    if let Some(v) = special(f, &c, &k, unused) { return v; }
    if SAME.contains(&k.as_str()) {
        let r = c.r();
        let x = crate::pat::strip(f, r);
        let v = f.ex(x, typed);
        // `Option<Rc<T>>` to `Option<&T>`.
        if k == "Option::as_deref" { if let Some(u) = payload(f.ety(x), 0).filter(|u| f.k(u.peel_refs()) == K::Rc) {
            let a = f.cx.arena(u.peel_refs(), f.env);
            return V::bin(format!("match {} {{\n.Some(x) => .Some(cx.{a}.at(x))\n.None => .None\n}}", v.s), 0).viewed();
        } }
        // `Option<Box<T>>` to `Option<&T>`.
        if k == "Option::as_deref" { if let Some(u) = payload(f.ety(x), 0).filter(|u| f.k(u.peel_refs()) == K::Box && f.ty(u.peel_refs()).starts_with("Vec<")) {
            return V::atom(format!("rs.opt_box({})", v.s)).viewed();
        } }
        if stored_mut(f, x, &k) { return V::atom(format!("rs.opt_front({})", v.s)).viewed(); }
        // `Option<T>` in place to `Option<&T>`.
        if k == "Option::as_deref" && payload(t, 0).is_some_and(|u| matches!(u.kind(), ty::Ref(_, u, _) if matches!(u.kind(), ty::Slice(_)))) && payload(f.ety(x), 0).is_some_and(|u| f.k(u) == K::Vec) { return V::atom(format!("rs.opt_items({})", v.s)); }
        if matches!(k.as_str(), "Option::as_ref" | "Option::as_deref") && payload(t, 0).is_some_and(|u| f.ty(u).starts_with("view ")) && payload(f.ety(x), 0).is_some_and(|u| !u.is_ref()) { return if v.s.contains(['[', '(']) || v.view { V::atom(format!("rs.opt_view({})", v.s)) } else { V::bin(format!("match {} {{\n.Some(x) => .Some(x)\n.None => .None\n}}", v.s), 0) }; }
        if matches!(k.as_str(), "AsRef::as_ref" | "Rc::as_ref" | "Arc::as_ref" | "Deref::deref") && matches!(f.k(f.ety(x)), K::Rc) { let a = f.cx.arena(f.ety(x).peel_refs(), f.env); return V::place(format!("cx.{a}.at({})", v.s)).viewed(); }
        if matches!(k.as_str(), "Path::to_str" | "str::to_str") { return V { view: true, ..V::atom(format!("Option<view str>.Some({})", v.s)) }; }
        return v;
    }
    // A closure call is written out in place, which needs a plain name or field to work on.
    if matches!(k.as_str(), "Vec::retain") { if let Some(r) = recv { let v = V::atom(crate::call::recv_text(f, r, c.inputs[0])); if v.s.contains(['[', '(']) { let a = c.arg(f, 0); return V::atom(format!("rs.retain(mut {}, {})", v.s, a.at(1))); } let a = c.arg(f, 0); return V::atom(fill("$0.retain($1)", &[v, a])); } }
    if matches!(k.as_str(), "Duration::from_secs" | "Duration::from_millis" | "Duration::from_micros") {
        if let ExprKind::Lit(l) = Fx::unblock(&args[0]).kind { if let rustc_ast::LitKind::Int(n, _) = l.node {
            let by = match k.as_str() { "Duration::from_secs" => 1_000_000_000, "Duration::from_millis" => 1_000_000, _ => 1000 };
            if let Some(n) = i64::try_from(n.get()).ok().and_then(|n| n.checked_mul(by)) { return V::atom(format!("{n}i64")); }
        } }
    }
    let row = TABLE.iter().find(|r| r.0 == k).or_else(|| { let m = k.split_once("::").map(|x| x.1).unwrap_or(""); let base = match f.k(recv.map(|r| f.ety(r)).unwrap_or(t)) { K::Str => "str", K::Vec if k.starts_with("slice") => "Vec", _ => return None }; TABLE.iter().find(|r| r.0 == format!("{base}::{m}")) });
    if let Some(&(_, tpl, fl)) = row {
        let mut vs = vec![V::default()];
        if let Some(r) = recv { vs[0] = V::atom(crate::call::recv_text(f, r, c.inputs[0])); if vs[0].s.contains(' ') && !vs[0].s.ends_with(')') { vs[0].p = 0; } }
        for i in 0..args.len() { let v = c.arg(f, i); vs.push(v); }
        if fl == "i" { f.cx.io_used.set(true); }
        // Read through a writable view of a map's values, a list has to say that it is only looked at.
        if tpl.starts_with("rs.") && !tpl.contains("mut $0") && vs[0].s.starts_with("vals_t") && vs[0].s.ends_with(']') && recv.is_some_and(|r| f.k(f.aty(r).peel_refs()) == K::Vec || f.k(f.ety(r)) == K::Vec) { vs[0] = V::atom(format!("{}.view_of()", vs[0].s)); }
        let s = fill(tpl, &vs);
        // An empty container needs its type when nothing else says it.
        let s = if !typed && (s == "[]" || s.ends_with(".new()")) { let ts = f.ty(t); if s == "[]" { format!("{ts}.new()") } else { format!("{ts}.new()") } } else { s };
        return V { p: if fl == "5" { 5 } else if s.contains(" = ") && s.starts_with(&vs[0].s) && !vs[0].s.is_empty() && tpl.starts_with("$0 =") { 0 } else { 100 }, view: fl == "v", ..V::atom(s) };
    }
    let name = k.replace("::", "_").to_lowercase();
    let name = if let Some(t) = glam(f, &k, recv) { t } else { name };
    let mut ats = vec![];
    if let Some(r) = recv { ats.push(f.aty(r)); }
    for a in args { ats.push(f.aty(a)); }
    if !f.cx.rt.contains(&name) {
        return f.want(&name, vec![], &ats, t, e);
    }
    let mut vs = vec![];
    if let Some(r) = recv { vs.push(crate::call::recv_text(f, r, c.inputs[0])); }
    for i in 0..args.len() { let v = c.arg(f, i); vs.push(v.s); }
    f.want(&name, vs, &ats, t, e)
}

/// glam's types keep their method names in `rt`.
fn glam<'tcx>(f: &Fx<'_, 'tcx>, k: &str, _r: Option<E<'tcx>>) -> Option<String> {
    let (a, b) = k.split_once("::")?;
    let _ = f;
    if !matches!(a, "Vec2" | "Vec3" | "Vec4" | "Quat" | "Mat3" | "Mat4") { return None; }
    Some(format!("{a}.{b}"))
}

fn own_v2<'tcx>(f: &Fx<'_, 'tcx>, v: V, t: Ty<'tcx>) -> String { crate::iter::own_v(f, &v, t) }

fn payload<'tcx>(t: Ty<'tcx>, i: usize) -> Option<Ty<'tcx>> { if let ty::Adt(_, a) = t.peel_refs().kind() { a.types().nth(i) } else { None } }

/// The name a closure gives its parameter, or a fresh one.
fn pname<'tcx>(f: &mut Fx<'_, 'tcx>, c: Option<E<'tcx>>, base: &str) -> String {
    if let Some(ExprKind::Closure(c)) = c.map(|c| Fx::unblock(c).kind) {
        let b = f.cx.tcx.hir_body(c.body);
        if let Some(p) = b.params.first() { let mut p = p.pat; while let hir::PatKind::Ref(q, ..) = p.kind { p = q; } if let hir::PatKind::Binding(_, _, n, None) = p.kind { return f.cx.var_name(n.as_str()); } }
    }
    f.t(base)
}

/// `match opt { .Some(x) => some(x) .None => none }`, over lookups by `&mut` too.
/// `place.as_mut().map(|x| S { f: x, .. })`: the payload is lent for as long as the result lives, if there is one.
fn opt_lent<'a, 'tcx>(f: &mut Fx<'a, 'tcx>, r: E<'tcx>, c: E<'tcx>) -> Option<V> {
    let ExprKind::MethodCall(m, x, [], _) = Fx::unblock(r).kind else { return None };
    if m.ident.as_str() != "as_mut" { return None; }
    let ExprKind::Closure(cl) = Fx::unblock(c).kind else { return None };
    let xt = f.ety(x);
    if f.cx.kind(xt) != K::Opt { return None; }
    let pt = payload(xt, 0)?;
    let body = f.cx.tcx.hir_body(cl.body);
    if pt.is_ref() || !f.borrowy(f.ety(body.value)) || f.ety(body.value).is_ref() { return None; }
    let p = f.op(x, false);
    if !p.place { return None; }
    let (l, mark) = (f.t("lent"), f.t("mark"));
    let was = f.lent_mark.replace((mark.clone(), l.clone(), None));
    let (nl, no) = (f.lines.len(), f.opens.len());
    let v = f.nested(|f| { let v = crate::call::apply(f, cl, vec![V::place(mark.clone())]); V::atom(format!(".Some({})", v.at(1))) });
    let got = std::mem::replace(&mut f.lent_mark, was)?.2;
    if got.is_none() || uses(&v.s, &mark) || f.lines.len() != nl || f.opens.len() != no { f.lines.truncate(nl); while f.opens.len() > no { f.forget(f.opens.len() - 1); } return None; }
    let ts = f.ty(pt);
    match got.unwrap() {
        Some((ds, var)) => {
            f.emit(format!("let {l}: Vec<{ds}> = match std.mem.replace(mut {}, .None) {{\n.Some(x) => [{ds}.{var}([move x])]\n.None => []\n}}", p.s));
            f.opened(l.clone(), format!("if {l}.len() > 0 {{\nmatch rs.back(move {l}) {{\n.{var}(v) => {} = .Some(rs.back(move v))\n_ => rt.panic(\"payload\")\n}}\n}}", p.s));
        }
        None => {
            if crate::lend::is_slice(&ts) { f.emit(format!("let {l}: Vec<{ts}> = rs.opt_sl(mut {})", p.s)); return Some(V { seq: 0, ..V::bin(format!("if {l}.len() > 0 {{\n{}\n}} else {{\n.None\n}}", inner(&v.s).replace(&format!("{l}[0]"), &format!("{l}[0][0]"))), 0) }); }
            f.emit(format!("let {l}: Vec<{ts}> = rs.opt_vec(std.mem.replace(mut {}, .None))", p.s));
            f.opened(l.clone(), format!("if {l}.len() > 0 {{\n{} = .Some(rs.back(move {l}))\n}}", p.s));
        }
    }
    Some(V { seq: 0, ..V::bin(format!("if {l}.len() > 0 {{\n{}\n}} else {{\n.None\n}}", inner(&v.s)), 0) })
}

fn opt<'a, 'tcx>(f: &mut Fx<'a, 'tcx>, r: E<'tcx>, name: Option<E<'tcx>>, some: impl FnOnce(&mut Fx<'a, 'tcx>, V) -> V, none: impl FnOnce(&mut Fx<'a, 'tcx>) -> V) -> V {
    if crate::slot::slot_probe(f, r) {
        if let Some(sl) = crate::slot::slot(f, r) {
            let a = f.nested(|f| { f.lines.extend(sl.pre); some(f, V { seq: sl.seq, ..V::place(sl.place) }) });
            let b = f.nested(none);
            let c = match sl.test { crate::pat::Test::Bool(b) => b, crate::pat::Test::Some(x, i) => format!("{x} is .Some({i})") };
            return V::bin(format!("if {c} {{\n{}\n}} else {{\n{}\n}}", inner(&a.s), inner(&b.s)), 0);
        }
    }
    let (v, pt) = scrut(f, r);
    let n = pname(f, name, "x");
    let view = pt.is_some_and(|t| f.ty(t).starts_with("view ")) || v.view;
    let loans_before = f.opens.len();
    let lines_before = f.lines.len();
    let a = f.nested(|f| some(f, V { view, ..V::place(n.clone()) }));
    if f.opens.len() > loans_before && f.lines[lines_before..].iter().any(|l| uses(l, &n)) {
        f.lines.truncate(lines_before);
        while f.opens.len() > loans_before { f.forget(f.opens.len() - 1); }
        if let Some(c) = name { if let Some(v) = opt_lent(f, r, c) { return v; } }
        return f.todo("mutable reference escaping Option arm", r);
    }
    let b = f.nested(none);
    let n = if uses(&a.s, &n) { n } else { "_".into() };
    // The payload of an option in place has its plain type, as a literal does.
    // So has what a kept iterator over text answers.
    let own = v.s.ends_with(".next()") || !std::ptr::eq(crate::pat::strip(f, r), Fx::unblock(r)) && payload(f.ety(crate::pat::strip(f, r)), 0).is_some_and(|t| !t.is_ref());
    let (a, b) = if own && b.s.starts_with('"') { (a, b) } else { level(a, b) };
    let rx = crate::pat::strip(f, r);
    let use_asr = !std::ptr::eq(rx, Fx::unblock(r)) && (a.view || view && !a.s.contains("rs.own(") && !a.s.contains(".clone()") && a.s.contains(".Some(")) && f.k(f.ety(rx)) == K::Opt && payload(f.ety(rx), 0).is_some_and(|u| !u.is_ref()) && !v.s.starts_with("move ");
    let scr = if use_asr { format!("rs.asr({})", v.s) } else { v.s };
    V { view: a.view, ..V::bin(format!("match {scr} {{\n.Some({n}) => {}\n.None => {}\n}}", a.at(0), b.at(0)), 0) }
}

pub fn uses(s: &str, n: &str) -> bool {
    let b = s.as_bytes();
    let w = |c: u8| c.is_ascii_alphanumeric() || c == b'_';
    s.match_indices(n).any(|(i, _)| (i == 0 || !w(b[i - 1])) && (i + n.len() >= b.len() || !w(b[i + n.len()])))
}

/// A match with a borrowed arm and a literal one needs both to say `view`.
fn level(a: V, b: V) -> (V, V) {
    // Nothing gives a panic its type beside `()`.
    let unit = |x: &V| x.s == "()" || x.s.is_empty() || x.s.ends_with("\n()\n}");
    let typed = |x: V, o: &V| if x.s.starts_with("rt.panic(") && unit(o) { V { s: x.s.replacen("rt.panic(", "rt.panic<()>(", 1), ..x } } else { x };
    let (a, b) = { let a2 = typed(a, &b); let b = typed(b, &a2); (a2, b) };
    let fix = |x: V| if x.s.starts_with('"') || x.p == 100 && x.place && !x.view { V::atom(format!("rs.text({})", x.s)).viewed() } else { x };
    if a.view && !b.view { (a, fix(b)) } else if b.view && !a.view { (fix(a), b) } else { (a, b) }
}

fn inner(s: &str) -> &str { if let Some(x) = s.strip_prefix("{\n") { if let Some(y) = x.strip_suffix("\n}") { return y; } } s }

/// A `match` or `if` that answers an option, bound to a typed name before it is taken apart.
pub fn named<'tcx>(f: &mut Fx<'_, 'tcx>, v: V, t: Ty<'tcx>) -> V {
    if v.p != 0 || !matches!(f.k(t), K::Opt | K::Res) || t.is_ref() || v.s.starts_with("try ") { return v; }
    let ts = f.ty(t);
    // The right side of `&&` has no line of its own.
    if f.no_let { return V::atom(format!("rs.typed<{ts}>({})", v.s)); }
    let n = f.t("of");
    f.emit(format!("let {n}: {ts} = {}", v.s));
    if f.copy(t) || ts.contains("view ") { V::place(n) } else { V { s: format!("move {n}"), p: 5, ..V::default() } }
}

/// The same without a name.
fn typed_v<'tcx>(f: &Fx<'_, 'tcx>, v: V, t: Ty<'tcx>) -> V { if v.p != 0 || !matches!(f.k(t), K::Opt | K::Res) || v.s.starts_with("try ") { return v; } V { view: v.view, ..V::atom(format!("rs.typed<{}>({})", f.ty(t).trim_start_matches("view "), v.s)) } }

/// `as_ref` or `as_deref` of an `Option<&mut T>`: the payload is a one-item slice here.
pub fn stored_mut<'tcx>(f: &Fx<'_, 'tcx>, x: E<'tcx>, k: &str) -> bool {
    matches!(k, "Option::as_ref" | "Option::as_deref") && payload(f.ety(x).peel_refs(), 0).is_some_and(|u| u.ref_mutability().is_some_and(|m| m.is_mut()) && !matches!(u.peel_refs().kind(), ty::Slice(_) | ty::Str))
}

/// A scrutinee, moved when the Rust call consumed a named place.
fn scrut<'tcx>(f: &mut Fx<'_, 'tcx>, r: E<'tcx>) -> (V, Option<Ty<'tcx>>) {
    let x = crate::pat::strip(f, r);
    let stripped = !std::ptr::eq(x, Fx::unblock(r));
    let t = f.ety(x);
    let v = f.op(x, false);
    let pt = payload(f.ety(r), 0);
    if let ExprKind::MethodCall(_, q, [], _) = Fx::unblock(r).kind { if std::ptr::eq(crate::pat::strip(f, q), x) && f.tr.type_dependent_def_id(Fx::unblock(r).hir_id).is_some_and(|d| stored_mut(f, x, &f.cx.short(d))) { return (V { p: 1, view: true, ..V::atom(format!("rs.opt_front({})", v.s)) }, pt); } }
    let mv = v.place && !stripped && !f.copy(t) && !t.is_ref() && !v.view && !(f.cx.rust_copy(t, f.env) && v.s.contains('.'));
    let s = if mv { format!("move {}", v.s) } else { v.at(1) };
    if v.p == 0 && !v.s.starts_with("try ") && !t.is_ref() && matches!(f.k(t), K::Opt | K::Res) { return (V { p: 1, view: v.view && stripped, ..named(f, v, t) }, pt); }
    (V { s, p: 1, view: v.view && stripped, ..V::default() }, pt)
}

fn res<'a, 'tcx>(f: &mut Fx<'a, 'tcx>, r: E<'tcx>, name: Option<E<'tcx>>, ok: impl FnOnce(&mut Fx<'a, 'tcx>, V) -> V, err: impl FnOnce(&mut Fx<'a, 'tcx>, V) -> V) -> V {
    let (v, pt) = scrut(f, r);
    let n = pname(f, name, "x");
    let view = pt.is_some_and(|t| f.ty(t).starts_with("view "));
    let unit = pt.is_some_and(|t| t.is_unit());
    let a = f.nested(|f| ok(f, if unit { V::atom("()") } else { V { view, ..V::place(n.clone()) } }));
    let en = f.t("err");
    let b = f.nested(|f| err(f, V::place(en.clone())));
    let b = match pt { Some(t) if b.s.starts_with("rt.panic(") && !view && !unit && a.s.trim_start_matches("move ") == n => { let ts = f.ty(t); if ts.contains("view ") || ts.starts_with('[') { b } else { V { s: b.s.replacen("rt.panic(", &format!("rt.panic<{ts}>("), 1), ..b } } } _ => b };
    let (n, en) = (if uses(&a.s, &n) { n } else { "_".into() }, if uses(&b.s, &en) { en } else { "_".into() });
    let (a, b) = level(a, b);
    V { view: a.view, ..V::bin(format!("match {} {{\n.Ok({n}) => {}\n.Err({en}) => {}\n}}", v.s, a.at(0), b.at(0)), 0) }
}

fn mv<'tcx>(f: &Fx<'_, 'tcx>, v: V, t: Option<Ty<'tcx>>) -> V { if let Some(s) = t.and_then(|t| crate::iter::slice_of(&v, t)) { return V::atom(s); } if v.place && !v.view && t.is_some_and(|t| !f.copy(t) && !t.is_ref()) { if f.cx.rust_copy(t.unwrap(), f.env) { return V::atom(crate::call::own(&v)); } V::bin(format!("move {}", v.s), 1) } else { v } }
fn opt_prefix<'tcx>(f: &Fx<'_, 'tcx>, t: Ty<'tcx>, typed: bool) -> String {
    if typed { return String::new(); }
    let ts = f.ty(t);
    if ts.starts_with("Option<") && !ts.contains("view ") { ts } else { String::new() }
}
fn some_of_t(pfx: &str, v: V) -> V { V { view: v.view, ..V::atom(format!("{pfx}.Some({})", v.s)) } }

/// A zero value: `T::default()`.
pub fn default_of<'tcx>(f: &mut Fx<'_, 'tcx>, t: Ty<'tcx>) -> String {
    let t = f.cx.norm(t, f.env);
    match t.kind() {
        ty::Bool => "false".into(), ty::Int(_) | ty::Uint(_) | ty::Char => "0".into(), ty::Float(_) => "0.0".into(),
        _ if f.k(t) == K::Nanos => "0".into(),
        ty::Tuple(ts) => format!("({})", ts.iter().map(|t| default_of(f, t)).collect::<Vec<_>>().join(", ")),
        ty::Param(p) => format!("std.Default.default<{}>()", p.name),
        ty::Array(_, n) if n.try_to_target_usize(f.cx.tcx) == Some(0) => "[]".into(),
        ty::Array(x, n) if !f.copy(x) => { let d = default_of(f, x); format!("[{}]", vec![d; n.try_to_target_usize(f.cx.tcx).unwrap_or(0) as usize].join(", ")) }
        ty::Array(x, n) => format!("[{}; {}]", default_of(f, x), n.try_to_target_usize(f.cx.tcx).unwrap_or(0)),
        _ => match f.k(t) { K::Str => "\"\"".into(), K::Vec | K::Slice | K::Once => "[]".into(), K::Opt => ".None".into(), K::Map => "Map.new()".into(), K::Set => "Set.new()".into(), K::Deque => "std.VecDeque.new()".into(), K::BMap => "std.BTreeMap.new()".into(), K::BSet => "std.BTreeSet.new()".into(), K::Phantom => "()".into(), K::Weak => "rt.Handle.dangling()".into(), K::Rc => { let u = payload(t, 0).unwrap(); let a = f.cx.arena(t, f.env); format!("cx.{a}.insert({})", default_of(f, u)) } K::Atomic => if matches!(t.kind(), ty::Adt(a, _) if f.cx.tcx.item_name(a.did()).as_str() == "AtomicBool") { "false".into() } else { "0".into() }, K::Cell | K::Lock => { let u = payload(t, 0).unwrap(); default_of(f, u) } _ => { if let ty::Adt(a, _) = t.kind() { if let Some(d) = f.cx.tcx.get_diagnostic_item(rustc_span::sym::Default).and_then(|tr| f.cx.tcx.all_impls(tr).find(|i| matches!(f.cx.tcx.type_of(*i).skip_binder().kind(), ty::Adt(b, _) if a == b))).and_then(|i| f.cx.tcx.associated_items(i).in_definition_order().next()) { let (c, io) = (f.cx.needs_cx.borrow().contains(&d.def_id), f.cx.needs_io.borrow().contains(&d.def_id)); if c || io { return format!("{}.default_({})", f.ty(t), if c { "mut cx" } else { "" }); } } } format!("{}.default()", f.ty(t)) } },
    }
}

/// A name alone: what it holds may be a `Vec` although Rust calls it a slice.
fn plain(s: &str) -> bool { s.chars().all(|c| c.is_alphanumeric() || c == '_') }

pub fn clone_v<'tcx>(f: &Fx<'_, 'tcx>, v: V, t: Ty<'tcx>) -> V {
    let t = f.cx.norm(t, f.env).peel_refs();
    if f.copy(t) || matches!(f.k(t), K::Rc | K::Weak) { return V { place: false, ..v }; }
    if f.k(t) == K::Str { return V::atom(crate::call::own_str(&v)); }
    if matches!(t.kind(), ty::Slice(_)) { return V::atom(format!("{}{}", v.post(), if plain(&v.s) { "[..].to_vec()" } else { ".to_vec()" })); }
    V::atom(crate::call::own(&v))
}

fn int_name(t: Ty<'_>) -> &'static str { crate::lit::suffix(t) }

fn special<'a, 'tcx>(f: &mut Fx<'a, 'tcx>, c: &Call<'tcx>, k: &str, unused: bool) -> Option<V> {
    let (h, m) = k.split_once("::")?;
    let (e, args, typed) = (c.e, c.args, c.typed);
    let t = f.ety(e);
    let bare = |f: &mut Fx<'a, 'tcx>, r: E<'tcx>| { let x = crate::pat::strip(f, r); f.op(x, false) };
    // Iterators.
    let raw_iter = std::mem::take(&mut f.raw_iter);
    if !raw_iter && (h == "Iterator" || h == "DoubleEndedIterator" || h == "ExactSizeIterator" || h == "Peekable" || k == "IntoIterator::into_iter" || f.k(t) == K::Iter && c.recv.is_some() && !matches!(h, "Path") && !k.starts_with("iter::")) {
        if let Some(v) = crate::iter::sink(f, m, c.r(), args, e, typed) { return Some(v); }
    }
    if k == "Extend::extend" || k == "Vec::extend_from_slice" {
        let r = c.r();
        let rt = f.ety(r).peel_refs();
        let o = crate::slot::base(f, r);
        let a = crate::pat::strip(f, &args[0]);
        let at = f.ety(a);
        if f.k(rt) == K::Vec && matches!(f.k(at), K::Vec | K::Slice | K::Array) {
            let et = payload(rt, 0)?;
            let whole = k.starts_with("Vec") || f.ety(&args[0]).is_ref();
            if whole { let v = f.ex(a, true); return Some(V::atom(format!("rs.append{}(mut {o}, {})", if f.copy(et) { "_c" } else { "" }, v.s))); }
            if f.k(at) == K::Vec { let v = f.val(a, true); return Some(V::atom(format!("{o}.append_move({v})"))); }
        }
        return Some(crate::iter::extend(f, &o, rt, &args[0], e));
    }
    match k {
        // Cloning and conversion.
        "Clone::clone" => { let r = c.r(); let x = crate::pat::strip(f, r); let v = f.ex(x, typed); let v = v; let t = f.ety(x); return Some(clone_v(f, v, t)); }
        "ToOwned::to_owned" | "str::to_owned" | "Path::to_path_buf" | "Path::to_owned" | "str::to_os_string" | "str::into_owned" if f.k(t) == K::Str || f.k(t) == K::Vec => {
            let r = c.r();
            let x = crate::pat::strip(f, r);
            let v = f.ex(x, true);
            // `Cow::into_owned` on a fresh value has nothing left to copy.
            if k == "str::into_owned" && !v.place && !v.view { return Some(v); }
            return Some(clone_v(f, v, f.ety(x)));
        }
        "Clone::clone_from" => { let l = f.lhs(c.r()); let x = crate::pat::strip(f, &args[0]); let v = f.ex(x, true); let v = if v.place || v.view { clone_v(f, v, f.ety(x)) } else { v }; return Some(V::bin(format!("{l} = {}", v.s), 0)); }
        "ToString::to_string" => {
            let x = crate::pat::strip(f, c.r());
            let xt = f.ety(x).peel_refs();
            let v = f.ex(x, xt.is_char());
            return Some(match xt.kind() {
                ty::Int(_) | ty::Uint(_) | ty::Bool => V::atom(format!("\"${{{}}}\"", v.s)),
                ty::Float(q) => V::atom(format!("rs.{}_text({})", q.name_str(), v.s)),
                ty::Char => if v.s.starts_with('\'') { let s = v.s.trim_matches('\''); V::atom(format!("\"{}\"", if s == "\"" { "\\\"" } else if s == "$" { "$$" } else if s == "\\'" { "'" } else { s })) } else { V::atom(format!("rs.char_text({})", v.s)) },
                _ if matches!(f.k(xt), K::Str | K::Args) || f.ty(xt) == "str" => V::atom(crate::call::own_str(&v)),
                ty::Param(_) => V::atom(format!("std.text.show({})", v.s)),
                _ if f.k(xt) == K::IoError => V::atom(format!("rs.io_text({})", v.s)),
                ty::Adt(a, _) if f.cx.ours(a.did()) => V::atom(format!("{}.to_text({})", v.post(), if f.cx.display_needs_cx(a.did()) { "mut cx" } else { "" })),
                _ => return None,
            });
        }
        "Into::into" | "From::from" | "TryFrom::try_from" | "TryInto::try_into" => {
            let r = c.recv.unwrap_or_else(|| &args[0]);
            let from = f.aty(r);
            if k.starts_with("Try") {
                let to = payload(t, 0)?;
                if from.is_integral() && to.is_integral() { let v = f.op(r, false); let s = int_name(from); let w = if s.starts_with('i') { "i" } else { "u" }; let v = if s.ends_with("64") { v.s } else { format!("{}.to_{w}64()", v.post()) }; return Some(V::atom(format!("rs.{}_try_{w}({v})", int_name(to)))); }
                if to.is_char() { let v = f.op(r, true); return Some(V::atom(format!("rs.char_from_u32({}).ok_or(\"converted integer out of range for `char`\")", v.s))); }
                return None;
            }
            if f.k(t) == K::Vec && crate::expr::is_blood_vec(f, r) {
                let x = crate::pat::strip(f, r);
                let v = f.ex(x, true);
                return Some(V::atom(if from.is_ref() { format!("{}.clone()", v.post()) } else { v.s }));
            }
            let v = f.val(r, true);
            return Some(V::bin(convert(f, &v, from, t, e), 1));
        }
        "Default::default" => { let s = default_of(f, t); return Some(V::atom(if typed { s } else if s == "[]" || s.ends_with(".new()") { format!("{}.new()", f.ty(t)) } else if s.parse::<f64>().is_ok() { format!("{s}{}", int_name(t)) } else { s })); }
        "Range::contains" | "RangeInclusive::contains" | "RangeFrom::contains" | "RangeTo::contains" | "RangeToInclusive::contains" => {
            let r = crate::pat::strip(f, c.r());
            let x = bare(f, &args[0]);
            let (lo, hi) = f.bounds(r)?;
            let simple = x.s.chars().all(|c| c.is_alphanumeric() || "._".contains(c));
            let x = if simple || lo.is_none() || hi.is_none() { x } else { let n = f.t("x"); f.emit(format!("let {n} = {}", x.at(1))); V::place(n) };
            let incl = h.ends_with("Inclusive");
            let mut o = vec![];
            if let Some(l) = lo { o.push(format!("{} >= {}", x.at(7), l.at(7))); }
            if let Some(l) = hi { o.push(format!("{} {} {}", x.at(7), if incl { "<=" } else { "<" }, l.at(7))); }
            return Some(V::bin(o.join(" && "), if o.len() > 1 { 3 } else { 6 }));
        }
        // Comparison.
        "PartialEq::eq" | "PartialEq::ne" => {
            let (a, b) = (crate::pat::strip(f, c.r()), crate::pat::strip(f, &args[0]));
            let (ta, tb) = (f.ety(a).peel_refs(), f.ety(b).peel_refs());
            if ta != tb {
                if let ty::Adt(ad, _) = ta.kind() {
                    if f.cx.ours(ad.did()) {
                        let nargs = f.inst_args(f.tr.node_args(e.hir_id));
                        if let Ok(Some(inst)) = ty::Instance::try_resolve(f.cx.tcx, f.env, c.d, nargs) {
                            if f.cx.ours(inst.def_id()) {
                                let va = f.ex(a, false);
                                let vb = f.op(b, false);
                                let meth = f.cx.name(inst.def_id()).1.rsplit('.').next().unwrap().to_string();
                                let call = format!("{}.{meth}({})", va.post(), vb.s);
                                return Some(if m == "ne" { V::bin(format!("!{call}"), 90) } else { V::atom(call) });
                            }
                        }
                    }
                }
            }
            let v = crate::macros::eq(f, a, b);
            return Some(if m == "ne" { V::bin(format!("!({})", v.s), 90) } else { v });
        }
        "Ord::cmp" | "PartialOrd::partial_cmp" | "Iterator::cmp" => {
            let x = crate::pat::strip(f, c.r());
            let (a, b) = (bare(f, c.r()), bare(f, &args[0]));
            let xt = f.ety(x).peel_refs();
            return Some(V::atom(if m == "cmp" { format!("rs.cmp({}, {})", a.s, b.s) } else if xt.is_floating_point() { format!("rs.partial_{xt}({}, {})", a.s, b.s) } else { format!("Option<Ordering>.Some(rs.cmp({}, {}))", a.s, b.s) }));
        }
        "Ord::min" | "Ord::max" | "Ord::clamp" => {
            let lit = matches!(Fx::unblock(c.r()).kind, ExprKind::Lit(_));
            let mut v = vec![{ let s = f.val(c.r(), false); s }];
            for a in args { v.push(f.nested(|f| V::bin(f.val(a, !lit), 1)).s); }
            return Some(V::atom(format!("std.num.{m}({})", v.join(", "))));
        }
        "Ordering::then_with" => { let a = f.op(c.r(), false); let b = f.nested(|f| crate::call::call_fn(f, &args[0], vec![])); return Some(V::bin(format!("match {} {{\n.Equal => {}\n.Less => .Less\n.Greater => .Greater\n}}", a.at(1), b.at(0)), 0)); }
        // Cells: plain fields and context entries.
        "Cell::set" | "Cell::replace" | "RefCell::replace" => { let l = f.lhs(c.r()); let v = f.val(&args[0], true); return Some(if m == "set" || unused { V::bin(format!("{l} = {v}"), 0) } else { V::atom(format!("std.mem.replace(mut {l}, {v})")) }); }
        "Cell::take" | "RefCell::take" | "Option::take" | "Cell::update" => {
            if m == "update" { let l = f.lhs(c.r()); let v = f.nested(|f| crate::call::call_fn(f, &args[0], vec![V::place(l.clone())])); return Some(V::bin(format!("{l} = {}", v.at(1)), 0)); }
            let l = crate::slot::base(f, c.r());
            return Some(V::atom(format!("std.mem.take(mut {l})")));
        }
        "Mutex::try_lock" => return None,
        "LocalKey::with" | "LocalKey::with_borrow" | "LocalKey::with_borrow_mut" | "LocalKey::try_with" => {
            let v = f.ex(crate::pat::strip(f, c.r()), false);
            let x = f.nested(|f| crate::call::call_fn(f, &args[0], vec![v]));
            return Some(if m == "try_with" { V::atom(format!("Result<{}, str>.Ok({})", f.ty(payload(t, 0)?), x.at(1))) } else { x });
        }
        "LocalKey::get" | "LocalKey::set" | "LocalKey::take" | "LocalKey::replace" => {
            let v = f.ex(crate::pat::strip(f, c.r()), false);
            return Some(match m { "get" => v, "set" => { let x = f.val(&args[0], true); V::bin(format!("{} = {x}", v.s), 0) } "take" => V::atom(format!("std.mem.take(mut {})", v.s)), _ => { let x = f.val(&args[0], true); V::atom(format!("std.mem.replace(mut {}, {x})", v.s)) } });
        }
        "OnceLock::new" | "OnceCell::new" => return Some(V::atom("[]")),
        "OnceLock::get" | "OnceCell::get" => { let v = bare(f, c.r()); let cp = payload(t, 0).is_some_and(|p| f.copy(p.peel_refs())); return Some(V { view: !cp, ..V::atom(format!("rs.first{}({})", if cp { "_c" } else { "" }, v.s)) }); }
        "OnceLock::get_mut" | "OnceCell::get_mut" => { let l = crate::slot::base(f, c.r()); return Some(V::atom(format!("rs.first_mut(mut {l})"))); }
        "Vec::push" | "VecDeque::push_back" if f.ty(f.aty(&args[0])).starts_with("view ") && f.k(f.aty(&args[0])) != K::Str => { let l = f.lhs(c.r()); let t = f.aty(&args[0]); let v = f.val(&args[0], true); let v = crate::iter::held(f, v, t); return Some(V::bin(format!("{l}.{}({v})", if h == "Vec" { "push" } else { "push_back" }), 0)); }
        "Option::get_or_insert_with" | "Option::get_or_insert" | "Option::insert" | "Option::get_or_insert_default" => {
            let (v, ot) = f.mut_place(c.r(), true);
            let u = payload(ot, 0)?;
            if !v.place { return None; }
            let p = v.s;
            let val = match h { _ if m == "get_or_insert_with" => f.nested(|f| { let v = crate::call::call_fn(f, &args[0], vec![]); let s = own_v2(f, v, u); V::bin(s, 1) }).at(1), _ if m == "get_or_insert_default" => default_of(f, u), _ => f.val(&args[0], true) };
            f.emit(if m == "insert" { format!("{p} = .Some({val})") } else { format!("if {p}.is_none() {{\n{p} = .Some({val})\n}}") });
            let l = f.t("lent");
            let ts = f.ty(u);
            f.emit(format!("let {l}: Vec<{ts}> = rs.opt_vec(std.mem.replace(mut {p}, .None))"));
            f.opened(l.clone(), format!("if {l}.len() > 0 {{\n{p} = .Some(rs.pop(mut {l}))\n}}"));
            return Some(V { seq: 1, ..V::place(format!("{l}[0]")) });
        }
        "Context::context" | "Context::with_context" => {
            let r = c.r();
            let rt = f.ety(r);
            let (pt, et) = (payload(rt, 0), payload(rt, 1));
            let text = |f: &mut Fx<'a, 'tcx>| { let (v, t) = if m == "context" { let x = crate::pat::strip(f, &args[0]); (f.ex(x, true), f.aty(x)) } else { let v = crate::call::call_fn(f, &args[0], vec![]); (v, f.cx.tcx.types.str_) }; if f.k(t.peel_refs()) == K::Str { V::atom(crate::call::own_str(&v)) } else { V::atom(crate::macros::shown(f, &v, t, false, &args[0])) } };
            return Some(if f.k(rt) == K::Opt {
                opt(f, r, None, |f, v| { let v = mv(f, v, pt); V::atom(format!(".Ok({})", v.s)) }, |f| { let s = text(f); V::atom(format!(".Err(rs.any({}))", s.s)) })
            } else {
                res(f, r, None, |f, v| { let v = mv(f, v, pt); V::atom(format!(".Ok({})", v.s)) }, |f, er| { let any = f.ety(c.e); let to = payload(any, 1).unwrap(); let er = mv(f, er, et); let x = convert(f, &er.s, et.unwrap(), to, c.e); let s = text(f); V::atom(format!(".Err(rs.any_ctx({x}, {}))", s.s)) })
            });
        }
        "__private::format_err" | "Error::msg" if f.k(t) == K::AnyError => { let v = f.ex(crate::pat::strip(f, &args[0]), true); let at = f.aty(&args[0]); return Some(V::atom(if f.k(at.peel_refs()) == K::Args || f.k(at.peel_refs()) == K::Str { format!("rs.any({})", crate::call::own_str(&v)) } else { let s = crate::macros::shown(f, &v, at, false, &args[0]); format!("rs.any({s})") })); }
        "__private::must_use" => { let v = f.val(&args[0], true); return Some(V::bin(v, 1)); }
        "OnceLock::set" | "OnceCell::set" => { let l = f.lhs(c.r()); let v = f.val(&args[0], true); return Some(if unused { V::bin(format!("if {l}.is_empty() {{\n{l}.push({v})\n}}"), 0) } else { V::atom(format!("rs.once_set(mut {l}, {v})")) }); }
        "OnceLock::get_or_init" | "OnceCell::get_or_init" => {
            let l = f.lhs(c.r());
            let v = f.nested(|f| crate::call::call_fn(f, &args[0], vec![]));
            f.emit(format!("if {l}.is_empty() {{\nlet fresh = {}\n{l}.push(move fresh)\n}}", v.at(1)));
            return Some(V::place(format!("{l}[0]")));
        }
        "LazyLock::new" | "LazyCell::new" => return Some(V::atom(".None")),
        "LazyLock::force" => { let v = f.ex(crate::pat::strip(f, &args[0]), false); return Some(v); }
        // Containers whose answer depends on the element type.
        "slice::first" | "slice::last" | "slice::get" | "VecDeque::front" | "VecDeque::back" | "VecDeque::get" => {
            let v = bare(f, c.r());
            if m == "get" { if let Some((a, b)) = f.range(&args[0]) { let n = if v.place { v.s.clone() } else { let n = f.t("s"); f.emit(format!("let {n} = {}", v.s)); n }; let a = if a.is_empty() { "0".into() } else { a }; let b = if b.is_empty() { format!("{n}.len()") } else { b }; return Some(V::atom(format!("rs.sub({n}, {a}, {b})"))); } }
            let v = if m != "get" && h != "VecDeque" && f.ty(f.ety(crate::pat::strip(f, c.r()))).starts_with("view Vec<") { V::atom(format!("{}.view_of()", v.post())) } else { v };
            let cp = payload(t, 0).is_some_and(|p| f.copy(p.peel_refs()));
            if h == "VecDeque" { let i = if m == "get" { f.op(&args[0], true).s } else { String::new() }; let s = format!("{}.{m}({i})", v.post()); return Some(if cp { V::atom(format!("rs.copied({s})")) } else { V::atom(s).viewed() }); }
            let i = if m == "get" { format!(", {}", f.op(&args[0], true).s) } else { String::new() };
            // A list of views answers its elements, not views of them.
            if !cp && payload(t, 0).is_some_and(|p| matches!(p.kind(), ty::Ref(_, u, _) if matches!(u.kind(), ty::Ref(_, u, m) if !m.is_mut() && f.k(u) != K::Str && !matches!(u.kind(), ty::Slice(_))))) {
                if v.place { let i = match m { "get" => i.clone(), "first" => ", 0".into(), _ => format!(", {}.len() - 1", v.s) }; return Some(V::atom(format!("rs.get_v({}{i})", v.s)).viewed()); }
            }
            return Some(V { view: !cp, ..V::atom(format!("rs.{m}{}({}{i})", if cp { "_c" } else { "" }, v.s)) });
        }
        "slice::get_unchecked" | "slice::get_unchecked_mut" => {
            let v = bare(f, c.r());
            let i = f.op(&args[0], true);
            let cp = f.copy(t.peel_refs());
            return Some(V { place: true, view: !cp, ..V::atom(format!("{}[{}]", v.post(), i.s)) });
        }
        "str::get" => { let v = bare(f, c.r()); let (a, b) = f.range(&args[0])?; let n = if v.place { v.s } else { let n = f.t("s"); f.emit(format!("let {n} = {}", v.s)); n }; return Some(V::atom(format!("rs.str_get({n}, {}, {})", if a.is_empty() { "0" } else { &a }, if b.is_empty() { format!("{n}.len()") } else { b })).viewed()); }
        "str::replace_range" => { let l = crate::slot::base(f, c.r()); let (a, b) = f.range(&args[0])?; let x = c.arg(f, 1); return Some(V::atom(format!("rs.replace_range(mut {l}, {}, {}, {})", if a.is_empty() { "0" } else { &a }, if b.is_empty() { format!("{l}.len()") } else { b }, x.s))); }
        "HashMap::get" | "BTreeMap::get" => {
            let v = bare(f, c.r());
            let key = f.nested(|f| V::atom(crate::call::arg_ref(f, &args[0])));
            let cp = payload(t, 0).is_some_and(|p| f.copy(p.peel_refs()));
            // What a view-returning function answers may not borrow its own key.
            if !cp && f.ret_ty.walk().any(|x| x.as_type().is_some_and(|t| t.is_ref())) && !matches!(f.ret_ty.kind(), ty::Ref(_, _, m) if m.is_mut()) && !key.s.starts_with('"') { return Some(V { view: true, ..V::atom(if m == "get" && h == "HashMap" { format!("rs.map_at({}, {}.index_of_opt({}))", v.s, v.post(), key.s) } else { format!("{}.get_view({})", v.post(), key.s) }) }); }
            return Some(V { view: !cp, ..V::atom(format!("{}.get_{}({})", v.post(), if cp { "cloned" } else { "view" }, key.s)) });
        }
        "HashMap::insert" | "BTreeMap::insert" => {
            let l = crate::slot::base(f, c.r());
            let (a, b) = (f.nested(|f| V::bin(f.stored(&args[0], true), 1)), f.nested(|f| V::bin(f.stored(&args[1], true), 1)));
            return Some(V::atom(format!("{l}.{}({}, {})", if unused { "insert" } else { "replace" }, a.s, b.s)));
        }
        "HashMap::get_index" => { let v = bare(f, c.r()); let i = f.op(&args[0], true); return Some(V::atom(format!("rs.map_index({}, {})", v.s, i.s))); }
        "Entry::or_insert" | "Entry::or_insert_with" | "Entry::or_default" => { return Some(match crate::slot::place_mut(f, e) { Some(p) => V::place(p), None => return None }); }
        "Vec::with_capacity" => { let n = f.op(&args[0], true); return Some(V::atom(format!("Vec.with_capacity<{}>({})", f.cx.elem(payload(t, 0)?, f.env), n.s))); }
        "raw::from_ref" | "slice::from_ref" => { let v = f.ex(crate::pat::strip(f, &args[0]), false); return Some(V::atom(format!("[{}]", crate::call::own(&v)))); }
        "slice::to_vec" => {
            let x = crate::pat::strip(f, c.r());
            let v = f.ex(x, true);
            let is_vec = crate::expr::is_blood_vec(f, x);
            return Some(V::atom(format!("{}{}", v.post(), if is_vec { ".clone()" } else if plain(&v.s) { "[..].to_vec()" } else { ".to_vec()" })));
        }
        "Vec::from" | "slice::into_vec" => { return Some(f.op(&args[0], true)); }
        "Vec::resize_with" => { let l = crate::slot::base(f, c.r()); let n = f.op(&args[0], true); let v = f.nested(|f| crate::call::call_fn(f, &args[1], vec![])); return Some(V::bin(format!("{l}.truncate({})\nwhile {l}.len() < {} {{\nlet fresh = {}\n{l}.push(move fresh)\n}}", n.s, n.at(7), v.at(1)), 0)); }
        "Vec::drain" if unused => { let l = crate::slot::base(f, c.r()); let (a, b) = f.range(&args[0])?; return Some(V::atom(format!("rs.drain(mut {l}, {}, {})", if a.is_empty() { "0" } else { &a }, if b.is_empty() { format!("{l}.len()") } else { b }))); }
        "slice::join" | "Join::join" => {
            let x = crate::pat::strip(f, c.r());
            let v = f.ex(x, true);
            if f.k(t) != K::Str { return None; }
            let s = f.op(&args[0], true);
            return Some(V::atom(format!("rs.join({}, {})", v.s, s.s)));
        }
        "slice::concat" if f.k(t) == K::Str => { let v = bare(f, c.r()); return Some(V::atom(format!("rs.join({}, \"\")", v.s))); }
        "array::map" | "array::from_fn" => {
            let ty::Array(et, n) = t.kind() else { return None };
            let n = n.try_to_target_usize(f.cx.tcx)?;
            let ts = f.cx.elem(et, f.env);
            let src = if m == "map" { let v = f.ex(c.r(), false); let nm = f.t("xs"); f.emit(format!("let {nm} = {}", v.at(1))); Some(nm) } else { None };
            let fun = args.last().unwrap();
            return Some(f.nested(|f| {
                let (o, i) = (f.t("out"), f.t("i"));
                let z = f.copy(et);
                if !z && n <= 64 { let its: Vec<String> = (0..n).map(|i| { let a = match &src { Some(s) => V::place(format!("{s}[{i}]")), None => V::atom(format!("{i}u64")) }; let v = f.nested(|f| crate::call::call_fn(f, fun, vec![a])); v.at(1) }).collect(); return V::atom(format!("[{}]", its.join(", "))); }
                if !z { let r = f.cx.gap("array of owned values built by a function", e.span); return V::atom(format!("rt.todo<[{ts}; {n}]>({})", crate::lit::str_lit(&r))); }
                let b = f.body(|f| { let a = match &src { Some(s) => V::place(format!("{s}[{i}]")), None => V::place(i.clone()) }; let v = crate::call::call_fn(f, fun, vec![a]); f.emit(format!("{o}[{i}] = {}", v.at(1))); });
                let d = default_of(f, et);
                f.emit(format!("let {o}: [{ts}; {n}] = [{d}; {n}]\nfor {i} in 0..{n} {{\n{b}\n}}"));
                V::atom(o)
            }));
        }
        "iter::empty" => return Some(V::atom(format!("{}.of([])", f.ty(t)))),
        "iter::once" => { let v = f.val(&args[0], false); return Some(V::atom(format!("rs.Iter.of([{v}])"))); }
        "Path::iter" => { let v = bare(f, c.r()); return Some(V::atom(format!("rs.Iter.of(rs.path_components({}))", v.s))); }
        "bool::then" | "bool::then_some" => {
            let b = f.op(c.r(), true);
            let x = f.nested(|f| if m == "then" { crate::call::call_fn(f, &args[0], vec![]) } else { V::bin(f.val(&args[0], true), 1) });
            let x = if x.p == 0 { format!("({})", x.s) } else { x.s };
            return Some(V::bin(format!("if {} {{\n.Some({x})\n}} else {{\n.None\n}}", b.at(1)), 0));
        }
        "Box::new" => { let v = f.val(&args[0], false); let ts = f.ty(t); return Some(if ts == "str" || ts.ends_with("Dyn") || crate::types::is_writer(f.cx, t) { V::atom(v) } else { V::atom(format!("[{v}]")) }); }
        "Rc::new" | "Arc::new" if matches!(f.k(t), K::Str | K::Vec) => { let v = f.val(&args[0], true); return Some(V::bin(v, 1)); }
        "Rc::new" | "Arc::new" => { let v = f.val(&args[0], false); let a = f.cx.arena(t, f.env); return Some(V::atom(format!("cx.{a}.insert({v})"))); }
        "Weak::upgrade" => { let v = bare(f, c.r()); let a = f.cx.arena(f.ety(crate::pat::strip(f, c.r())), f.env); return Some(V::atom(format!("rs.alive(cx.{a}, {})", v.s))); }
        // Clones are not counted, so whoever asks owns the last one.
        "Rc::try_unwrap" | "Arc::try_unwrap" => { let v = bare(f, &args[0]); let a = f.cx.arena(f.ety(crate::pat::strip(f, &args[0])), f.env); let n = f.t("h"); f.emit(format!("let {n} = {}", v.at(1))); return Some(V::atom(format!("cx.{a}.remove({n}).ok_or({n})"))); }
        "Weak::strong_count" => { let r = c.recv.unwrap_or_else(|| &args[0]); let v = bare(f, r); let a = f.cx.arena(f.ety(crate::pat::strip(f, r)), f.env); return Some(V::atom(format!("cx.{a}.strong_count({})", v.s))); }
        // Identities only have to differ, so any hash will do.
        "DefaultHasher::new" => return Some(V::atom("14695981039346656037u64")),
        "Hash::hash" if f.ty(f.ety(&args[0]).peel_refs()) == "u64" => { let v = f.op(c.r(), false); let vt = f.ety(c.r()).peel_refs(); let h = f.lhs(&args[0]); let x = if vt.is_integral() { format!("{}.to_u64()", v.post()) } else { format!("rs.text_hash({})", v.s) }; return Some(V::bin(format!("{h} = rs.hash_mix({h}, {x})"), 0)); }
        "Hasher::finish" => { let v = f.op(c.r(), false); return Some(v); }
        // A cell that is out answers as a borrowed one would.
        "Result::ok" | "Result::is_err" | "Result::is_ok" | "RefCell::try_borrow" | "RefCell::try_borrow_mut" if crate::slot::is_tried(f, e) || matches!(m, "is_err" | "is_ok") && crate::slot::is_tried(f, c.r()) => {
            let x = if matches!(m, "is_err" | "is_ok") { c.r() } else { e };
            let sl = crate::slot::slot(f, x)?;
            f.lines.extend(sl.pre);
            let crate::pat::Test::Bool(b) = sl.test else { return None };
            return Some(match m {
                "is_err" => V::atom(format!("!{b}")), "is_ok" => V::atom(b),
                "ok" => V { view: true, ..V::bin(format!("if {b} {{\n.Some({})\n}} else {{\n.None\n}}", sl.place), 0) },
                _ => V { view: true, ..V::bin(format!("if {b} {{\n.Ok({})\n}} else {{\n.Err(())\n}}", sl.place), 0) },
            });
        }
        "Weak::ptr_eq" => { let (r, s) = match c.recv { Some(r) => (r, &args[0]), None => (&args[0], &args[1]) }; let (a, b) = (bare(f, r), bare(f, s)); return Some(V::bin(format!("{} == {}", a.at(6), b.at(6)), 5)); }
        "ptr::eq" if f.k(f.ety(crate::pat::strip(f, &args[0]))) == K::Rc || f.ty(f.ety(&args[0]).peel_refs()).ends_with("LuaTable") => { let (a, b) = (bare(f, &args[0]), bare(f, &args[1])); return Some(V::bin(format!("{} == {}", a.at(6), b.at(6)), 5)); }
        "PartialOrd::lt" | "PartialOrd::gt" | "PartialOrd::le" | "PartialOrd::ge" if f.ety(c.r()).peel_refs().is_numeric() => { let (a, b) = (f.op(c.r(), true), f.op(&args[0], true)); return Some(V::bin(format!("{} {} {}", a.at(6), match m { "lt" => "<", "gt" => ">", "le" => "<=", _ => ">=" }, b.at(6)), 5)); }
        "Option::transpose" => { let v = f.val(c.r(), false); return Some(V::atom(format!("rs.opt_transpose({v})"))); }
        // A panic ends the program, so nothing is ever caught.
        "panic::catch_unwind" => {
            let x = match Fx::unblock(&args[0]).kind { ExprKind::Call(_, [x]) => x, _ => &args[0] };
            let v = f.nested(|f| crate::call::call_fn(f, x, vec![])).at(1);
            let ts = f.ty(t);
            return Some(V::atom(format!("{ts}.Ok({v})")));
        }
        "Ref::map" | "RefMut::map" if args.len() >= 2 => {
            let x = crate::pat::strip(f, &args[0]);
            let v = f.ex(x, false);
            return Some(crate::call::call_fn(f, &args[1], vec![v]));
        }
        "Error::new" if args.len() >= 2 && f.k(t) == K::IoError => {
            let a0 = c.arg(f, 0);
            let a1 = f.op(&args[1], true);
            return Some(V::atom(format!("rs.io_error({}, {})", a0.s, a1.s)));
        }
        "Error::other" if !args.is_empty() && f.k(t) == K::IoError => {
            let a0 = f.op(&args[0], true);
            return Some(V::atom(format!("rs.io_error(.Other, {})", a0.s)));
        }
        "Rc::strong_count" | "Arc::strong_count" => { let v = bare(f, &args[0]); let a = f.cx.arena(f.ety(crate::pat::strip(f, &args[0])), f.env); return Some(V::atom(format!("cx.{a}.strong_count({})", v.s))); }
        "Rc::clone" | "Arc::clone" => { let v = bare(f, &args[0]); return Some(v); }
        "Rc::ptr_eq" | "Arc::ptr_eq" => { let (a, b) = (bare(f, &args[0]), bare(f, &args[1])); return Some(V::bin(format!("{} == {}", a.at(6), b.at(6)), 5)); }
        "char::from_u32" | "char::from_digit" => { let v: Vec<String> = args.iter().map(|a| f.op(a, true).s).collect(); return Some(V::atom(format!("rs.char_{m}({})", v.join(", ")))); }
        "Write::write_fmt" | "Write::write_all" | "Write::flush" if f.cx.raw_path(f.cx.callee(f.tr, e)?).starts_with("std::io") => {
            let ok = "Result<(), std.sys.IoError>.Ok(())";
            if m == "flush" { return Some(if unused { V::default() } else { V::atom(ok) }); }
            let rt = f.ety(crate::pat::strip(f, c.r()));
            let w = crate::types::is_writer(f.cx, rt);
            if !w && f.k(rt) != K::Vec { return None; }
            let s = if m == "write_fmt" { let v = crate::macros::text(f, &args[0])?; if w { v.s } else { format!("rs.bytes({})", v.s) } } else { let v = c.arg(f, 0); if w { format!("std.text.from_utf8_lossy({})", v.s) } else { v.s } };
            let l = crate::slot::base(f, c.r());
            let s = if w { format!("{l}.push({s})") } else { format!("rs.append_c(mut {l}, {s})") };
            if unused { return Some(V::bin(s, 0)); }
            f.emit(s);
            return Some(V::atom(ok));
        }
        "fmt::write_fmt" | "Write::write_fmt" | "Formatter::write_fmt" => { if let Some(v) = crate::macros::write(f, c.r(), &args[0]) { return Some(v); } return None; }
        "Write::write_str" | "Formatter::write_str" => { let l = crate::slot::base(f, c.r()); let x = c.arg(f, 0); return Some(V::bin(format!("{l}.push({})", x.s), 0)); }
        "Write::write_char" | "Formatter::write_char" => { let l = crate::slot::base(f, c.r()); let x = c.arg(f, 0); return Some(V::bin(format!("{l}.push_scalar({})", x.s), 0)); }
        "Formatter::pad" => { let l = crate::slot::base(f, c.r()); let x = c.arg(f, 0); return Some(V::bin(format!("{l}.push({})", x.s), 0)); }
        "Display::fmt" | "Debug::fmt" => { let x = crate::pat::strip(f, c.r()); let l = crate::slot::base(f, &args[0]); let v = f.ex(x, false); let s = crate::macros::shown(f, &v, f.ety(x), h == "Debug", x); return Some(V::bin(format!("{l}.push({s})"), 0)); }
        "fmt::format" => { let v = crate::macros::text(f, &args[0]); return v; }
        "process::exit" => { f.cx.io_used.set(true); let v = f.op(&args[0], true); return Some(V::atom(format!("rs.exit({})", v.s))); }
        "intrinsics::transmute" | "mem::transmute" => {
            let from = f.aty(&args[0]);
            let v = f.op(&args[0], true);
            if from.is_integral() {
                if let ty::Adt(a, _) = t.kind() {
                    if f.cx.ours(a.did()) && a.is_enum() && a.variants().iter().all(|v| v.fields.is_empty()) && f.cx.generics(a.did()).is_empty() {
                        let s = if crate::lit::suffix(from) == "i64" { v.s } else { format!("{}.to_i64()", v.post()) };
                        return Some(V::atom(format!("{}.from_discr({s})", f.ty(t))));
                    }
                }
                if t.is_floating_point() {
                    return Some(V::atom(format!("std.{}.from_bits({})", f.ty(t), v.s)));
                }
            }
            if from.is_floating_point() && t.is_integral() {
                return Some(V::atom(format!("{}.to_bits()", v.post())));
            }
            return None;
        }
        "Atomic::load" => return Some(bare(f, c.r())),
        _ => {}
    }
    if h.starts_with("Atomic") {
        match m {
            "new" => return Some(f.op(&args[0], true)),
            "load" => return Some(bare(f, c.r())),
            "store" => { let l = f.lhs(c.r()); let v = f.val(&args[0], true); return Some(V::bin(format!("{l} = {v}"), 0)); }
            "swap" => { let l = f.lhs(c.r()); let v = f.val(&args[0], true); return Some(V::atom(format!("std.mem.replace(mut {l}, {v})"))); }
            "compare_exchange" | "compare_exchange_weak" => {
                let l = f.lhs(c.r());
                let cur = f.op(&args[0], true);
                let new = f.val(&args[1], true);
                let ts = f.ty(t);
                return Some(V::bin(format!("if {l} == {} {{\n{l} = {new}\n{ts}.Ok({})\n}} else {{\n{ts}.Err({l})\n}}", cur.at(6), cur.s), 0));
            }
            "fetch_add" | "fetch_sub" | "fetch_max" | "fetch_min" | "fetch_or" | "fetch_and" => {
                let l = f.lhs(c.r());
                let v = f.op(&args[0], true);
                let new = match m { "fetch_add" => format!("{l}.wrapping_add({})", v.s), "fetch_sub" => format!("{l}.wrapping_sub({})", v.s), "fetch_max" => format!("std.num.max({l}, {})", v.s), "fetch_min" => format!("std.num.min({l}, {})", v.s), "fetch_or" => format!("{l} | {}", v.at(8)), _ => format!("{l} & {}", v.at(10)) };
                return Some(if unused { V::bin(format!("{l} = {new}"), 0) } else { V::bin(format!("{{\nlet old = {l}\n{l} = {new}\nold\n}}"), 0) });
            }
            _ => return None,
        }
    }
    if f.k(c.recv.map(|r| f.ety(r)).unwrap_or(t)) == K::Str || h == "str" { if let Some(v) = text(f, c, m) { return Some(v); } }
    if h == "Option" { return option(f, c, m, t, unused); }
    if h == "Result" { return result(f, c, m, t); }
    number(f, c, h, m, t)
}

fn text<'a, 'tcx>(f: &mut Fx<'a, 'tcx>, c: &Call<'tcx>, m: &str) -> Option<V> {
    if m == "parse" { let to = payload(f.ety(c.e), 0)?; let v = { let x = crate::pat::strip(f, c.r()); f.op(x, true) }; let n = if to.is_bool() { "bool" } else { int_name(to) }; let n = if to.is_char() { "char" } else { n }; if n.is_empty() { if let ty::Adt(a, _) = to.kind() { if f.cx.ours(a.did()) { return Some(V::bin(format!("try {}.from_str({})", f.ty(to), v.s), 0)); } } return None; } return Some(V::atom(format!("rs.parse_{n}({})", v.s))); }
    if m == "from_str_radix" { return None; }
    if !matches!(m, "contains" | "starts_with" | "ends_with" | "find" | "rfind" | "strip_prefix" | "strip_suffix" | "split_once" | "rsplit_once" | "trim_start_matches" | "trim_end_matches" | "trim_matches" | "replace" | "replacen") { return None; }
    if f.cx.short(f.cx.callee(f.tr, c.e)?).starts_with("Path") { return None; }
    let x = crate::pat::strip(f, c.r());
    let s = f.ex(x, true);
    let extra: Vec<String> = c.args[1..].iter().map(|a| { let x = crate::pat::strip(f, a); f.op(x, true).s }).collect();
    let extra = if extra.is_empty() { String::new() } else { format!(", {}", extra.join(", ")) };
    if let Some(p) = crate::iter::str_pat(f, &c.args[0]) {
        return Some(match m {
            "contains" | "starts_with" | "ends_with" => V::atom(format!("{}.{m}({p})", s.post())),
            "replace" => V::atom(format!("rs.replace({}, {p}{extra})", s.s)),
            "find" | "rfind" | "split_once" | "rsplit_once" | "replacen" => V::atom(format!("rs.{m}({}, {p}{extra})", s.s)),
            "trim_start_matches" | "trim_end_matches" | "trim_matches" => V::atom(format!("rs.{}_str({}, {p})", m.trim_end_matches("_matches"), s.s)).viewed(),
            _ => V::atom(format!("rs.{m}({}, {p})", s.s)).viewed(),
        });
    }
    let n = f.t("c");
    let p = crate::iter::pred(f, &c.args[0], V::place(n.clone()));
    let p = if p.s.contains('\n') { format!("{{ {n} =>\n{}\n}}", inner(&p.s)) } else { format!("{{ {n} => {} }}", p.s) };
    Some(match m {
        "contains" => V::atom(format!("rs.has_char({}, {p})", s.s)),
        "starts_with" | "ends_with" => V::atom(format!("rs.{}_by({}, {p})", m.trim_end_matches("_with"), s.s)),
        "find" | "rfind" => V::atom(format!("rs.{m}_by({}, {p})", s.s)),
        "trim_start_matches" | "trim_end_matches" | "trim_matches" => V::atom(format!("rs.{}_by({}, {p})", m.trim_end_matches("_matches"), s.s)).viewed(),
        "replace" => V::atom(format!("rs.replace_by({}, {p}{extra})", s.s)),
        _ => return Some(f.todo(format!("str::{m} with a predicate"), c.e)),
    })
}

fn option<'a, 'tcx>(f: &mut Fx<'a, 'tcx>, c: &Call<'tcx>, m: &str, t: Ty<'tcx>, unused: bool) -> Option<V> {
    let r = c.r();
    let a = c.args.first();
    let pt = payload(f.ety(r), 0);
    let opfx = opt_prefix(f, t, c.typed);
    let none = |_: &mut Fx<'a, 'tcx>| V::atom(format!("{opfx}.None"));
    let guard = pt.is_some_and(|p| f.k(p) == K::Guard);
    Some(match m {
        "is_some" | "is_none" => {
            if crate::slot::slot_probe(f, r) { return Some(opt(f, r, None, |_, _| V::atom(if m == "is_some" { "true" } else { "false" }), |_| V::atom(if m == "is_some" { "false" } else { "true" }))); }
            let x = crate::pat::strip(f, r);
            let v = f.op(x, false);
            let v = typed_v(f, v, f.ety(x));
            V::atom(format!("{}.{m}()", v.post()))
        }
        "unwrap" | "expect" | "unwrap_unchecked" => {
            if let Some(p) = crate::slot::place_mut(f, c.e) { return Some(V::place(p)); }
            if guard { return Some(f.ex(r, true)); }
            let msg = if m == "expect" { crate::call::arg_ref(f, a.unwrap()) } else { "\"called `Option::unwrap()` on a `None` value\"".into() };
            let ts = f.ty(t);
            if ts.starts_with("view ") && !ts.starts_with("view [") && !crate::slot::slot_probe(f, r) {
                let x = crate::pat::strip(f, r);
                let v = f.op(x, false);
                let rt = f.ty(f.ety(x));
                let helper = if rt.starts_with("Option<view ") || rt.starts_with("view Option<view ") { "rs.expect_view" } else { "rs.expect_ref" };
                return Some(V::atom(format!("{helper}({}, {msg})", v.s)).viewed());
            }
            let p_ty = if !ts.is_empty() && ts != "()" && !ts.starts_with("view ") { format!("<{ts}>") } else { String::new() };
            opt(f, r, None, |f, v| mv(f, v, pt), |_| V::atom(format!("rt.panic{p_ty}({msg})")))
        }
        "map" => { let ut = f.ety(c.e); let fun = a?; let unit = payload(ut, 0).is_some_and(|t| t.is_unit()); if unit && unused { let v = opt(f, r, Some(fun), |f, v| crate::call::call_fn(f, fun, vec![v]), |_| V::atom("()")); return Some(v); } opt(f, r, Some(fun), |f, v| { let v = mv(f, v, None); let x = crate::call::call_fn(f, fun, vec![v]); let x = if x.place && !x.s.ends_with(')') && payload(ut, 0).is_some_and(|u| f.ty(u).starts_with('[') && matches!(u.kind(), ty::Ref(_, u, _) if matches!(u.kind(), ty::Slice(_)))) { V::atom(format!("{}.view_of()", x.post())) } else if payload(ut, 0).is_some_and(|u| u.ref_mutability().is_some_and(|m| m.is_mut())) { crate::lend::lent_item(x) } else { x }; some_of_t(&opfx, own_if(f, x)) }, none) }
        "and_then" => { let fun = a?; opt(f, r, Some(fun), |f, v| crate::call::call_fn(f, fun, vec![v]), none) }
        "map_or" => { let fun = &c.args[1]; let d = a?; opt(f, r, Some(fun), |f, v| crate::call::call_fn(f, fun, vec![v]), |f| V::bin(f.val(d, true), 1)) }
        "map_or_else" => { let fun = &c.args[1]; let d = a?; opt(f, r, Some(fun), |f, v| crate::call::call_fn(f, fun, vec![v]), |f| crate::call::call_fn(f, d, vec![])) }
        "is_some_and" => { let fun = a?; opt(f, r, Some(fun), |f, v| crate::call::call_fn(f, fun, vec![v]), |_| V::atom("false")) }
        "is_none_or" => { let fun = a?; opt(f, r, Some(fun), |f, v| crate::call::call_fn(f, fun, vec![v]), |_| V::atom("true")) }
        "unwrap_or" => { let d = a?; let text = pt.is_some_and(|p| p.is_ref() && f.k(p) == K::Str); opt(f, r, None, |f, v| mv(f, v, pt), |f| if text { f.ex(d, true) } else { V::bin(f.val(d, true), 1) }) }
        "unwrap_or_else" => { let d = a?; opt(f, r, None, |f, v| mv(f, v, pt), |f| crate::call::call_fn(f, d, vec![])) }
        "unwrap_or_default" => opt(f, r, None, |f, v| mv(f, v, pt), |f| V::atom(default_of(f, t))),
        "ok_or" => { let d = a?; opt(f, r, None, |f, v| { let v = mv(f, v, pt); V::atom(format!(".Ok({})", v.s)) }, |f| { let s = f.val(d, true); V::atom(format!(".Err({s})")) }) }
        "ok_or_else" => { let d = a?; opt(f, r, None, |f, v| { let v = mv(f, v, pt); V::atom(format!(".Ok({})", v.s)) }, |f| { let s = crate::call::call_fn(f, d, vec![]); V::atom(format!(".Err({})", s.s)) }) }
        "filter" => { let fun = a?; opt(f, r, Some(fun), |f, v| { let x = crate::call::call_fn(f, fun, vec![v.clone()]); let v = mv(f, v, pt); V::bin(format!("if {} {{ {opfx}.Some({}) }} else {{ {opfx}.None }}", x.at(1), v.s), 0) }, none) }
        "or" => { let d = a?; opt(f, r, None, |f, v| { let v = mv(f, v, pt); some_of_t(&opfx, v) }, |f| V::bin(f.val(d, true), 1)) }
        "or_else" => { let d = a?; opt(f, r, None, |f, v| { let v = mv(f, v, pt); some_of_t(&opfx, v) }, |f| crate::call::call_fn(f, d, vec![])) }
        "and" => { let d = a?; opt(f, r, None, |f, _| V::bin(f.val(d, true), 1), none) }
        "copied" | "cloned" => {
            // Lookups of `Copy` elements already answer values.
            let u = payload(t, 0)?;
            if f.copy(u) { return Some(f.ex(r, c.typed)); }
            opt(f, r, None, |f, v| some_of_t(&opfx, clone_v(f, v, u)), none)
        }
        "flatten" => { let v = f.op(r, false); let v = typed_v(f, v, f.ety(r)); V::bin(format!("match {} {{\n.Some(x) => x\n.None => .None\n}}", v.at(1)), 0) }
        "zip" => { let d = a?; let b = f.val(d, false); let n = f.t("other"); f.emit(format!("let {n} = {b}")); opt(f, r, None, |f, v| { let v = mv(f, v, pt); V::bin(format!("match {n} {{\n.Some(y) => .Some(({}, y))\n.None => .None\n}}", v.s), 0) }, none) }
        "insert" => { let l = f.lhs(r); let v = f.val(a?, true); if unused { V::bin(format!("{l} = .Some({v})"), 0) } else { return None; } }
        "replace" => { let l = crate::slot::base(f, r); let v = f.val(a?, true); if unused { V::bin(format!("{l} = .Some({v})"), 0) } else { V::atom(format!("std.mem.replace(mut {l}, .Some({v}))")) } }
        "into_iter" | "iter" => crate::iter::iter_value(f, c.e),
        _ => return None,
    })
}

/// Text stored behind `Some` stays a view; nothing to do for other values.
fn own_if(_f: &Fx<'_, '_>, v: V) -> V { v }

fn result<'a, 'tcx>(f: &mut Fx<'a, 'tcx>, c: &Call<'tcx>, m: &str, t: Ty<'tcx>) -> Option<V> {
    let r = c.r();
    let a = c.args.first();
    let (pt, et) = (payload(f.ety(r), 0), payload(f.ety(r), 1));
    if f.cx.is_fmt_result(f.ety(r)) {
        let v = f.ex(r, true);
        if !v.s.is_empty() && v.s != "()" { f.emit(v.s); }
        return Some(match m {
            "is_ok" => V::atom("true"),
            "is_err" => V::atom("false"),
            "ok" => V::atom("Option<()>.Some(())"),
            "map_err" | "map" => V::atom(".Ok(())"),
            _ => V::default(),
        });
    }
    let guard = pt.is_some_and(|p| f.k(p) == K::Guard);
    if guard && matches!(m, "unwrap" | "expect" | "unwrap_or_else") { let v = f.ex(r, true); return Some(V { place: true, ..v }); }
    let keep = |f: &mut Fx<'a, 'tcx>, v: V| { let v = mv(f, v, pt); V::atom(format!(".Ok({})", v.s)) };
    Some(match m {
        "is_ok" | "is_err" => { let x = crate::pat::strip(f, r); let v = f.op(x, false); V::atom(format!("{}.{m}()", v.post())) }
        "unwrap" | "expect" => {
            let msg = if m == "expect" { Some(crate::call::arg_ref(f, a.unwrap())) } else { None };
            let ts = f.ty(t);
            let p_ty = if !ts.is_empty() && ts != "()" && !ts.starts_with("view ") { format!("<{ts}>") } else { String::new() };
            res(f, r, None, |f, v| mv(f, v, pt), |f, e| { let _ = f; let _ = e; V::atom(format!("rt.panic{p_ty}({})", msg.unwrap_or("\"called `Result::unwrap()` on an `Err` value\"".into()))) })
        }
        "unwrap_err" | "expect_err" => {
            let ts = f.ty(t);
            let p_ty = if !ts.is_empty() && ts != "()" && !ts.starts_with("view ") { format!("<{ts}>") } else { String::new() };
            res(f, r, None, |_, _| V::atom(format!("rt.panic{p_ty}(\"expected an error\")")), |f, e| mv(f, e, et))
        }
        "ok" => { let opfx = opt_prefix(f, t, c.typed); let (v, _) = scrut(f, r); if v.s.starts_with("rs.parse") { V::atom(format!("{}.ok()", v.s)) } else { res(f, r, None, |f, v| { let v = mv(f, v, pt); some_of_t(&opfx, v) }, |_, _| V::atom(format!("{opfx}.None"))) } }
        "err" => { let opfx = opt_prefix(f, t, c.typed); res(f, r, None, |_, _| V::atom(format!("{opfx}.None")), |f, e| { let e = mv(f, e, et); some_of_t(&opfx, e) }) }
        "map" => { let fun = a?; res(f, r, Some(fun), |f, v| { let x = crate::call::call_fn(f, fun, vec![v]); V::atom(format!(".Ok({})", x.s)) }, |f, e| { let e = mv(f, e, et); V::atom(format!(".Err({})", e.s)) }) }
        "map_err" => { let fun = a?; res(f, r, None, keep, |f, e| { let x = crate::call::call_fn(f, fun, vec![e]); V::atom(format!(".Err({})", x.s)) }) }
        "and_then" => { let fun = a?; res(f, r, Some(fun), |f, v| crate::call::call_fn(f, fun, vec![v]), |f, e| { let e = mv(f, e, et); V::atom(format!(".Err({})", e.s)) }) }
        "or_else" => { let fun = a?; res(f, r, None, keep, |f, e| crate::call::call_fn(f, fun, vec![e])) }
        "unwrap_or" => { let d = a?; res(f, r, None, |f, v| mv(f, v, pt), |f, _| V::bin(f.val(d, true), 1)) }
        "unwrap_or_else" => { let d = a?; res(f, r, None, |f, v| mv(f, v, pt), |f, e| crate::call::call_fn(f, d, vec![e])) }
        "unwrap_or_default" => res(f, r, None, |f, v| mv(f, v, pt), |f, _| V::atom(default_of(f, t))),
        "is_ok_and" => { let fun = a?; res(f, r, Some(fun), |f, v| crate::call::call_fn(f, fun, vec![v]), |_, _| V::atom("false")) }
        "is_err_and" => { let fun = a?; res(f, r, None, |_, _| V::atom("false"), |f, e| crate::call::call_fn(f, fun, vec![e])) }
        "map_or" => { let fun = &c.args[1]; let d = a?; res(f, r, Some(fun), |f, v| crate::call::call_fn(f, fun, vec![v]), |f, _| V::bin(f.val(d, true), 1)) }
        "map_or_else" => { let fun = &c.args[1]; let d = a?; res(f, r, Some(fun), |f, v| crate::call::call_fn(f, fun, vec![v]), |f, e| crate::call::call_fn(f, d, vec![e])) }
        "cloned" | "copied" => { let u = payload(t, 0)?; if f.copy(u) { return Some(f.ex(r, c.typed)); } return None; }
        _ => return None,
    })
}

const DIRECT: &[&str] = &["abs", "sqrt", "floor", "ceil", "round", "fract", "is_nan", "is_finite", "is_infinite", "to_bits", "copysign", "cbrt", "log1p", "expm1", "wrapping_add", "wrapping_sub", "wrapping_mul", "saturating_add", "saturating_sub", "saturating_mul", "swap_bytes", "reverse_bits", "unsigned_abs", "sinh", "cosh", "tanh", "atan", "tan", "asin", "acos", "atan2", "log10", "round_ties_even"];

fn number<'a, 'tcx>(f: &mut Fx<'a, 'tcx>, c: &Call<'tcx>, h: &str, m: &str, t: Ty<'tcx>) -> Option<V> {
    let num = matches!(h, "f32" | "f64" | "u8" | "u16" | "u32" | "u64" | "usize" | "i8" | "i16" | "i32" | "i64" | "isize");
    if !num && h != "char" { return None; }
    let n = match h { "usize" => "u64", "isize" => "i64", x => x };
    if c.recv.is_none() {
        let v: Vec<String> = c.args.iter().map(|a| { let x = crate::pat::strip(f, a); f.op(x, true).s }).collect();
        return Some(match m {
            "from_bits" => V::atom(format!("std.{n}.from_bits({})", v[0])),
            "from_str_radix" => V::atom(format!("rs.parse_radix_{n}({})", v.join(", "))),
            "from_ne_bytes" => V::atom(format!("rs.{n}_from_le_bytes({})", v[0])),
            "from_le_bytes" | "from_be_bytes" if h.starts_with('f') => V::atom(format!("std.{n}.from_bits(rs.u{}_{m}({}))", &n[1..], v[0])),
            _ => V::atom(format!("rs.{n}_{m}({})", v.join(", "))),
        });
    }
    let x = crate::pat::strip(f, c.r());
    let mut r = f.op(x, false);
    if r.s.starts_with('-') || r.s.starts_with('\'') { r.p = 0; }
    let a: Vec<V> = (0..c.args.len()).map(|i| { let x = crate::pat::strip(f, &c.args[i]); f.op(x, true) }).collect();
    let a0 = a.first().map(|v| v.s.clone()).unwrap_or_default();
    let list = |r: &V| std::iter::once(r.s.clone()).chain(a.iter().map(|v| v.s.clone())).collect::<Vec<_>>().join(", ");
    if h == "char" || h == "u8" && (m.starts_with("is_ascii") || m.contains("ascii")) {
        if m == "len_utf8" { return Some(V::atom(format!("rs.utf8_len({})", r.s))); }
        if h == "u8" {
            let a = a.iter().map(|v| format!(", {}.to_u32()", v.post())).collect::<String>();
            let s = format!("rs.char_{m}({}.to_u32(){a})", r.post());
            return Some(V::atom(if t.is_bool() { s } else { format!("{s}.to_u8()") }));
        }
        if m == "encode_utf8" { return Some(V::atom(format!("rs.char_text({})", r.s))); }
        // `to_lowercase` answers an iterator; every use in the source collects or takes one char.
        if matches!(m, "to_lowercase" | "to_uppercase") { return Some(V::atom(format!("rs.Iter.of([rs.char_{m}({})])", r.s))); }
        return Some(V::atom(format!("rs.char_{m}({})", list(&r))));
    }
    let rtn = format!("{m}_{n}");
    if h.starts_with('f') && f.cx.rt.contains(&rtn) { return Some(V::atom(format!("rt.{rtn}({})", list(&r)))); }
    Some(match m {
        "max" | "min" if h.starts_with('f') => V::atom(format!("{}.{m}({a0})", r.post())),
        "clamp" | "powi" | "signum" | "is_sign_negative" | "trunc" if h.starts_with('f') => V::atom(if m == "powi" { format!("rs.powi_{n}({})", list(&r)) } else { format!("rs.{n}_{m}({})", list(&r)) }),
        "is_sign_positive" => V::bin(format!("!rs.{n}_is_sign_negative({})", r.s), 90),
        "total_cmp" => V::atom(format!("rs.total_cmp_{n}({})", list(&r))),
        "mul_add" => V::atom(format!("{}.fma({}, {})", r.post(), a0, a[1].s)),
        "powf" => V::atom(format!("{}.pow({a0})", r.post())),
        "exp" | "exp2" | "ln" | "log2" | "sin" | "cos" | "hypot" | "sin_cos" | "rem_euclid" if h.starts_with('f') => V::atom(format!("{}.{m}({a0})", r.post())),
        "recip" => V::bin(format!("1.0 / {}", r.at(13)), 12),
        "to_le_bytes" | "to_be_bytes" | "to_ne_bytes" => { let m = if m == "to_ne_bytes" { "to_le_bytes" } else { m }; if h.starts_with('f') { V::atom(format!("rs.u{}_{m}({}.to_bits())", &n[1..], r.post())) } else { V::atom(format!("rs.{n}_{m}({})", r.s)) } }
        "checked_add" | "checked_sub" | "checked_mul" | "checked_div" | "checked_rem" | "checked_neg" => V::atom(format!("(try {}.{m}({a0})).ok()", r.post())),
        "rotate_left" | "rotate_right" => { let k = if n == "u32" { a[0].s.clone() } else { format!("{}.to_{n}()", a[0].post()) }; V::atom(format!("{}.{m}({k})", r.post())) }
        "is_positive" => V::bin(format!("{} > 0", r.at(7)), 6),
        "is_negative" => V::bin(format!("{} < 0", r.at(7)), 6),
        "saturating_sub" | "saturating_add" | "saturating_mul" | "wrapping_sub" | "wrapping_add" | "wrapping_mul" if n.ends_with('8') || n.ends_with("16") => V::atom(format!("rs.{n}_{m}({})", list(&r))),
        "swap_bytes" | "reverse_bits" if n.ends_with('8') || n.ends_with("16") => return None,
        _ if DIRECT.contains(&m) => V::atom(format!("{}.{m}({})", r.post(), a.iter().map(|v| v.s.clone()).collect::<Vec<_>>().join(", "))),
        _ if !h.starts_with('f') => V::atom(format!("rs.{n}_{m}({})", list(&r))),
        _ => return None,
    })
}

/// A std function named where a closure is expected: `.map(str::trim)`.
pub fn by_value<'tcx>(f: &mut Fx<'_, 'tcx>, k: &str, a: &[V]) -> Option<V> {
    let k = canon(k);
    if matches!(k.as_str(), "String::new" | "str::new") { return Some(V::atom("\"\"")); }
    if a.is_empty() { if let Some(&(_, tpl, _)) = TABLE.iter().find(|r| r.0 == k && !r.1.contains('$')) { return Some(V::atom(tpl)); } }
    let v = a.first()?.clone();
    if k == "slice::first" { return Some(V::atom(format!("{}.first()", v.post()))); }
    if k == "Option::as_ref" { return Some(V::atom(format!("rs.opt_view({})", v.s))); }
    if SAME.contains(&k.as_str()) { return Some(v); }
    let (h, m) = k.split_once("::")?;
    if let Some(&(_, tpl, fl)) = TABLE.iter().find(|r| r.0 == k) { return Some(V { view: fl == "v", ..V::atom(fill(&tpl.replace("$1", "$0"), a)) }); }
    Some(match k.as_str() {
        "ToOwned::to_owned" | "ToString::to_string" | "str::to_owned" | "Clone::clone" | "Path::to_path_buf" | "str::into_owned" | "str::from" | "str::to_string" => V::atom(crate::call::own(&v)),
        "From::from" | "Into::into" => v,
        "Option::is_some" | "Option::is_none" | "Result::is_ok" | "Result::is_err" => V::atom(format!("{}.{m}()", v.post())),
        "slice::to_vec" => V::atom(format!("{}.to_vec()", v.post())),
        "slice::len" | "slice::is_empty" => V::bin(if m == "len" { format!("{}.len()", v.post()) } else { format!("{}.len() == 0", v.post()) }, if m == "len" { 100 } else { 5 }),
        "Result::ok" => V::atom(format!("{}.ok()", v.post())),
        "Default::default" => return None,
        "char::len_utf8" => V::atom(format!("rs.utf8_len({})", v.s)),
        _ if h == "char" => V::atom(format!("rs.char_{m}({})", v.s)),
        _ if h == "u8" && m.starts_with("is_ascii") => V::atom(format!("rs.char_{m}({}.to_u32())", v.post())),
        _ if DIRECT.contains(&m) => V::atom(format!("{}.{m}({})", v.post(), a[1..].iter().map(|v| v.s.clone()).collect::<Vec<_>>().join(", "))),
        _ => { let _ = f; return None; }
    })
}

/// `s`, an owned value of type `from`, as `to` through `From`.
pub fn convert<'tcx>(f: &mut Fx<'_, 'tcx>, s: &str, from: Ty<'tcx>, to: Ty<'tcx>, e: E<'tcx>) -> String {
    let (from, to) = (f.cx.norm(from, f.env), f.cx.norm(to, f.env));
    if from == to { return s.to_string(); }
    if f.k(to) == K::AnyError {
        let from = from.peel_refs();
        let b = V::bin(s, if s.contains(' ') { 0 } else { 100 });
        if f.k(from) == K::Str { return format!("rs.any({})", crate::call::own_str(&b)); }
        if let ty::Adt(a, _) = from.kind() { if f.cx.ours(a.did()) { return format!("rs.any({}.to_text({}))", s.trim_start_matches("move "), if f.cx.display_needs_cx(a.did()) { "mut cx" } else { "" }); } }
        if f.k(from) == K::IoError { return format!("rs.any(rs.io_text({}))", s.trim_start_matches("move ")); }
        let r = f.cx.gap(format!("text of a {from}"), e.span);
        return format!("rs.any({})", crate::lit::str_lit(&r));
    }
    if f.ty(to) == "str" {
        if from.is_char() { return format!("rs.char_text({s})"); }
        if matches!(f.k(from), K::Str) || f.ty(from) == "str" { if !from.is_ref() || s.starts_with('"') { return s.to_string(); } return crate::call::own(&V::bin(s, if s.contains(' ') { 0 } else { 100 })); }
        if let ty::Adt(a, _) = from.kind() { if f.cx.ours(a.did()) { return format!("{}.to_text({})", s.trim_start_matches("move "), if f.cx.display_needs_cx(a.did()) { "mut cx" } else { "" }); } }
        if f.k(from) == K::IoError { return format!("rs.io_text({})", s.trim_start_matches("move ")); }
    }
    if (from.is_integral() || from.is_bool() || from.is_char() || from.is_floating_point()) && (to.is_numeric() || to.is_char()) { return crate::expr::cast(&V::bin(s, if s.contains(' ') { 0 } else { 100 }), from, to).s; }
    if f.k(to) == K::Opt && !to.is_ref() { return format!(".Some({s})"); }
    if f.k(to) == K::Box && payload(to, 0) == Some(from) { return format!("[{s}]"); }
    if f.k(to) == K::Vec { if matches!(f.k(from), K::Vec | K::Array | K::Slice) { return if from.is_ref() { let b = V::bin(s, if s.contains(' ') { 0 } else { 100 }); if f.k(from.peel_refs()) == K::Vec { format!("{}.clone()", b.post()) } else { format!("{}.to_vec()", b.post()) } } else { s.to_string() }; } if f.k(from) == K::Str { return format!("rs.bytes({s}).to_vec()"); } }
    if f.k(to) == f.k(from) && f.ty(to) == f.ty(from) { return s.to_string(); }
    // One of our `From` impls.
    if let ty::Adt(..) | ty::Param(_) = to.kind() {
        if let Some(tr) = f.cx.tcx.get_diagnostic_item(rustc_span::sym::From) {
            for imp in f.cx.tcx.all_impls(tr).filter(|i| f.cx.ours(*i)) {
                let r = f.cx.tcx.impl_trait_ref(imp).skip_binder();
                let a = f.cx.tcx.erase_and_anonymize_regions(r.args.types().nth(1).unwrap());
                let same = f.cx.tcx.erase_and_anonymize_regions(r.self_ty()) == to || matches!((r.self_ty().kind(), to.kind()), (ty::Adt(a, _), ty::Adt(b, _)) if a == b);
                let same_from = a == from || a.peel_refs() == from.peel_refs() || matches!((a.peel_refs().kind(), from.peel_refs().kind()), (ty::Adt(x, _), ty::Adt(y, _)) if x.did() == y.did());
                if same && same_from {
                    let d = f.cx.tcx.associated_items(imp).in_definition_order().next().unwrap().def_id;
                    let cx_arg = if f.cx.needs_cx.borrow().contains(&d) { "mut cx, " } else { "" };
                    return format!("{}({cx_arg}{s})", f.cx.qual(d));
                }
            }
        }
    }
    let reason = format!("convert {} to {}", f.k_name(from), f.k_name(to));
    f.cx.gap(&reason, e.span);
    let ts = f.ty(to);
    if !ts.is_empty() && ts != "()" && !ts.starts_with("view ") && !ts.starts_with('[') { format!("rt.todo<{ts}>({})", crate::lit::str_lit(&reason)) } else { format!("rt.todo({})", crate::lit::str_lit(&reason)) }
}
