//! rs2blood: translates Rust crates to Blood after rustc type checking.
#![feature(rustc_private)]
extern crate rustc_ast;
extern crate rustc_driver;
extern crate rustc_driver_impl;
extern crate rustc_hir;
extern crate rustc_interface;
extern crate rustc_middle;
extern crate rustc_span;
mod call;
mod cx;
mod dyns;
mod expr;
mod facts;
mod fx;
mod graph;
mod items;
mod iter;
mod lend;
mod lit;
mod macros;
mod out;
mod pat;
mod shared;
mod slot;
mod stdmap;
mod types;
use rustc_driver_impl::{Callbacks, Compilation};
use rustc_middle::ty::TyCtxt;
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, HashMap, HashSet};
use std::fmt::Write;
use std::path::{Path, PathBuf};

struct Tr { out: PathBuf }

fn lines(p: &Path) -> Vec<Vec<String>> { std::fs::read_to_string(p).unwrap_or_default().lines().map(|l| l.split('\t').map(|s| s.to_string()).collect()).collect() }

fn env_list(key: &str) -> Vec<String> {
    std::env::var(key).unwrap_or_default().split(',').map(|s| s.trim().to_string()).filter(|s| !s.is_empty()).collect()
}

fn env_path(key: &str, default: PathBuf) -> PathBuf {
    std::env::var_os(key).map(PathBuf::from).unwrap_or(default)
}

impl Callbacks for Tr {
    fn after_analysis<'tcx>(&mut self, _: &rustc_interface::interface::Compiler, tcx: TyCtxt<'tcx>) -> Compilation {
        let name = tcx.crate_name(rustc_span::def_id::LOCAL_CRATE).to_string();
        if name == "build_script_build" { return Compilation::Continue; }
        let selected = env_list("RS2BLOOD_CRATES");
        if !selected.is_empty() && !cx::matches_crate_pattern(&name, &selected) { return Compilation::Continue; }
        let mut workspace_crates = env_list("RS2BLOOD_OURS");
        if workspace_crates.is_empty() { workspace_crates = selected; }
        let krate = name.replace('_', "-");
        std::panic::set_hook(Box::new(|i| { if std::env::var("RS2BLOOD_TRACE").is_ok() { eprintln!("{i}\n{}", std::backtrace::Backtrace::force_capture()); } }));
        let rt_dir = env_path("RS2BLOOD_RT", self.out.join("../rt/src"));
        let adopted_dir = env_path("RS2BLOOD_ADOPTED", self.out.join("../src"));
        let hand_dir = env_path("RS2BLOOD_HAND", self.out.join("../hand"));
        let modes_dir = env_path("RS2BLOOD_MODES", self.out.join("../modes"));
        let mut rt = HashSet::new();
        cx::scan_rt(&rt_dir, &mut rt);
        let mut adopted = HashMap::new();
        cx::scan_adopted(&adopted_dir, &mut adopted);
        let (mut lift, mut alias) = (vec![], vec![]);
        cx::scan_lines(&adopted_dir, "//lift ", &mut lift);
        cx::scan_lines(&adopted_dir, "//alias ", &mut alias);
        let mut hand = HashMap::new();
        cx::scan_adopted(&hand_dir, &mut hand);
        let dir = self.out.join(&krate);
        let mut facts = HashMap::new();
        for e in std::fs::read_dir(&self.out).into_iter().flatten().flatten() { if e.path() != dir { for l in lines(&e.path().join("facts.tsv")) { if let Some((k, v)) = facts::from_line(&l) { facts.insert(k, v); } } } }
        let mut holes = std::collections::BTreeSet::new();
        for e in std::fs::read_dir(&self.out).into_iter().flatten().flatten() { for l in lines(&e.path().join("holes.tsv")) { holes.insert(l[0].clone()); } }
        let had = holes.clone();
        let old_holes: HashSet<String> = lines(&dir.join("holes.tsv")).into_iter().map(|l| l[0].clone()).collect();
        let mut known_mut = HashSet::new();
        for e in std::fs::read_dir(&self.out).into_iter().flatten().flatten() { if e.path() != dir { for l in lines(&e.path().join("needs.tsv")) { if l.len() > 1 && l[0] == "mut" { known_mut.insert(l[1].clone()); } } } }
        let mut owns = HashSet::new();
        for e in std::fs::read_dir(&modes_dir).into_iter().flatten().flatten() { for l in lines(&e.path()) { if l.len() > 1 && l[1] == "own" { owns.insert(l[0].clone()); } } }
        let modes: HashMap<String, String> = lines(&modes_dir.join(format!("{krate}.tsv"))).into_iter().filter(|l| l.len() > 1).fold(HashMap::new(), |mut m, l| { let e: &mut String = m.entry(l[0].clone()).or_default(); if !e.is_empty() { e.push(','); } e.push_str(&l[1]); m });
        let mut adt_counts: HashMap<String, usize> = HashMap::new();
        for item in tcx.hir_crate_items(()).free_items() {
            if matches!(tcx.def_kind(item.owner_id), rustc_hir::def::DefKind::Struct | rustc_hir::def::DefKind::Enum) {
                let n = tcx.item_name(item.owner_id.to_def_id()).to_string().to_lowercase();
                *adt_counts.entry(n).or_default() += 1;
            }
        }
        let ambig_adts: HashSet<String> = adt_counts.into_iter().filter(|(_, c)| *c > 1).map(|(n, _)| n).collect();
        let held = std::fs::read_dir(dir.parent().unwrap()).into_iter().flatten().flatten().flat_map(|e| std::fs::read_to_string(e.path().join("arenas.tsv")).unwrap_or_default().lines().filter_map(|l| Some(l.split_once('\t')?.1.to_string())).collect::<Vec<_>>()).collect();
        let mut their_defaults = HashMap::new();
        for e in std::fs::read_dir(&self.out).into_iter().flatten().flatten() { if e.path() != dir { for l in lines(&e.path().join("defaults.tsv")) { if l.len() > 1 { their_defaults.insert(l[0].clone(), l[1].replace("\u{1}", "\n")); } } } }
        let mut impls: BTreeMap<String, std::collections::BTreeSet<String>> = BTreeMap::new();
        for e in std::fs::read_dir(&self.out).into_iter().flatten().flatten() { for l in lines(&e.path().join("impls.tsv")) { if l.len() > 1 { impls.entry(l[0].clone()).or_default().insert(l[1].clone()); } } }
        let soles: HashMap<String, String> = impls.into_iter().filter(|(_, v)| v.len() == 1).map(|(k, v)| (k, v.into_iter().next().unwrap())).filter(|(_, v)| v != "-").collect();
        let cx = cx::Cx { soles, impl_rows: RefCell::new(Default::default()), stored: RefCell::new(BTreeMap::new()), defaults: RefCell::new(vec![]), their_defaults, held, lift, alias, lifted: RefCell::new(BTreeMap::new()), by_h: Cell::new(false), tcx, owns, gaps: RefCell::new(vec![]), wants: RefCell::new(BTreeMap::new()), rt, modes, cur_ns: RefCell::new(String::new()), cur_fn: RefCell::new(String::new()), needs_cx: RefCell::new(HashSet::new()), needs_io: RefCell::new(HashSet::new()), io_used: Cell::new(false), owner: Cell::new(None), statics: RefCell::new(vec![]), adopted, hand, facts: RefCell::new(facts), arenas: RefCell::new(BTreeMap::new()), dyns: RefCell::new(Default::default()), fns: Cell::new(0), stubbed: Cell::new(0), tests: false, todo_n: Cell::new(0), lent_mut: RefCell::new(HashMap::new()), known_mut, holes: RefCell::new(holes), lacks: RefCell::new(Default::default()), workspace_crates, ty_depth: Cell::new(0), ambig_adts, mono_queue: RefCell::new(vec![]), mono_done: RefCell::new(HashSet::new()) };
        let (mut kc, mut ki) = (HashSet::new(), HashSet::new());
        for e in std::fs::read_dir(&self.out).into_iter().flatten().flatten() {
            if e.path() == dir { continue; }
            for l in lines(&e.path().join("needs.tsv")) { if l.len() > 1 { if l[0] == "cx" { kc.insert(l[1].clone()); } else if l[0] == "io" { ki.insert(l[1].clone()); } } }
        }
        shared::run(&cx, &cx.known_mut);
        items::needs(&cx, &kc, &ki);
        let mut o = items::Out::new(&cx);
        o.run();
        let mut by: BTreeMap<String, Vec<(String, String, String)>> = BTreeMap::new();
        for (ns, n, t, v) in cx.statics.borrow().iter() { by.entry(ns.clone()).or_default().push((n.clone(), t.clone(), v.clone())); }
        for (ns, fs) in by {
            let d: Vec<String> = fs.iter().map(|f| format!("{}: {}", f.0, f.1)).collect();
            let i: Vec<String> = fs.iter().map(|f| format!("{}: {}", f.0, f.2)).collect();
            o.files.entry(ns).or_default().push(format!("struct Globals {{\n{},\n}}\n\nfn Globals.new() -> Globals needs {{ std.sys.Host }} {{\nGlobals {{\n{},\n}}\n}}", d.join(",\n"), i.join(",\n")));
        }
        for ((ns, key), fs) in cx.lifted.borrow().iter() { if ns.is_empty() { continue; } let sig = if key.is_empty() { cx.lift[0].1.clone() } else { cx.stored.borrow()[&format!("fns.{key}")].clone() }; if !key.is_empty() { cx.dyns.borrow_mut().insert(format!("fn\tfns.{key}\t{ns}\t{sig}")); } o.files.entry(ns.clone()).or_default().push(call::lifted_text(fs, &sig, key)); }
        for (n, s) in cx.stored.borrow().iter() { cx.dyns.borrow_mut().insert(format!("fn\t{n}\t\t{s}")); }
        // An impl written by hand is not generated too.
        let mut hand_impls = HashSet::new();
        for e in std::fs::read_dir(hand_dir.join(dir.file_name().unwrap())).into_iter().flatten().flatten() {
            let s = std::fs::read_to_string(e.path()).unwrap_or_default();
            let ns = s.lines().find_map(|l| l.strip_prefix("namespace ")).unwrap_or("").trim().to_string();
            for l in s.lines().filter(|l| l.starts_with("impl ")) { hand_impls.insert(format!("{ns}|{}", l.split(" {").next().unwrap().trim())); }
        }
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        for (ns, items) in &o.files {
            let rel = ns.strip_prefix(&name).unwrap_or(ns).trim_start_matches('.').replace('.', "/");
            let p = dir.join(if rel.is_empty() { "_crate.blood".to_string() } else { format!("{rel}.blood") });
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            let mut s = format!("namespace {ns}\n");
            let mut last = "";
            let mut seen = HashSet::new();
            for i in items { if i.starts_with("impl ") && i.split(" {").next().is_some_and(|h| hand_impls.contains(&format!("{ns}|{}", h.trim()))) { continue; } if i.contains(".hole()") && !seen.insert(i) { continue; } let k = if i.starts_with("const ") { "const" } else { "" }; if !(k == "const" && last == "const") { s.push('\n'); } last = k; s.push_str(i); s.push('\n'); }
            for (to, from) in cx.alias.iter().chain(&cx.lift) { s = s.replace(from.as_str(), to); }
            std::fs::write(p, out::indent(&s)).unwrap();
        }
        let mut g = String::new();
        for x in cx.gaps.borrow().iter() { let _ = writeln!(g, "{}\t{}\t{}", x.cat, x.func, x.loc); }
        std::fs::write(dir.join("gaps.tsv"), &g).unwrap();
        std::fs::write(dir.join("calls.tsv"), graph::calls(&cx)).unwrap();
        std::fs::write(dir.join("impls.tsv"), cx.impl_rows.borrow().iter().cloned().collect::<String>()).unwrap();
        std::fs::write(dir.join("defaults.tsv"), cx.defaults.borrow().iter().map(|(a, b)| format!("{a}\t{}\n", b.replace('\t', " ").replace('\n', "\u{1}"))).collect::<String>()).unwrap();
        let own = format!("{name}.");
        let hs: Vec<String> = cx.holes.borrow().iter().filter(|h| !had.contains(*h) || h.starts_with(&own) || old_holes.contains(*h)).map(|h| format!("{h}\n")).collect();
        std::fs::write(dir.join("holes.tsv"), hs.concat()).unwrap();
        for h in cx.holes.borrow().iter().filter(|h| !had.contains(*h) && !h.starts_with(&own)) { eprintln!("new hole {h}"); }
        let mut n = String::new();
        for (k, set) in [("cx", &cx.needs_cx), ("io", &cx.needs_io)] { let mut v: Vec<String> = set.borrow().iter().filter(|d| d.is_local() || cx.tcx.trait_of_assoc(**d).is_some()).map(|d| { let (a, b) = cx.raw_name(*d); format!("{k}\t{a}.{b}\n") }).collect(); v.sort(); n.extend(v); }
        { let mut v: Vec<String> = cx.lent_mut.borrow().iter().filter(|(d, _)| d.is_local()).flat_map(|(d, is)| { let (a, b) = cx.raw_name(*d); is.iter().map(move |i| format!("mut\t{a}.{b}#{i}\n")).collect::<Vec<_>>() }).collect(); v.sort(); n.extend(v); }
        std::fs::write(dir.join("needs.tsv"), n).unwrap();
        let mut w = String::new();
        for (k, (sig, n)) in cx.wants.borrow().iter() { let _ = writeln!(w, "{n}\t{k}\t{sig}"); }
        std::fs::write(dir.join("wants.tsv"), w).unwrap();
        let mut v: Vec<String> = cx.facts.borrow().iter().filter(|(k, _)| k.starts_with(&format!("{name}."))).filter_map(|(k, f)| facts::to_line(k, f)).collect();
        v.sort();
        std::fs::write(dir.join("facts.tsv"), v.concat()).unwrap();
        // Hand-written types behind a `dyn` say so in `//dyn impl trait variant type` lines.
        for e in std::fs::read_dir(hand_dir.join(dir.file_name().unwrap())).into_iter().flatten().flatten() {
            for l in std::fs::read_to_string(e.path()).unwrap_or_default().lines() { if let Some(r) = l.strip_prefix("//dyn ") { cx.dyns.borrow_mut().insert(r.replace(' ', "\t")); }
                if let Some((a, t)) = l.strip_prefix("//arena ").and_then(|r| r.split_once(' ')) { cx.arenas.borrow_mut().insert(a.into(), t.into()); } }
        }
        std::fs::write(dir.join("arenas.tsv"), cx.arenas.borrow().iter().map(|(a, b)| format!("{a}\t{b}\n")).collect::<String>()).unwrap();
        std::fs::write(dir.join("dyn.tsv"), cx.dyns.borrow().iter().map(|r| if r.starts_with("sig") { format!("sig{}\n", &r[6..]) } else { format!("{r}\n") }).collect::<String>()).unwrap();
        let same = hand_dir.canonicalize().ok() == self.out.join("_hand").canonicalize().ok();
        for e in std::fs::read_dir(&hand_dir).into_iter().flatten().flatten().filter(|_| !same) {
            let to = self.out.join("_hand").join(e.file_name());
            let _ = std::fs::remove_dir_all(&to);
            std::fs::create_dir_all(&to).unwrap();
            for f in std::fs::read_dir(e.path()).into_iter().flatten().flatten() { std::fs::copy(f.path(), to.join(f.file_name())).unwrap(); }
        }
        merge(&self.out, &self.out, None);
        let gf: HashSet<String> = cx.gaps.borrow().iter().map(|g| g.func.clone()).collect();
        eprintln!("rs2blood {krate}: {} functions, {} stubbed whole, {} gaps in {} functions, {} runtime requests, {} globals", cx.fns.get(), cx.stubbed.get(), cx.gaps.borrow().len(), gf.len(), cx.wants.borrow().len(), cx.statics.borrow().len());
        Compilation::Continue
    }
}

/// Writes what spans crates, `_dyn/` and `_rs/cx.blood`, for all of `gen` or only `crates`.
fn merge(gen_: &Path, to: &Path, crates: Option<&[String]>) {
    let mut dirs: Vec<PathBuf> = std::fs::read_dir(gen_).into_iter().flatten().flatten().map(|e| e.path()).filter(|p| {
        p.is_dir()
            && !p.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.starts_with('_'))
            && crates.is_none_or(|c| c.iter().any(|c| p.ends_with(c)))
    }).collect();
    dirs.sort();
    dyns::merge(&dirs, to);
    let mut ar: BTreeMap<String, String> = BTreeMap::new();
    for d in &dirs { for l in lines(&d.join("arenas.tsv")) { if l.len() > 1 { ar.insert(l[0].clone(), l[1].clone()); } } }
    let mut gl = vec![];
    for d in &dirs {
        globals(d, &mut gl);
        if let Some(name) = d.file_name() {
            let s = name.to_string_lossy().replace('-', "_");
            globals(&gen_.join("../src").join(&s), &mut gl);
            globals(&to.join("../src").join(&s), &mut gl);
        }
    }
    gl.sort();
    gl.dedup();
    // Fields a module written by hand asks for: a line `//cx <field> <type>`; the type has `new()`.
    let mut own: BTreeMap<String, String> = BTreeMap::new();
    gl.retain(|n| match n.strip_prefix("//cx ").and_then(|l| l.split_once(' ')) { Some((f, t)) => { own.insert(f.into(), t.trim().into()); false } None => true });
    ar.retain(|a, _| !own.contains_key(a));
    let f: Vec<String> = gl.iter().map(|n| format!("    {}: {n}.Globals,", cx::cap_ident(&n.replace('.', "_")))).chain(ar.iter().map(|(a, t)| format!("    {a}: rt.Arena<{t}>,"))).chain(own.iter().map(|(f, t)| format!("    {f}: {t},"))).collect();
    let i: Vec<String> = gl.iter().map(|n| format!("        {}: {n}.Globals.new(),", cx::cap_ident(&n.replace('.', "_")))).chain(ar.keys().map(|a| format!("        {a}: rt.Arena.new(),"))).chain(own.iter().map(|(f, t)| format!("        {f}: {}.new(),", t.split('<').next().unwrap()))).collect();
    let rs_dir = to.join("_rs");
    std::fs::create_dir_all(&rs_dir).unwrap();
    let fields = if f.is_empty() { String::new() } else { format!("\n{}\n", f.join("\n")) };
    let inits = if i.is_empty() { String::new() } else { format!("\n{}\n    ", i.join("\n")) };
    std::fs::write(rs_dir.join("cx.blood"), format!("namespace rs\n\n// What Rust kept in statics and thread locals, one struct per module, and one arena per type\n// it shared through `Rc` or `Arc`.\nstruct Cx {{{fields}}}\n\nfn Cx.new() -> Cx needs {{ std.sys.Host }} {{\n    Cx {{{inits}}}\n}}\n")).unwrap();
}

fn globals(dir: &Path, out: &mut Vec<String>) {
    for e in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        let p = e.path();
        if p.is_dir() { globals(&p, out); continue; }
        let s = std::fs::read_to_string(&p).unwrap_or_default();
        out.extend(s.lines().filter(|l| l.starts_with("//cx ")).map(String::from));
        if s.contains("\nstruct Globals") || s.contains("\npub struct Globals") { if let Some(n) = s.lines().find_map(|l| l.strip_prefix("namespace ")) { out.push(n.trim().into()); } }
    }
}

fn main() {
    let mut a: Vec<String> = std::env::args().collect();
    if a.get(1).is_some_and(|s| s.ends_with("rustc")) { a.remove(1); }
    if a.get(1).is_some_and(|s| s == "--merge") { merge(Path::new(&a[2]), Path::new(&a[3]), Some(&a[4..])); return; }
    let out = PathBuf::from(std::env::var("RS2BLOOD_OUT").unwrap_or_else(|_| "gen".into()));
    rustc_driver_impl::compiler_entrypoint(&a, &mut Tr { out });
}
