//! `dyn Trait` as one enum per trait, over the implementing types of every translated crate.
use std::collections::BTreeMap;
use std::path::Path;

#[derive(Default)]
struct Tr { ns: String, name: String, sigs: Vec<Vec<String>>, impls: Vec<(String, String)>, used: bool, casts: std::collections::BTreeSet<String> }

/// Rows are written per crate (`dyn.tsv`) and merged here into `gen/_dyn/`.
pub fn merge(dirs: &[std::path::PathBuf], out: &Path) {
    let mut ts: BTreeMap<String, Tr> = BTreeMap::new();
    let mut fns: BTreeMap<String, (String, std::collections::BTreeSet<String>)> = BTreeMap::new();
    for d in dirs {
        for l in crate::lines(&d.join("dyn.tsv")) {
            if l[0] == "fn" { let f = fns.entry(l[1].clone()).or_default(); f.0 = l[3].clone(); if !l[2].is_empty() { f.1.insert(l[2].clone()); } continue; }
            let t = ts.entry(l[1].clone()).or_default();
            match l[0].as_str() {
                "trait" => { t.ns = l[2].clone(); t.name = l[3].clone(); }
                "use" => t.used = true,
                "cast" => { t.casts.insert(l[2].clone()); }
                "sig" => t.sigs.push(l[2..].to_vec()),
                "impl" => { let mut l = l; if l[2].is_empty() { l[2] = "Unit".into(); } if !t.impls.contains(&(l[2].clone(), l[3].clone())) { t.impls.push((l[2].clone(), l[3].clone())) } }
                _ => {}
            }
        }
    }
    let dir = out.join("_dyn");
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let mut s = String::from("namespace fns\n");
    for (n, (sig, mods)) in &fns {
        let n = &n[4..];
        let (args, out) = sig.strip_prefix("fn(").and_then(|s| s.split_once(") -> ")).unwrap();
        let ps = crate::call::split_args(args);
        let md = |p: &str| if p.starts_with("mut ") { "mut " } else if p.starts_with("move ") { "move " } else { "" };
        let head: String = ps.iter().enumerate().map(|(i, p)| format!(", {}a{i}: {}", md(p), &p[md(p).len()..])).collect();
        let pass: String = ps.iter().enumerate().map(|(i, p)| format!(", {}a{i}", md(p))).collect();
        let vs: Vec<(String, &String)> = mods.iter().map(|m| (crate::call::module_variant(m), m)).collect();
        s.push_str(&format!("\nenum {n} {{\n{}Gone\n}}\n\nfn {n}.call(me: {n}, mut cx: rs.Cx{head}) -> {out} needs {{ std.sys.Host }} {{\nmatch me {{\n{}.Gone => rt.panic(\"no such function\")\n}}\n}}\n",
            vs.iter().map(|(v, m)| format!("{v}({m}.Fn{n})\n")).collect::<String>(), vs.iter().map(|(v, _)| format!(".{v}(f) => f.call(mut cx{pass})\n")).collect::<String>()));
    }
    std::fs::write(dir.join("fns.blood"), crate::out::indent(&s)).unwrap();
    for t in ts.values().filter(|t| t.used && !t.name.is_empty()) {
        let n = format!("{}Dyn", t.name);
        let vs: Vec<String> = t.impls.iter().map(|(v, ty)| format!("{v}(Vec<{ty}>),")).chain(std::iter::once("Gone,".to_string())).collect();
        let mut s = format!("namespace {}\n\nenum {n} {{\n{}\n}}\n\nimpl {} for {n} {{\n", t.ns, vs.join("\n"), t.name);
        let mut after = String::new();
        // Traits are pure: methods that do I/O are the enum's own functions.
        for g in &t.sigs {
            let io = g[4].contains('i');
            let at = s.len();
            // name, parameters and result, receiver convention, forwarded arguments, flags
            let ((name, target), head, me, args, flags) = (g[0].split_once(':').unwrap_or((&g[0], &g[0])), &g[1], &g[2], &g[3], &g[4]);
            let head = crate::facts::subst(head, "Self", &n);
            let name = if io { target } else { name };
            s.push_str(&format!("fn {}{name}{head} {{\n", if io { format!("{n}.") } else { String::new() }));
            let ios = g.get(5).map_or("", |s| s.as_str());
            if me == "none" { s.push_str(&format!("rt.panic(\"{n}.{name} has no receiver\")\n}}\n")); continue; }
            s.push_str(if head.contains("me: Vec<") { "match rs.back(move me) {\n" } else { "match me {\n" });
            let mark = |ty: &str| if ios.is_empty() { String::new() } else { format!("{}{}", crate::templ::MARK, crate::templ::encode(&format!("{ty}::{target}|{ios}"))) };
            for (v, ty) in &t.impls {
                let c = format!("x[0].{target}{}({args})", mark(ty));
                let (fails, unit) = (flags.contains('f'), flags.contains('u'));
                if me == "mut" {
                    let call = if fails { format!("let r = try {c}\nme = .{v}(move x)\nmatch r {{\n.Ok(r) => r\n.Err(e) => fail e\n}}") } else if unit { format!("{c}\nme = .{v}(move x)") } else { format!("let r = {c}\nme = .{v}(move x)\nr") };
                    s.push_str(&format!(".{v}(_) => {{\nlet .{v}(x) = std.mem.replace(mut me, .Gone) else {{\nreturn rt.panic(\"payload\")\n}}\n{call}\n}}\n"));
                } else if me == "move" { s.push_str(&format!(".{v}(_) => rt.todo(\"dyn call that consumes the value\")\n")); }
                else { s.push_str(&format!(".{v}(x) => {c}{}\n", if fails { "?" } else { "" })); }
            }
            if head.contains("-> view ") {
                let rec = if me == "mut" { format!("me.{name}{}({args})", mark(&format!("{}.{n}", t.ns))) } else { format!("me.{name}{}({args})", mark(&format!("{}.{n}", t.ns))) };
                let sfx = if flags.contains('f') { "?" } else { "" };
                s.push_str(&format!(".Gone => {{ let _ = rt.panic<i32>(\"{n} used while it is out\"); {rec}{sfx} }}\n}}\n}}\n"));
            } else {
                s.push_str(&format!(".Gone => rt.panic(\"{n} used while it is out\")\n}}\n}}\n"));
            }
            if io { after.push('\n'); after.push_str(&s[at..]); s.truncate(at); }
        }
        for (v, ty) in t.impls.iter().filter(|x| t.casts.contains(&x.0) || t.casts.iter().any(|c| c.starts_with("CAST_"))) {
            after.push_str(&format!("\nfn {n}.of_{v}(x: {n}) -> Option<view {ty}> {{\nmatch x {{\n.{v}(p) => .Some(p[0])\n_ => .None\n}}\n}}\n\nfn {n}.out_{v}(mut x: {n}) -> Vec<{ty}> {{\nif !(x is .{v}(_)) {{\nreturn []\n}}\nmatch std.mem.replace(mut x, .Gone) {{\n.{v}(p) => p\n_ => []\n}}\n}}\n"));
        }
        s.push_str(&format!("}}\n{after}\nimpl std.Show for {n} {{\nfn show(x: Self, mut s: str) {{ s.push(\"{n}\") }}\n}}\n"));
        std::fs::write(dir.join(format!("{}_{}.blood", t.ns.replace('.', "_"), t.name)), crate::out::indent(&s)).unwrap();
    }
}
