//! Std macros after expansion: formatting, assertions, panics, `vec!`, logging.
use crate::fx::{Fx, E, V};
use crate::lit::{esc, str_lit};
use crate::types::K;
use rustc_ast::LitKind;
use rustc_hir as hir;
use rustc_hir::ExprKind;
use rustc_middle::ty::{self, Ty};

fn callee_path<'tcx>(f: &Fx<'_, 'tcx>, e: E<'tcx>) -> Option<(String, &'tcx [hir::Expr<'tcx>])> {
    let ExprKind::Call(c, args) = e.kind else { return None };
    let ExprKind::Path(ref q) = c.kind else { return None };
    let d = f.tr.qpath_res(q, c.hir_id).opt_def_id()?;
    if f.cx.ours(d) { return None; }
    Some((f.cx.raw_path(d), args))
}

/// The macro an expression is the root of.
fn from_macro(f: &Fx<'_, '_>, e: E<'_>) -> Option<(String, String)> {
    let x = e.span.ctxt().outer_expn_data();
    let d = x.macro_def_id?;
    let rustc_span::ExpnKind::Macro(_, n) = x.kind else { return None };
    Some((f.cx.crate_ns(d.krate), n.as_str().rsplit("::").next().unwrap_or("").to_string()))
}

pub enum Piece<'tcx> { Lit(String), Arg { kind: String, e: Option<E<'tcx>>, flags: u32, width: Option<Count<'tcx>>, prec: Option<Count<'tcx>> } }
pub enum Count<'tcx> { N(u16), E(E<'tcx>) }

/// Decodes a lowered `format_args!`.
pub fn pieces<'tcx>(f: &Fx<'_, 'tcx>, e: E<'tcx>) -> Option<Vec<Piece<'tcx>>> {
    let e = Fx::unblock(e);
    if let ExprKind::Call(c, [s]) = e.kind {
        if let ExprKind::Path(hir::QPath::TypeRelative(_, seg)) = c.kind { if seg.ident.as_str().starts_with("from_str") { if let ExprKind::Lit(l) = s.kind { if let LitKind::Str(s, _) = l.node { return Some(vec![Piece::Lit(s.to_string())]); } } } }
    }
    let ExprKind::Block(b, _) = e.kind else { return if f.k(f.ety(e)) == K::Args { template(f, e, &[], &[]) } else { None } };
    let mut args: &'tcx [hir::Expr<'tcx>] = &[];
    let mut fmts: &'tcx [hir::Expr<'tcx>] = &[];
    for s in b.stmts {
        let hir::StmtKind::Let(l) = s.kind else { return None };
        match l.init?.kind { ExprKind::Tup(x) => args = x, ExprKind::Array(x) => fmts = x, _ => return None }
    }
    template(f, b.expr?, args, fmts)
}

fn template<'tcx>(_f: &Fx<'_, 'tcx>, e: E<'tcx>, args: &'tcx [hir::Expr<'tcx>], fmts: &'tcx [hir::Expr<'tcx>]) -> Option<Vec<Piece<'tcx>>> {
    let mut e = e;
    while let ExprKind::Block(b, _) = e.kind { e = b.expr?; }
    let ExprKind::Call(_, [t, a]) = e.kind else { return None };
    let ExprKind::Lit(l) = t.kind else { return None };
    let LitKind::ByteStr(b, _) = l.node else { return None };
    // `[Argument::new_x(&e)]` can also be written inline.
    let fmts = if fmts.is_empty() { let mut a = a; while let ExprKind::AddrOf(_, _, x) = a.kind { a = x; } if let ExprKind::Array(x) = a.kind { x } else { fmts } } else { fmts };
    let arg = |i: usize| -> Option<(String, E<'tcx>)> {
        let ExprKind::Call(c, [x]) = fmts.get(i)?.kind else { return None };
        let ExprKind::Path(hir::QPath::TypeRelative(_, seg)) = c.kind else { return None };
        let mut x = x;
        if let ExprKind::Field(_, n) = x.kind { if !args.is_empty() { x = args.get(n.as_str().parse::<usize>().ok()?)?; } }
        if let ExprKind::AddrOf(_, _, y) = x.kind { x = y; }
        Some((seg.ident.as_str().trim_start_matches("new_").to_string(), x))
    };
    let b = b.as_byte_str().to_vec();
    let (mut i, mut next) = (0, 0usize);
    let mut out = vec![];
    while i < b.len() {
        let c = b[i];
        i += 1;
        if c == 0 { break; }
        if c <= 0x80 {
            let n = if c == 0x80 { let n = u16::from_le_bytes([b[i], b[i + 1]]) as usize; i += 2; n } else { c as usize };
            out.push(Piece::Lit(String::from_utf8_lossy(&b[i..i + n]).into_owned()));
            i += n;
            continue;
        }
        let mut u16_ = |i: &mut usize| { let v = u16::from_le_bytes([b[*i], b[*i + 1]]); *i += 2; v };
        let mut flags = 0x6000_0020u32;
        let (mut width, mut prec) = (None, None);
        if c & 1 != 0 { flags = u32::from_le_bytes([b[i], b[i + 1], b[i + 2], b[i + 3]]); i += 4; }
        let count = |ind: bool, v: u16| if ind { arg(v as usize).map(|x| Count::E(x.1)) } else { Some(Count::N(v)) };
        if c & 2 != 0 { let v = u16_(&mut i); width = count(c & 16 != 0, v); }
        if c & 4 != 0 { let v = u16_(&mut i); prec = count(c & 32 != 0, v); }
        if c & 8 != 0 { next = u16_(&mut i) as usize; }
        if flags & (1 << 27) != 0 && width.is_none() { width = Some(Count::N(0)); }
        if flags & (1 << 28) != 0 && prec.is_none() { prec = Some(Count::N(0)); }
        let (kind, e) = match arg(next) { Some((k, e)) => (k, Some(e)), None => (String::new(), None) };
        next += 1;
        out.push(Piece::Arg { kind, e, flags, width, prec });
    }
    Some(out)
}

/// Text of one value under `{}` or `{:?}`; the bool says it is not a `str` but interpolates.
fn show<'tcx>(f: &mut Fx<'_, 'tcx>, v: &V, t: Ty<'tcx>, debug: bool, e: E<'tcx>) -> (String, bool) {
    let t = f.cx.norm(t, f.env).peel_refs();
    let dbg = |s: String| if debug { (format!("rs.str_debug({s})"), false) } else { (s, false) };
    match t.kind() {
        ty::Int(_) | ty::Uint(_) | ty::Bool => (v.s.clone(), true),
        ty::Float(x) => (format!("rs.{}_{}({})", x.name_str(), if debug { "debug" } else { "text" }, v.s), false),
        ty::Char => dbg(format!("rs.char_text({})", v.s)),
        _ if matches!(f.k(t), K::Str | K::Args) => dbg(v.s.clone()),
        _ if f.k(t) == K::Box && f.ty(t) == "str" => dbg(v.s.clone()),
        ty::Dynamic(..) if f.ty(t) == "str" => dbg(v.s.clone()),
        ty::Adt(a, _) if f.cx.ours(a.did()) => if debug { (format!("std.text.show({})", v.s), false) } else { (format!("{}.to_text({})", v.post(), if f.cx.display_needs_cx(a.did()) { "mut cx" } else { "" }), false) },
        _ if f.k(t) == K::IoError => (format!("rs.io_text({})", v.s), false),
        _ if f.k(t) == K::Guard || f.k(t) == K::Cell => { let ty::Adt(_, a) = t.kind() else { return (v.s.clone(), true) }; let u = a.types().last().unwrap(); show(f, v, u, debug, e) }
        ty::Param(_) => (format!("std.text.show({})", v.s), false),
        _ if debug && f.k(t) != K::Other => (format!("std.text.show({})", v.s), false),
        ty::Tuple(_) if debug => (format!("std.text.show({})", v.s), false),
        _ if f.k(t) == K::AnyError => (format!("rs.any_{}({})", if debug { "debug" } else { "text" }, v.s), false),
        _ => { let x = f.cx.gap(format!("format a {t}"), e.span); (str_lit(&format!("<{x}>")), false) }
    }
}

/// `show` as a `str` expression.
pub fn shown<'tcx>(f: &mut Fx<'_, 'tcx>, v: &V, t: Ty<'tcx>, debug: bool, e: E<'tcx>) -> String { let (s, raw) = show(f, v, t, debug, e); if raw { format!("\"${{{s}}}\"") } else { s } }

/// The pieces as one interpolated literal, or a single `str` expression.
fn text_of<'tcx>(f: &mut Fx<'_, 'tcx>, ps: Vec<Piece<'tcx>>) -> V {
    let only = ps.len() == 1;
    let mut s = String::new();
    for p in ps {
        match p {
            Piece::Lit(l) => s.push_str(&esc(&l)),
            Piece::Arg { kind, e, flags, width, prec } => {
                let Some(e) = e else { continue };
                let x = crate::pat::strip(f, e);
                let t = f.aty(x).peel_refs();
                // A constant string argument is part of the text.
                if let (ExprKind::Lit(l), "display", 0x6000_0020) = (x.kind, kind.as_str(), flags) { if let LitKind::Str(l, _) = l.node { s.push_str(&esc(l.as_str())); continue; } }
                let v = f.op(x, false);
                let (mut c, mut raw) = match kind.as_str() {
                    "display" if flags & (1 << 23) != 0 && f.k(t) == K::AnyError => (format!("rs.any_full({})", v.s), false),
                    "display" => if let (Some(p), true) = (&prec, t.is_floating_point() || f.k(t) == K::Str) { let p = count(f, p); (format!("rs.{}_prec({}, {p})", if t.is_floating_point() { t.to_string() } else { "str".into() }, v.s), false) } else { show(f, &v, t, false, x) },
                    "debug" => if let (Some(p), true) = (&prec, t.is_floating_point()) { let p = count(f, p); (format!("rs.{t}_prec({}, {p})", v.s), false) } else { show(f, &v, t, true, x) },
                    "lower_hex" | "upper_hex" | "binary" | "octal" if t.is_integral() => {
                        let bits = match kind.as_str() { "binary" => 1, "octal" => 3, _ => 4 };
                        let sfx = crate::lit::suffix(t);
                        let u = format!("u{}", &sfx[1..]);
                        let u = if sfx.starts_with('i') { format!("{}.to_{u}()", v.post()) } else { v.post() };
                        let u = if sfx.ends_with("64") { u } else { format!("{u}.to_u64()") };
                        (format!("rs.radix({u}, {bits}, {}, {})", kind == "upper_hex", flags & (1 << 23) != 0), false)
                    }
                    k => { let g = f.cx.gap(format!("format {k} of {t}"), x.span); (str_lit(&format!("<{g}>")), false) }
                };
                if flags & (1 << 21) != 0 { if raw { c = format!("\"${{{c}}}\""); } c = format!("rs.plus({c})"); raw = false; }
                if let Some(w) = width {
                    let w = count(f, &w);
                    if raw { c = format!("\"${{{c}}}\""); raw = false; }
                    if flags & (1 << 24) != 0 && t.is_numeric() { c = format!("rs.zero({c}, {w})"); }
                    else {
                        let al = match (flags >> 29) & 3 { 3 => if t.is_numeric() { 1 } else { 0 }, a => a };
                        let fill = flags & 0x1F_FFFF;
                        c = format!("rs.pad({c}, {w}, {al}, {})", crate::lit::lit(&LitKind::Char(char::from_u32(fill).unwrap_or(' ')), f.cx.tcx.types.char, true));
                    }
                }
                if only && !raw { return V::atom(if c == v.s && (v.view || v.place || f.aty(x).is_ref()) { format!("rs.own({c})") } else { c }); }
                if c.contains('\n') { let n = f.t("part"); f.emit(format!("let {n}{} = {c}", if f.aty(x).is_ref() && f.k(t) == K::Str && (c.starts_with("match") || c.starts_with("if")) { ": view str" } else { "" })); c = n; }
                let ident = c.chars().all(|c| c.is_alphanumeric() || c == '_') && !c.starts_with(|c: char| c.is_ascii_digit());
                let _ = ident;
                s.push_str(&format!("${{{c}}}"));
            }
        }
    }
    V::atom(format!("\"{s}\""))
}

fn count<'tcx>(f: &mut Fx<'_, 'tcx>, c: &Count<'tcx>) -> String { match c { Count::N(n) => n.to_string(), Count::E(e) => { let x = crate::pat::strip(f, e); f.op(x, true).s } } }

/// `format_args!` as text.
pub fn text<'tcx>(f: &mut Fx<'_, 'tcx>, e: E<'tcx>) -> Option<V> { let p = pieces(f, e)?; Some(text_of(f, p)) }

/// `write!(out, ..)`
pub fn write<'tcx>(f: &mut Fx<'_, 'tcx>, out: E<'tcx>, args: E<'tcx>) -> Option<V> {
    let v = text(f, args)?;
    let o = crate::slot::base(f, out);
    if v.s == "\"\"" { return Some(V::default()); }
    Some(V::bin(format!("{o}.push({})", v.s), 0))
}

fn panic_v(f: &Fx<'_, '_>, msg: &str, want: Option<String>) -> V { let _ = f; V::atom(match want { Some(t) => format!("rt.panic<{t}>({msg})"), None => format!("rt.panic({msg})") }) }

/// Finds the first call to `name` below `e`.
fn find_call<'tcx>(f: &Fx<'_, 'tcx>, e: E<'tcx>, name: &str) -> Option<&'tcx [hir::Expr<'tcx>]> {
    struct S<'b, 'a, 'tcx> { f: &'b Fx<'a, 'tcx>, name: &'b str, got: Option<&'tcx [hir::Expr<'tcx>]> }
    impl<'tcx> hir::intravisit::Visitor<'tcx> for S<'_, '_, 'tcx> {
        fn visit_expr(&mut self, e: E<'tcx>) {
            if self.got.is_some() { return; }
            if let Some((p, a)) = callee_path(self.f, e) { if p.ends_with(self.name) { self.got = Some(a); return; } }
            hir::intravisit::walk_expr(self, e);
        }
    }
    let mut s = S { f, name, got: None };
    hir::intravisit::Visitor::visit_expr(&mut s, e);
    s.got
}

/// Whether `e` is a macro expansion with its own rule; `None` leaves it to the general path.
pub fn expr<'tcx>(f: &mut Fx<'_, 'tcx>, e: E<'tcx>, want: bool) -> Option<V> {
    if !e.span.from_expansion() { return None; }
    if let Some((p, args)) = callee_path(f, e) {
        let msg = |f: &mut Fx<'_, 'tcx>, a: E<'tcx>| text(f, a).map(|v| v.s).unwrap_or_else(|| "\"panic\"".into());
        let ty = if want { None } else { Some("()".to_string()) };
        let tail = p.rsplit("::").next().unwrap_or("");
        if p.contains("panicking::") {
            return Some(match tail {
                "panic_fmt" | "unreachable_display" | "panic_display" => { let m = if tail == "panic_fmt" { msg(f, &args[0]) } else { crate::call::arg_ref(f, &args[0]) }; panic_v(f, &m, ty) }
                "panic" | "panic_explicit" => { let m = args.first().map(|a| f.op(a, true).s).unwrap_or("\"explicit panic\"".into()); panic_v(f, &m, ty) }
                "unreachable_default_msg" => panic_v(f, "\"internal error: entered unreachable code\"", ty),
                _ => panic_v(f, &str_lit(tail), ty),
            });
        }
        match p.as_str() {
            "alloc::__export::must_use" | "core::hint::must_use" => { let x = Fx::unblock(&args[0]); if let Some(v) = expr(f, x, want) { return Some(v); } return Some(f.ex(x, true)); }
            "alloc::fmt::format" => return text(f, &args[0]),
            "std::io::stdio::_print" | "std::io::stdio::_eprint" | "std::io::_print" | "std::io::_eprint" => { let t = text(f, &args[0])?; let s = t.s.strip_suffix("\\n\"").map(|s| format!("{s}\"")).unwrap_or(t.s); return Some(V::atom(format!("rs.{}({s})", if tail == "_print" { "println" } else { "eprintln" }))); }
            "alloc::vec::from_elem_global" | "alloc::vec::from_elem" => {
                let v = f.val(&args[0], false);
                let n = f.op(&args[1], true);
                let ty::Adt(_, a) = f.ety(e).kind() else { return None };
                let _ = a;
                return Some(V::atom(format!("Vec.filled({}, {v})", n.s)));
            }
            _ if tail == "box_assume_init_into_vec_unsafe" => { let a = find_call(f, &args[0], "write_box_via_move")?; return Some(f.op(&a[1], true)); }
            _ => {}
        }
    }
    let (kr, name) = from_macro(f, e)?;
    if kr == "log" && matches!(e.kind, ExprKind::Block(..) | ExprKind::Match(..) | ExprKind::If(..)) {
        let a = find_call(f, e, "__private_api::log")?;
        let msg = a.iter().find_map(|a| { let a = Fx::unblock(a); pieces(f, a) })?;
        let v = text_of(f, msg);
        return Some(V::atom(format!("rs.log(\"{name}\", {})", v.s)));
    }
    if let (true, ExprKind::Match(s, arms, _)) = (matches!(name.as_str(), "assert_eq" | "assert_ne" | "debug_assert_eq" | "debug_assert_ne"), e.kind) {
        let ExprKind::Tup([a, b]) = s.kind else { return None };
        let (a, b) = (crate::pat::strip(f, a), crate::pat::strip(f, b));
        let _ = arms;
        let c = eq(f, a, b);
        return Some(V::bin(if name.ends_with("_ne") { format!("assert !({})", c.s) } else { format!("assert {}", c.s) }, 0));
    }
    if let (true, ExprKind::If(c, _, None)) = (name == "assert" || name == "debug_assert", e.kind) {
        if let ExprKind::Unary(hir::UnOp::Not, x) = Fx::unblock(c).kind { let v = f.op(x, true); return Some(V::bin(format!("assert {}", v.at(1)), 0)); }
    }
    None
}

/// `a == b` for operands of any comparable kinds.
pub fn eq<'tcx>(f: &mut Fx<'_, 'tcx>, a: E<'tcx>, b: E<'tcx>) -> V {
    let (ta, tb) = (f.ety(a).peel_refs(), f.ety(b).peel_refs());
    let la = matches!(a.kind, ExprKind::Lit(_));
    let lb = matches!(b.kind, ExprKind::Lit(_));
    let (va, vb) = (f.op(a, la && !lb), f.op(b, !lb || !la));
    let seq = |t: Ty<'tcx>, f: &Fx<'_, 'tcx>| matches!(f.k(t), K::Vec | K::Slice | K::Array);
    if seq(ta, f) && seq(tb, f) && f.k(ta) != f.k(tb) { return V::atom(format!("std.slice.eq({}, {})", va.s, vb.s)); }
    V::bin(format!("{} == {}", va.at(6), vb.at(6)), 5)
}
