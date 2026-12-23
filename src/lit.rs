//! Literals.
use rustc_ast::{LitFloatType, LitKind};
use rustc_middle::ty::{self, Ty};

pub fn str_lit(s: &str) -> String { format!("\"{}\"", esc(s)) }

pub fn esc(s: &str) -> String {
    let mut o = String::new();
    for c in s.chars() {
        match c {
            '"' => o.push_str("\\\""), '\\' => o.push_str("\\\\"), '\n' => o.push_str("\\n"), '\r' => o.push_str("\\r"), '\t' => o.push_str("\\t"),
            '$' => o.push_str("$$"), '\0' => o.push_str("\\0"),
            c if (c as u32) < 32 || c as u32 == 127 => o.push_str(&format!("\\x{:02x}", c as u32)),
            c => o.push(c),
        }
    }
    o
}

fn ch(c: u32) -> Option<String> {
    Some(match char::from_u32(c)? { '\n' => "'\\n'".into(), '\r' => "'\\r'".into(), '\t' => "'\\t'".into(), '\\' => "'\\\\'".into(), '\'' => "'\\''".into(), '\0' => "'\\0'".into(), c if (' '..='~').contains(&c) => format!("'{c}'"), _ => return None })
}

pub fn suffix(t: Ty<'_>) -> &'static str {
    match t.kind() {
        ty::Int(ty::IntTy::Isize) => "i64", ty::Uint(ty::UintTy::Usize) => "u64",
        ty::Int(ty::IntTy::I128) => "i64", ty::Uint(ty::UintTy::U128) => "u64", ty::Int(i) => i.name_str(), ty::Uint(i) => i.name_str(), ty::Float(f) => f.name_str(), ty::Char => "u32", _ => "",
    }
}

/// `typed`: the slot already fixes the type, so no suffix is needed.
pub fn lit(l: &LitKind, t: Ty<'_>, typed: bool) -> String {
    let sfx = if typed { "" } else { suffix(t) };
    match l {
        LitKind::Str(s, _) => str_lit(s.as_str()),
        LitKind::ByteStr(b, _) => format!("[{}]", b.as_byte_str().iter().map(|b| if typed { b.to_string() } else { format!("{b}u8") }).collect::<Vec<_>>().join(", ")),
        LitKind::CStr(..) => "\"\"".into(),
        LitKind::Byte(b) => if typed { ch(*b as u32).unwrap_or(b.to_string()) } else { format!("{b}u8") },
        LitKind::Char(c) => if typed { ch(*c as u32).unwrap_or((*c as u32).to_string()) } else { format!("{}u32", *c as u32) },
        LitKind::Int(n, _) => if t.is_floating_point() { format!("{}.0{sfx}", n.get()) } else if n.get() > u64::MAX as u128 { format!("rt.todo<{}>(\"128-bit literal\")", if matches!(t.kind(), ty::Int(_)) { "i64" } else { "u64" }) } else { format!("{}{sfx}", n.get()) },
        LitKind::Float(s, _) => {
            let _: Option<LitFloatType> = None;
            let s = s.as_str().replace('_', "");
            let s = if s.ends_with('.') { format!("{s}0") } else if !s.contains(['.', 'e', 'E']) { format!("{s}.0") } else { s };
            format!("{s}{sfx}")
        }
        LitKind::Bool(b) => b.to_string(),
        LitKind::Err(_) => "()".into(),
    }
}
