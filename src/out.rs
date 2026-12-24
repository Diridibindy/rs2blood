//! Output: indentation of generated text.

/// Net brace depth of a line, ignoring strings and character literals.
pub fn depth(l: &str) -> i32 {
    let (mut d, mut i) = (0, 0);
    let b = l.as_bytes();
    let mut stack: Vec<u8> = vec![];
    while i < b.len() {
        match (b[i], stack.last()) {
            (b'\\', Some(b'"')) => i += 1,
            (b'"', Some(b'"')) => { stack.pop(); }
            (b'$', Some(b'"')) if b.get(i + 1) == Some(&b'$') => i += 1,
            (b'$', Some(b'"')) if b.get(i + 1) == Some(&b'{') => { stack.push(b'$'); i += 1; }
            (_, Some(b'"')) => {}
            (b'"', _) => stack.push(b'"'),
            (b'\'', _) => { if b.get(i + 1) == Some(&b'\\') { i += 3; } else if b.get(i + 2) == Some(&b'\'') { i += 2; } }
            (b'{' | b'[' | b'(', _) => { stack.push(b[i]); d += 1; }
            (b'}', Some(b'$')) => { stack.pop(); }
            (b'}', Some(b'{')) => { stack.pop(); d -= 1; }
            (b'}' | b']' | b')', _) => { stack.pop(); d -= 1; }
            _ => {}
        }
        i += 1;
    }
    d
}

/// `5.to_u64()` and `(5).to_u64()` as `5u64`.
fn literals(s: &str) -> String {
    let (mut out, mut rest) = (String::with_capacity(s.len()), s);
    while let Some(i) = rest.find(".to_") {
        let (a, b) = rest.split_at(i);
        let ty = b[4..].split("()").next().unwrap_or("");
        out.push_str(a);
        let n = if a.ends_with(')') { a[..a.len() - 1].rfind('(').map(|j| (&a[j + 1..a.len() - 1], a.len() - j, &a[..j])) } else { let k = a.trim_end_matches(|c: char| c.is_ascii_digit()).len(); Some((&a[k..], a.len() - k, &a[..k])) };
        match n {
            Some((d, cut, before)) if !d.is_empty() && d.len() < 5 && d.chars().all(|c| c.is_ascii_digit()) && matches!(ty, "u64" | "i64" | "u32" | "i32") && !before.ends_with(|c: char| c.is_alphanumeric() || c == '_' || c == '.' || c == '>') => {
                out.truncate(out.len() - cut);
                out.push_str(d);
                out.push_str(ty);
                rest = &b[4 + ty.len() + 2..];
            }
            _ => { out.push_str(".to_"); rest = &b[4..]; }
        }
    }
    out.push_str(rest);
    out
}

pub fn indent(src: &str) -> String {
    // A row of the project's own, which contains `std.sys.Host`, where hand-written code below needs more.
    let src = &match std::env::var("RS2BLOOD_ROW") { Ok(r) if !r.is_empty() => literals(src).replace("needs { std.sys.Host }", &format!("needs {{ {r} }}")), _ => literals(src) };
    let mut o = String::new();
    let mut d = 0i32;
    let mut ds: Vec<i32> = vec![];
    for l in src.lines() {
        let l = l.trim();
        if l.is_empty() { o.push('\n'); continue; }
        // `.name => ..` after an arm would continue it as a method chain.
        if l.starts_with('.') && l.as_bytes().get(1).is_some_and(|c| c.is_ascii_lowercase()) && l.contains(" =>") && o.ends_with('\n') && !o.ends_with("{\n") && !o.ends_with(",\n") { o.pop(); o.push_str(",\n"); }
        let net = depth(l);
        let lead = l.chars().take_while(|c| "})]".contains(*c)).count() as i32;
        let at = if lead > 0 { d - 1 } else { d };
        for _ in 0..at.max(0) { o.push_str("    "); }
        o.push_str(l);
        o.push('\n');
        // Several openers on one line still indent by one step.
        if net > 0 { ds.push(net); d += 1; } else {
            let mut n = -net;
            while n > 0 { match ds.last_mut() { Some(x) if *x > n => { *x -= n; n = 0; } Some(x) => { n -= *x; ds.pop(); d -= 1; } None => break } }
        }
    }
    o
}
