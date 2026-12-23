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

pub fn indent(src: &str) -> String {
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
