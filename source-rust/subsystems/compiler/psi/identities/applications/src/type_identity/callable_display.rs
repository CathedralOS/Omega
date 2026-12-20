// Formats canonical type and callable identity strings into readable Omega syntax for diagnostics.

use std::borrow::Cow;

pub fn callable_display_path(identity: &str) -> Cow<'_, str> {
    const HEAD: &str = "named-callable(path(";
    let Some(start) = identity.find(HEAD).map(|index| index + HEAD.len()) else {
        return Cow::Borrowed(identity);
    };
    let Some((path, _)) = atom_payload(&identity[start..]) else {
        return Cow::Borrowed(identity);
    };
    let authored = parse_call(&path)
        .filter(|(tag, _)| *tag == "nominal")
        .and_then(|(_, body)| {
            top_level_parts(body)
                .find_map(|part| parse_call(part).filter(|(tag, _)| *tag == "path"))
                .map(|(_, authored)| unwrap_nested_machine(unescape_atom(authored)))
        });
    authored.map_or(path, Cow::Owned)
}

/// Format a canonical type identity (`named(name(u64))`,
/// `ref(array(named(name(u8)),literal(16)))`, `parameter(...)`, etc.) as
/// readable Omega syntax for diagnostics.
pub fn display_type(identity: &str) -> String {
    let trimmed = identity.trim();
    let unescaped = unescape_atom(trimmed);
    let text = unescaped.as_ref();
    let Some((tag, body)) = parse_call(text) else {
        return text.to_owned();
    };
    match tag {
        "named" => {
            if let Some(("name", inner)) = parse_call(body) {
                display_type(inner)
            } else {
                display_type(body)
            }
        }
        "name" | "index-expression" => display_type(body),
        "compiler-type" => {
            if let Some(("atom", inner)) = parse_call(body) {
                unescape_atom(inner).into_owned()
            } else {
                unescape_atom(body).into_owned()
            }
        }
        "atom" | "literal" | "integer" | "const-parameter" | "path" => {
            unescape_atom(body).into_owned()
        }
        "nominal" => {
            for arg in top_level_parts(body) {
                if let Some(("path", authored)) = parse_call(arg) {
                    return unwrap_nested_machine(unescape_atom(authored));
                }
            }
            text.to_owned()
        }
        "ref" => {
            let mut parts = top_level_parts(body);
            match (parts.next(), parts.next(), parts.next()) {
                (Some(referent), None, None) => format!("@{}", display_type(referent)),
                (Some(first), Some(second), None)
                    if parse_call(first) == Some(("mutable", "yes")) =>
                {
                    format!("@mutable {}", display_type(second))
                }
                (Some(_), Some(referent), None) => format!("@{}", display_type(referent)),
                _ => text.to_owned(),
            }
        }
        "ref-mut" | "mut-ref" | "ref-write" => {
            let mut parts = top_level_parts(body);
            let Some(referent) = parts.next() else {
                return text.to_owned();
            };
            let _ = parts.next();
            if parts.next().is_some() {
                return text.to_owned();
            }
            let access = if tag == "ref-write" {
                "write"
            } else {
                "mutable"
            };
            format!("@{access} {}", display_type(referent))
        }
        "array" => {
            let mut parts = top_level_parts(body);
            if let (Some(element), Some(length), None) = (parts.next(), parts.next(), parts.next())
            {
                format!("[{}; {}]", display_type(element), display_type(length))
            } else {
                text.to_owned()
            }
        }
        "slice" => format!("[{}]", display_type(body)),
        "parameter" => {
            let mut is_const = false;
            let mut ty = None;
            for arg in top_level_parts(body) {
                match parse_call(arg) {
                    Some(("mutable", "yes" | "no")) => {}
                    Some(("const", "yes")) => is_const = true,
                    Some(("const", "no")) => {}
                    _ => ty = Some(display_type(arg)),
                }
            }
            let Some(ty) = ty else {
                return text.to_owned();
            };
            if is_const { format!("const {ty}") } else { ty }
        }
        _ => text.to_owned(),
    }
}

/// Format a canonical callable identity (`named-callable(...)` or
/// `closed-requirement(...)`) as readable Omega syntax, such as
/// `macos_gui.omg::ObjectiveC::send_byte_string<16>(u64, u64, @[u8; 16])`.
pub fn callable_display_signature(identity: &str) -> String {
    let path = callable_display_path(identity);
    let Some(("named-callable", body)) = parse_call(identity) else {
        return path.into_owned();
    };
    let mut params_body = None;
    for part in top_level_parts(body) {
        if let Some(("parameters", inner)) = parse_call(part) {
            params_body = Some(inner);
            break;
        }
    }
    let Some(params_body) = params_body else {
        return path.into_owned();
    };
    let params_unescaped = unescape_atom(params_body);
    if let Some(("closed-requirement", closed_body)) = parse_call(&params_unescaped) {
        let mut local_args = Vec::new();
        let mut applied_params = Vec::new();
        for part in top_level_parts(closed_body) {
            match parse_call(part) {
                Some(("local-arguments", inner)) if !inner.is_empty() => {
                    for arg in top_level_parts(inner) {
                        local_args.push(display_type(arg));
                    }
                }
                Some(("parameters", inner)) if !inner.is_empty() => {
                    for param in top_level_parts(inner) {
                        applied_params.push(display_type(param));
                    }
                }
                _ => {}
            }
        }
        let generic = if local_args.is_empty() {
            String::new()
        } else {
            format!("<{}>", local_args.join(", "))
        };
        return format!("{path}{generic}({})", applied_params.join(", "));
    }
    let formatted_params = if params_body.is_empty() {
        Vec::new()
    } else {
        top_level_parts(params_body)
            .map(display_type)
            .collect::<Vec<_>>()
    };
    format!("{path}({})", formatted_params.join(", "))
}

fn unwrap_nested_machine(path: Cow<'_, str>) -> String {
    let Some(nested_marker) = path.find("::nested-machine(") else {
        return path.into_owned();
    };
    let file = &path[..nested_marker];
    let nested = &path[nested_marker + 2..];
    let Some(("nested-machine", body)) = parse_call(nested) else {
        return path.into_owned();
    };
    let mut owner = None;
    let mut leaf = None;
    for part in top_level_parts(body) {
        match parse_call(part) {
            Some(("owner", inner)) => owner = Some(display_type(inner)),
            Some(("name", inner)) => leaf = Some(unescape_atom(inner).into_owned()),
            _ => {}
        }
    }
    if let (Some(owner), Some(leaf)) = (owner, leaf) {
        let owner_name = owner.rsplit("::").next().unwrap_or(&owner);
        let owner_name = owner_name.split('#').next().unwrap_or(owner_name);
        match path {
            Cow::Borrowed(_) => format!("{file}::{owner_name}::{leaf}"),
            Cow::Owned(mut decoded) => {
                // The authored components fit in the decoded identity's storage.
                decoded.truncate(nested_marker);
                decoded.push_str("::");
                decoded.push_str(owner_name);
                decoded.push_str("::");
                decoded.push_str(&leaf);
                decoded
            }
        }
    } else {
        path.into_owned()
    }
}

fn parse_call(text: &str) -> Option<(&str, &str)> {
    let bytes = text.as_bytes();
    if bytes.last() != Some(&b')') {
        return None;
    }
    let open = bytes.iter().position(|&b| b == b'(')?;
    let tag = &text[..open];
    if tag.is_empty()
        || !tag
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || byte == b'-' || byte == b'_')
    {
        return None;
    }
    // Confirm the opening `(` matches the final `)` at depth 0.
    let inner = &text[open + 1..text.len() - 1];
    let inner_bytes = inner.as_bytes();
    let mut depth = 0usize;
    let mut index = 0usize;
    // Fast-path ASCII escapes (`< 0x80`) without UTF-8 decoding while still
    // advancing a whole scalar value if a non-ASCII byte follows `\`.
    while index < inner_bytes.len() {
        match inner_bytes[index] {
            b'\\' => {
                if index + 1 >= inner_bytes.len() {
                    return None;
                }
                let next_byte = inner_bytes[index + 1];
                if next_byte < 0x80 {
                    index += 2;
                } else {
                    let ch_len = inner[index + 1..].chars().next()?.len_utf8();
                    index += 1 + ch_len;
                }
            }
            b'(' => {
                depth += 1;
                index += 1;
            }
            b')' => {
                if depth == 0 {
                    return None;
                }
                depth -= 1;
                index += 1;
            }
            _ => {
                index += 1;
            }
        }
    }
    (depth == 0).then_some((tag, inner))
}

struct TopLevelParts<'a> {
    text: &'a str, // Comma-separated payload inside a single `tag(...)` body.
    offset: usize, // Byte cursor at the start of the next top-level part.
    done: bool,    // Set once the trailing part after the last depth-0 comma is yielded.
}

fn top_level_parts(text: &str) -> TopLevelParts<'_> {
    TopLevelParts {
        text,
        offset: 0,
        done: text.is_empty(),
    }
}

impl<'a> Iterator for TopLevelParts<'a> {
    type Item = &'a str;

    fn next(&mut self) -> Option<Self::Item> {
        if self.done {
            return None;
        }
        let bytes = self.text.as_bytes();
        let start = self.offset;
        let mut index = start;
        let mut depth = 0usize;
        while index < bytes.len() {
            match bytes[index] {
                b'\\' => {
                    if index + 1 >= bytes.len() {
                        index += 1;
                    } else if bytes[index + 1] < 0x80 {
                        index += 2;
                    } else {
                        let ch_len = self.text[index + 1..]
                            .chars()
                            .next()
                            .map_or(0, char::len_utf8);
                        index += 1 + ch_len;
                    }
                }
                b'(' => {
                    depth += 1;
                    index += 1;
                }
                b')' => {
                    depth = depth.saturating_sub(1);
                    index += 1;
                }
                b',' if depth == 0 => {
                    self.offset = index + 1;
                    return Some(&self.text[start..index]);
                }
                _ => {
                    index += 1;
                }
            }
        }
        self.done = true;
        self.offset = bytes.len();
        Some(&self.text[start..])
    }
}

fn unescape_atom(raw: &str) -> Cow<'_, str> {
    let Some(first_backslash) = raw.as_bytes().iter().position(|&b| b == b'\\') else {
        return Cow::Borrowed(raw);
    };
    let bytes = raw.as_bytes();
    let mut unescaped = String::with_capacity(raw.len());
    let mut index = first_backslash;
    let mut chunk_start = 0usize;
    while index < bytes.len() {
        if bytes[index] == b'\\' {
            if chunk_start < index {
                unescaped.push_str(&raw[chunk_start..index]);
            }
            if index + 1 >= bytes.len() {
                unescaped.push('\\');
                index += 1;
                chunk_start = index;
            } else if bytes[index + 1] < 0x80 {
                unescaped.push(bytes[index + 1] as char);
                index += 2;
                chunk_start = index;
            } else if let Some(ch) = raw[index + 1..].chars().next() {
                unescaped.push(ch);
                index += 1 + ch.len_utf8();
                chunk_start = index;
            } else {
                index += 1;
                chunk_start = index;
            }
        } else {
            index += 1;
        }
    }
    if chunk_start < bytes.len() {
        unescaped.push_str(&raw[chunk_start..]);
    }
    Cow::Owned(unescaped)
}

fn atom_payload(text: &str) -> Option<(Cow<'_, str>, usize)> {
    let bytes = text.as_bytes();
    let mut index = 0usize;
    let mut saw_escape = false;
    while index < bytes.len() {
        match bytes[index] {
            b'\\' => {
                if index + 1 >= bytes.len() {
                    return None;
                }
                saw_escape = true;
                let next_byte = bytes[index + 1];
                if next_byte < 0x80 {
                    index += 2;
                } else {
                    let ch_len = text[index + 1..].chars().next()?.len_utf8();
                    index += 1 + ch_len;
                }
            }
            b')' => {
                let raw = &text[..index];
                let payload = if saw_escape {
                    unescape_atom(raw)
                } else {
                    Cow::Borrowed(raw)
                };
                return Some((payload, index + 1));
            }
            _ => {
                index += 1;
            }
        }
    }
    None
}

#[cfg(test)]
mod tests;
