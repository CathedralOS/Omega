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
            split_top_level(body)
                .into_iter()
                .find_map(|part| parse_call(part).filter(|(tag, _)| *tag == "path"))
                .map(|(_, authored)| unwrap_nested_machine(&unescape_atom(authored)))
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
            let args = split_top_level(body);
            for arg in args {
                if let Some(("path", authored)) = parse_call(arg) {
                    return unwrap_nested_machine(&unescape_atom(authored));
                }
            }
            text.to_owned()
        }
        "ref" => {
            let args = split_top_level(body);
            match args.as_slice() {
                [referent] => format!("@{}", display_type(referent)),
                [first, second] if parse_call(first) == Some(("mutable", "yes")) => {
                    format!("@mutable {}", display_type(second))
                }
                [_, referent] => format!("@{}", display_type(referent)),
                _ => text.to_owned(),
            }
        }
        "ref-mut" | "mut-ref" | "ref-write" => {
            let args = split_top_level(body);
            let ([referent] | [referent, _]) = args.as_slice() else {
                return text.to_owned();
            };
            let access = if tag == "ref-write" {
                "write"
            } else {
                "mutable"
            };
            format!("@{access} {}", display_type(referent))
        }
        "array" => {
            let args = split_top_level(body);
            if let [element, length] = args.as_slice() {
                format!("[{}; {}]", display_type(element), display_type(length))
            } else {
                text.to_owned()
            }
        }
        "slice" => format!("[{}]", display_type(body)),
        "parameter" => {
            let args = split_top_level(body);
            let mut is_const = false;
            let mut ty = None;
            for arg in args {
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
    for part in split_top_level(body) {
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
        for part in split_top_level(closed_body) {
            match parse_call(part) {
                Some(("local-arguments", inner)) if !inner.is_empty() => {
                    for arg in split_top_level(inner) {
                        local_args.push(display_type(arg));
                    }
                }
                Some(("parameters", inner)) if !inner.is_empty() => {
                    for param in split_top_level(inner) {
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
        split_top_level(params_body)
            .into_iter()
            .map(display_type)
            .collect::<Vec<_>>()
    };
    format!("{path}({})", formatted_params.join(", "))
}

fn unwrap_nested_machine(path: &str) -> String {
    let Some(nested_marker) = path.find("::nested-machine(") else {
        return path.to_owned();
    };
    let file = &path[..nested_marker];
    let nested = &path[nested_marker + 2..];
    let Some(("nested-machine", body)) = parse_call(nested) else {
        return path.to_owned();
    };
    let mut owner = None;
    let mut leaf = None;
    for part in split_top_level(body) {
        match parse_call(part) {
            Some(("owner", inner)) => owner = Some(display_type(inner)),
            Some(("name", inner)) => leaf = Some(unescape_atom(inner).into_owned()),
            _ => {}
        }
    }
    if let (Some(owner), Some(leaf)) = (owner, leaf) {
        let owner_name = owner.rsplit("::").next().unwrap_or(&owner);
        let owner_name = owner_name.split('#').next().unwrap_or(owner_name);
        format!("{file}::{owner_name}::{leaf}")
    } else {
        path.to_owned()
    }
}

fn parse_call(text: &str) -> Option<(&str, &str)> {
    let open = text.find('(')?;
    if !text.ends_with(')') {
        return None;
    }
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
    let mut depth = 0usize;
    let mut chars = inner.chars();
    while let Some(ch) = chars.next() {
        match ch {
            '\\' => {
                chars.next()?;
            }
            '(' => depth += 1,
            ')' => {
                if depth == 0 {
                    return None;
                }
                depth -= 1;
            }
            _ => {}
        }
    }
    (depth == 0).then_some((tag, inner))
}

fn split_top_level(text: &str) -> Vec<&str> {
    if text.is_empty() {
        return Vec::new();
    }
    let mut parts = Vec::new();
    let mut depth = 0usize;
    let mut start = 0usize;
    let mut chars = text.char_indices();
    while let Some((index, ch)) = chars.next() {
        match ch {
            '\\' => {
                let _ = chars.next();
            }
            '(' => depth += 1,
            ')' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                parts.push(&text[start..index]);
                start = index + 1;
            }
            _ => {}
        }
    }
    parts.push(&text[start..]);
    parts
}

fn unescape_atom(raw: &str) -> Cow<'_, str> {
    if !raw.contains('\\') {
        return Cow::Borrowed(raw);
    }
    let mut unescaped = String::with_capacity(raw.len());
    let mut chars = raw.chars();
    while let Some(character) = chars.next() {
        unescaped.push(if character == '\\' {
            chars.next().unwrap_or(character)
        } else {
            character
        });
    }
    Cow::Owned(unescaped)
}

fn atom_payload(text: &str) -> Option<(Cow<'_, str>, usize)> {
    let mut characters = text.char_indices();
    while let Some((offset, character)) = characters.next() {
        match character {
            '\\' => {
                characters.next()?;
            }
            ')' => {
                let raw = &text[..offset];
                return Some((unescape_atom(raw), offset + 1));
            }
            _ => {}
        }
    }
    None
}

#[cfg(test)]
mod tests;
