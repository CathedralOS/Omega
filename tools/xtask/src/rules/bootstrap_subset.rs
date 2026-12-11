//! Self-host Omega subset enforcement (`bootstrap/omega/SUBSET.md`).
//!
//! Keeps the Omega-in-Omega compiler source closure within its deliberate
//! monomorphic subset so accidental use of full-Omega declarations in `source/`
//! never silently expands what the Epsilon bootstrap compiler must implement.
//! `source/library/` is deliberately excluded: libraries belong to full Omega.

use std::fs;
use std::path::Path;

use super::{collect_files_with_ext, is_ident_byte};

pub(super) const SELF_HOST_SUBSET_ROOTS: &[&str] = &[
    "source/foundation",
    "source/subsystems/source",
    "source/subsystems/compiler",
    "source/subsystems/interpreter",
    "source/subsystems/package-manager",
    "source/application/construction",
];

const SUBSET_CONTRACT: &str = "bootstrap/omega/SUBSET.md";

#[derive(Debug, Clone, PartialEq, Eq)]
struct Token {
    text: String,
    line: usize,
    depth: usize,
}

/// Tokenize Omega source for subset scanning, skipping `//` comments, nested
/// `/* ... */` comments, normal `"..."` strings, and raw `r"..."`/`r#"..."#`
/// strings while preserving exact 1-based line numbers and brace depth.
fn lex_omega_for_subset(text: &str) -> Vec<Token> {
    let bytes = text.as_bytes();
    let mut tokens = Vec::new();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut depth = 0usize;

    while i < bytes.len() {
        let b = bytes[i];

        if b == b'\n' {
            line += 1;
            i += 1;
            continue;
        }
        if b.is_ascii_whitespace() {
            i += 1;
            continue;
        }

        // Line comment: `// ...`
        if b == b'/' && bytes.get(i + 1) == Some(&b'/') {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }

        // Nested block comment: `/* ... */`
        if b == b'/' && bytes.get(i + 1) == Some(&b'*') {
            i += 2;
            let mut comment_depth = 1usize;
            while i < bytes.len() && comment_depth > 0 {
                if bytes[i] == b'\n' {
                    line += 1;
                    i += 1;
                } else if bytes[i] == b'/' && bytes.get(i + 1) == Some(&b'*') {
                    comment_depth += 1;
                    i += 2;
                } else if bytes[i] == b'*' && bytes.get(i + 1) == Some(&b'/') {
                    comment_depth -= 1;
                    i += 2;
                } else {
                    i += 1;
                }
            }
            continue;
        }

        // Raw string literal: `r"..."` or `r#"..."#`
        if b == b'r' {
            let mut hashes = 0usize;
            let mut j = i + 1;
            while bytes.get(j) == Some(&b'#') {
                hashes += 1;
                j += 1;
            }
            if bytes.get(j) == Some(&b'"') {
                i = j + 1;
                while i < bytes.len() {
                    if bytes[i] == b'\n' {
                        line += 1;
                        i += 1;
                    } else if bytes[i] == b'"' {
                        let mut matched = 0usize;
                        while matched < hashes && bytes.get(i + 1 + matched) == Some(&b'#') {
                            matched += 1;
                        }
                        if matched == hashes {
                            i += 1 + hashes;
                            break;
                        }
                        i += 1;
                    } else {
                        i += 1;
                    }
                }
                tokens.push(Token {
                    text: "\"\"".to_owned(),
                    line,
                    depth,
                });
                continue;
            }
        }

        // Normal string literal: `"..."` with `\` escapes
        if b == b'"' {
            let start_line = line;
            i += 1;
            while i < bytes.len() {
                if bytes[i] == b'\\' {
                    if bytes.get(i + 1) == Some(&b'\n') {
                        line += 1;
                    }
                    i = (i + 2).min(bytes.len());
                } else if bytes[i] == b'\n' {
                    line += 1;
                    i += 1;
                } else if bytes[i] == b'"' {
                    i += 1;
                    break;
                } else {
                    i += 1;
                }
            }
            tokens.push(Token {
                text: "\"\"".to_owned(),
                line: start_line,
                depth,
            });
            continue;
        }

        // Character literal: `'x'` or `'\n'` (avoid treating `'"'` as a string start)
        if b == b'\'' {
            if bytes.get(i + 1) == Some(&b'\\') && bytes.get(i + 3) == Some(&b'\'') {
                i += 4;
                tokens.push(Token {
                    text: "''".to_owned(),
                    line,
                    depth,
                });
                continue;
            }
            if bytes.get(i + 1).is_some_and(|&c| c != b'\n' && c != b'\'')
                && bytes.get(i + 2) == Some(&b'\'')
            {
                i += 3;
                tokens.push(Token {
                    text: "''".to_owned(),
                    line,
                    depth,
                });
                continue;
            }
        }

        // Character/lifetime-free punctuation tracking brace depth
        if b == b'{' {
            tokens.push(Token {
                text: "{".to_owned(),
                line,
                depth,
            });
            depth += 1;
            i += 1;
            continue;
        }
        if b == b'}' {
            depth = depth.saturating_sub(1);
            tokens.push(Token {
                text: "}".to_owned(),
                line,
                depth,
            });
            i += 1;
            continue;
        }

        // Double-colon `::`
        if b == b':' && bytes.get(i + 1) == Some(&b':') {
            tokens.push(Token {
                text: "::".to_owned(),
                line,
                depth,
            });
            i += 2;
            continue;
        }

        // Identifier or keyword
        if is_ident_byte(b) {
            let start = i;
            while i < bytes.len() && is_ident_byte(bytes[i]) {
                i += 1;
            }
            tokens.push(Token {
                text: text[start..i].to_owned(),
                line,
                depth,
            });
            continue;
        }

        // Single-byte punctuation (including `<`, `=`, `;`, `(`, etc.)
        tokens.push(Token {
            text: (b as char).to_string(),
            line,
            depth,
        });
        i += 1;
    }

    tokens
}

fn is_identifier(text: &str) -> bool {
    let mut bytes = text.bytes();
    let Some(first) = bytes.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == b'_') && bytes.all(is_ident_byte)
}

fn is_statement_or_item_start(tokens: &[Token], token_index: usize) -> bool {
    if token_index == 0 {
        return true;
    }
    matches!(
        tokens[token_index - 1].text.as_str(),
        ";" | "{" | "}" | "public" | "boundary"
    )
}

pub(super) fn check_source_text(rel_path: &str, text: &str) -> Vec<String> {
    let tokens = lex_omega_for_subset(text);
    let mut violations = Vec::new();
    let mut token_index = 0usize;

    while token_index < tokens.len() {
        let token = &tokens[token_index];
        let following_token_text = tokens.get(token_index + 1).map(|t| t.text.as_str());
        let second_following_token_text = tokens.get(token_index + 2).map(|t| t.text.as_str());
        let third_following_token_text = tokens.get(token_index + 3).map(|t| t.text.as_str());

        // Top-level declaration guards (depth == 0, item start)
        if token.depth == 0 && is_statement_or_item_start(&tokens, token_index) {
            match token.text.as_str() {
                "boundary" if following_token_text == Some("trait") => {
                    violations.push(format!(
                        "{rel_path}:{}: `boundary trait` declaration is outside the self-host subset ({SUBSET_CONTRACT})",
                        token.line
                    ));
                    token_index += 2;
                    continue;
                }
                "boundary" if following_token_text == Some("data") => {
                    violations.push(format!(
                        "{rel_path}:{}: `boundary data` declaration is outside the self-host subset ({SUBSET_CONTRACT})",
                        token.line
                    ));
                    token_index += 2;
                    continue;
                }
                "trait" if following_token_text.is_some_and(|n| is_identifier(n) || n == "<") => {
                    violations.push(format!(
                        "{rel_path}:{}: `trait` declaration is outside the self-host subset ({SUBSET_CONTRACT})",
                        token.line
                    ));
                    token_index += 2;
                    continue;
                }
                "conformance" => {
                    violations.push(format!(
                        "{rel_path}:{}: `conformance` declaration is outside the self-host subset ({SUBSET_CONTRACT})",
                        token.line
                    ));
                    token_index += 1;
                    continue;
                }
                "domain" => {
                    violations.push(format!(
                        "{rel_path}:{}: `domain` declaration is outside the self-host subset ({SUBSET_CONTRACT})",
                        token.line
                    ));
                    token_index += 1;
                    continue;
                }
                "alias" if following_token_text.is_some_and(is_identifier) => {
                    violations.push(format!(
                        "{rel_path}:{}: `alias` declaration is outside the self-host subset ({SUBSET_CONTRACT})",
                        token.line
                    ));
                    token_index += 2;
                    continue;
                }
                "lemma" | "axiom" | "theorem" | "proof"
                    if following_token_text.is_some_and(is_identifier) =>
                {
                    violations.push(format!(
                        "{rel_path}:{}: `{}` declaration is outside the self-host subset ({SUBSET_CONTRACT})",
                        token.line, token.text
                    ));
                    token_index += 2;
                    continue;
                }
                "data"
                    if following_token_text.is_some_and(is_identifier)
                        && second_following_token_text == Some("<") =>
                {
                    violations.push(format!(
                        "{rel_path}:{}: generic/lifetime `data {}<...>` declaration is outside the self-host subset ({SUBSET_CONTRACT})",
                        token.line,
                        following_token_text.unwrap_or_default()
                    ));
                    token_index += 3;
                    continue;
                }
                "data"
                    if following_token_text.is_some_and(is_identifier)
                        && second_following_token_text == Some("=")
                        && third_following_token_text == Some("machine") =>
                {
                    violations.push(format!(
                        "{rel_path}:{}: callable alias `data {} = machine...` is outside the self-host subset ({SUBSET_CONTRACT})",
                        token.line,
                        following_token_text.unwrap_or_default()
                    ));
                    token_index += 4;
                    continue;
                }
                _ => {}
            }

            // Conformance form: `Type satisfies Trait ...` at top level.
            if is_identifier(&token.text)
                && following_token_text == Some("satisfies")
                && second_following_token_text.is_some_and(is_identifier)
            {
                violations.push(format!(
                    "{rel_path}:{}: conformance `{} satisfies {}` is outside the self-host subset ({SUBSET_CONTRACT})",
                    token.line,
                    token.text,
                    second_following_token_text.unwrap_or_default()
                ));
                token_index += 3;
                continue;
            }
        }

        // Any-depth guards (apply to free and nested declarations/expressions)
        if token.text == "machine"
            && is_statement_or_item_start(&tokens, token_index)
            && following_token_text.is_some_and(is_identifier)
            && second_following_token_text == Some("<")
        {
            violations.push(format!(
                "{rel_path}:{}: generic/lifetime `machine {}<...>` declaration is outside the self-host subset ({SUBSET_CONTRACT})",
                token.line,
                following_token_text.unwrap_or_default()
            ));
            token_index += 3;
            continue;
        }

        if token.text == "assembly" && following_token_text == Some("{") {
            violations.push(format!(
                "{rel_path}:{}: inline `assembly {{ ... }}` is outside the self-host subset ({SUBSET_CONTRACT})",
                token.line
            ));
            token_index += 2;
            continue;
        }

        if token.text == "Build"
            && following_token_text == Some("::")
            && second_following_token_text == Some("enable_unsafe")
        {
            violations.push(format!(
                "{rel_path}:{}: `Build::enable_unsafe` is outside the self-host subset ({SUBSET_CONTRACT})",
                token.line
            ));
            token_index += 3;
            continue;
        }

        if token.text == "Unsafe"
            && tokens
                .get(token_index.saturating_sub(1))
                .is_some_and(|previous_token| {
                    previous_token.text == "reaches" || previous_token.text == "::"
                })
        {
            violations.push(format!(
                "{rel_path}:{}: `Unsafe` reach is outside the self-host subset ({SUBSET_CONTRACT})",
                token.line
            ));
        }

        token_index += 1;
    }

    violations
}

pub(super) fn bootstrap_subset_violations(root: &Path) -> Vec<String> {
    let mut files = Vec::new();
    let mut violations = Vec::new();

    for dir in SELF_HOST_SUBSET_ROOTS {
        let configured = root.join(dir);
        if let Err(error) = collect_files_with_ext(&configured, root, "omg", &mut files) {
            violations.push(error);
        }
    }

    for path in files {
        // Test modules (`*_test.omg`) are outside the self-host compiler closure
        // and use full-Omega requirement traits and generic test adapters
        // (matching `boundary/source_pipeline.rs`).
        if path
            .file_name()
            .and_then(|name| name.to_str())
            .is_some_and(|name| name.ends_with("_test.omg"))
        {
            continue;
        }
        let rel = path
            .strip_prefix(root)
            .unwrap_or(&path)
            .to_string_lossy()
            .replace('\\', "/");
        match fs::read_to_string(&path) {
            Ok(text) => violations.extend(check_source_text(&rel, &text)),
            Err(error) => violations.push(format!("{rel}: {error}")),
        }
    }

    violations
}
