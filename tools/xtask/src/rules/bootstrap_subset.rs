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
    let mut byte_index = 0usize;
    let mut line = 1usize;
    let mut depth = 0usize;

    while byte_index < bytes.len() {
        let byte = bytes[byte_index];

        if byte == b'\n' {
            line += 1;
            byte_index += 1;
            continue;
        }
        if byte.is_ascii_whitespace() {
            byte_index += 1;
            continue;
        }

        // Line comment: `// ...`
        if byte == b'/' && bytes.get(byte_index + 1) == Some(&b'/') {
            byte_index += 2;
            while byte_index < bytes.len() && bytes[byte_index] != b'\n' {
                byte_index += 1;
            }
            continue;
        }

        // Nested block comment: `/* ... */`
        if byte == b'/' && bytes.get(byte_index + 1) == Some(&b'*') {
            byte_index += 2;
            let mut comment_depth = 1usize;
            while byte_index < bytes.len() && comment_depth > 0 {
                if bytes[byte_index] == b'\n' {
                    line += 1;
                    byte_index += 1;
                } else if bytes[byte_index] == b'/' && bytes.get(byte_index + 1) == Some(&b'*') {
                    comment_depth += 1;
                    byte_index += 2;
                } else if bytes[byte_index] == b'*' && bytes.get(byte_index + 1) == Some(&b'/') {
                    comment_depth -= 1;
                    byte_index += 2;
                } else {
                    byte_index += 1;
                }
            }
            continue;
        }

        // Raw string literal: `r"..."` or `r#"..."#`
        if byte == b'r' {
            let mut opening_hash_count = 0usize;
            let mut raw_string_quote_index = byte_index + 1;
            while bytes.get(raw_string_quote_index) == Some(&b'#') {
                opening_hash_count += 1;
                raw_string_quote_index += 1;
            }
            if bytes.get(raw_string_quote_index) == Some(&b'"') {
                byte_index = raw_string_quote_index + 1;
                while byte_index < bytes.len() {
                    if bytes[byte_index] == b'\n' {
                        line += 1;
                        byte_index += 1;
                    } else if bytes[byte_index] == b'"' {
                        let mut closing_hash_count = 0usize;
                        while closing_hash_count < opening_hash_count
                            && bytes.get(byte_index + 1 + closing_hash_count) == Some(&b'#')
                        {
                            closing_hash_count += 1;
                        }
                        if closing_hash_count == opening_hash_count {
                            byte_index += 1 + opening_hash_count;
                            break;
                        }
                        byte_index += 1;
                    } else {
                        byte_index += 1;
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
        if byte == b'"' {
            let start_line = line;
            byte_index += 1;
            while byte_index < bytes.len() {
                if bytes[byte_index] == b'\\' {
                    if bytes.get(byte_index + 1) == Some(&b'\n') {
                        line += 1;
                    }
                    byte_index = (byte_index + 2).min(bytes.len());
                } else if bytes[byte_index] == b'\n' {
                    line += 1;
                    byte_index += 1;
                } else if bytes[byte_index] == b'"' {
                    byte_index += 1;
                    break;
                } else {
                    byte_index += 1;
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
        if byte == b'\'' {
            if bytes.get(byte_index + 1) == Some(&b'\\')
                && bytes.get(byte_index + 3) == Some(&b'\'')
            {
                byte_index += 4;
                tokens.push(Token {
                    text: "''".to_owned(),
                    line,
                    depth,
                });
                continue;
            }
            if bytes
                .get(byte_index + 1)
                .is_some_and(|&c| c != b'\n' && c != b'\'')
                && bytes.get(byte_index + 2) == Some(&b'\'')
            {
                byte_index += 3;
                tokens.push(Token {
                    text: "''".to_owned(),
                    line,
                    depth,
                });
                continue;
            }
        }

        // Character/lifetime-free punctuation tracking brace depth
        if byte == b'{' {
            tokens.push(Token {
                text: "{".to_owned(),
                line,
                depth,
            });
            depth += 1;
            byte_index += 1;
            continue;
        }
        if byte == b'}' {
            depth = depth.saturating_sub(1);
            tokens.push(Token {
                text: "}".to_owned(),
                line,
                depth,
            });
            byte_index += 1;
            continue;
        }

        // Double-colon `::`
        if byte == b':' && bytes.get(byte_index + 1) == Some(&b':') {
            tokens.push(Token {
                text: "::".to_owned(),
                line,
                depth,
            });
            byte_index += 2;
            continue;
        }

        // Identifier or keyword
        if is_ident_byte(byte) {
            let start = byte_index;
            while byte_index < bytes.len() && is_ident_byte(bytes[byte_index]) {
                byte_index += 1;
            }
            tokens.push(Token {
                text: text[start..byte_index].to_owned(),
                line,
                depth,
            });
            continue;
        }

        // Single-byte punctuation (including `<`, `=`, `;`, `(`, etc.)
        tokens.push(Token {
            text: (byte as char).to_string(),
            line,
            depth,
        });
        byte_index += 1;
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
