/*
Support module for `rules`: checks added diff paths for retired trees and
oversized measurement dumps, and scans added Rust `+` lines for test- and
lint-weakening attributes.
*/

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use super::ratchets::{is_product_rel_path, test_module_line_ranges};
use super::show_git_file;

/// The fixture corpus that was deleted from the repository; see tests/README.md.
const RETIRED_CORPUS_ROOT: &str = "tests/omega/";
/// Where a test keeps the few programs it reads.
const KEPT_FIXTURES_ROOT: &str = "tests/fixtures/";
const MEASUREMENTS_ROOT: &str = "wiki/drafts/measurements/";
const MEASUREMENT_LINE_LIMIT: usize = 300;

pub(super) fn diff_hygiene_violations(changes: &[(char, String)]) -> Vec<String> {
    // Git reports moves as deletions and additions here. Moving a directory
    // under tools/ may carry existing scripts with it.
    let deleted_python_paths: BTreeSet<&str> = changes
        .iter()
        .filter(|(status, path)| *status == 'D' && path.ends_with(".py"))
        .map(|(_, path)| path.as_str())
        .collect();
    let mut violations = Vec::new();
    for (status, path) in changes {
        if *status != 'A' {
            continue;
        }
        if path.starts_with(RETIRED_CORPUS_ROOT) {
            violations.push(format!(
                "{path}: {RETIRED_CORPUS_ROOT} is retired and nothing runs it (tests/README.md); keep a program a test needs beside that test, under its crate’s {KEPT_FIXTURES_ROOT}"
            ));
        } else if path.starts_with("tools/swarm/waves/") {
            violations.push(format!(
                "{path}: swarm wave state belongs in ignored build/swarm/<wave>/, not tools/swarm/waves/"
            ));
        } else if let Some(original_path) = path.strip_prefix("tools/")
            && path.ends_with(".py")
            && !deleted_python_paths.contains(original_path)
        {
            violations.push(format!(
                "{path}: Python repository tooling is retired; implement developer and CI tooling in Rust under `tools/xtask/` (`cargo xtask`)"
            ));
        }
    }
    violations
}

pub(super) fn measurement_violations(root: &Path, changes: &[(char, String)]) -> Vec<String> {
    let mut violations = Vec::new();
    for (status, path) in changes {
        if *status == 'A' && path.starts_with(MEASUREMENTS_ROOT) {
            if !path.ends_with(".md") {
                violations.push(format!(
                    "{path}: raw run data stays out of git. Commit a .md summary and link the data by a pinned commit, or keep it in the claim note"
                ));
            } else {
                let contents = match show_git_file(root, "HEAD", path) {
                    Ok(contents) => contents,
                    Err(error) => {
                        violations.push(error);
                        continue;
                    }
                };
                let lines = contents.lines().count();
                if lines > MEASUREMENT_LINE_LIMIT {
                    violations.push(format!(
                        "{path}: {lines} lines; a measurement summary is at most {MEASUREMENT_LINE_LIMIT}. Keep the numbers that decide something and link the raw data by a pinned commit"
                    ));
                }
            }
        }
    }
    violations
}

fn is_rust_identifier_prefix_byte(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || byte == b'_' || byte >= 0x80
}

fn push_masked_slice(output: &mut String, slice: &str) {
    for byte in slice.bytes() {
        output.push(if byte == b'\n' { '\n' } else { ' ' });
    }
}

fn match_char_or_byte_literal_body(
    source: &str,
    body_start_index: usize,
    is_byte_literal: bool,
) -> Option<usize> {
    let bytes = source.as_bytes();
    let first_byte = *bytes.get(body_start_index)?;
    if first_byte == b'\\' {
        let escape_byte = *bytes.get(body_start_index + 1)?;
        if !is_byte_literal && escape_byte == b'u' && bytes.get(body_start_index + 2) == Some(&b'{')
        {
            let mut scan_index = body_start_index + 3;
            let mut has_hex_digit = false;
            while scan_index < bytes.len()
                && (bytes[scan_index].is_ascii_hexdigit() || bytes[scan_index] == b'_')
            {
                if bytes[scan_index].is_ascii_hexdigit() {
                    has_hex_digit = true;
                }
                scan_index += 1;
            }
            if has_hex_digit
                && bytes.get(scan_index) == Some(&b'}')
                && bytes.get(scan_index + 1) == Some(&b'\'')
            {
                return Some(scan_index + 2);
            }
            return None;
        }
        if escape_byte == b'x' {
            if bytes
                .get(body_start_index + 2)
                .is_some_and(u8::is_ascii_hexdigit)
                && bytes
                    .get(body_start_index + 3)
                    .is_some_and(u8::is_ascii_hexdigit)
                && bytes.get(body_start_index + 4) == Some(&b'\'')
            {
                return Some(body_start_index + 5);
            }
            return None;
        }
        if matches!(
            escape_byte,
            b'\'' | b'"' | b'\\' | b'n' | b'r' | b't' | b'0'
        ) && bytes.get(body_start_index + 2) == Some(&b'\'')
        {
            return Some(body_start_index + 3);
        }
        return None;
    }

    if matches!(first_byte, b'\'' | b'\n' | b'\r') {
        return None;
    }
    if is_byte_literal {
        if first_byte < 0x80 && bytes.get(body_start_index + 1) == Some(&b'\'') {
            return Some(body_start_index + 2);
        }
        return None;
    }
    let character = source[body_start_index..].chars().next()?;
    let closing_quote_index = body_start_index + character.len_utf8();
    if bytes.get(closing_quote_index) == Some(&b'\'') {
        Some(closing_quote_index + 1)
    } else {
        None
    }
}

fn match_char_or_byte_literal(source: &str, start_index: usize) -> Option<usize> {
    let bytes = source.as_bytes();
    let has_valid_prefix_boundary =
        start_index == 0 || !is_rust_identifier_prefix_byte(bytes[start_index - 1]);
    if bytes[start_index] == b'b'
        && has_valid_prefix_boundary
        && bytes.get(start_index + 1) == Some(&b'\'')
    {
        return match_char_or_byte_literal_body(source, start_index + 2, true);
    }
    if bytes[start_index] == b'\'' {
        return match_char_or_byte_literal_body(source, start_index + 1, false);
    }
    None
}

/// Replace Rust line comments (`//...`), nested block comments (`/* ... */`),
/// string literals (`"..."`, `b"..."`, `c"..."`, `r#"..."#`, `br#"..."#`,
/// `cr#"..."#`), and char/byte literals (`'...'`, `b'...'`) with ASCII spaces
/// while preserving every `\n` byte and exact byte offsets.
pub(super) fn mask_rust_comments_and_literals(source: &str) -> String {
    let bytes = source.as_bytes();
    let mut masked_source = String::with_capacity(source.len());
    let mut byte_index = 0usize;
    while byte_index < bytes.len() {
        // Line comment (`//...` through end of line, keeping `\n`).
        if bytes[byte_index] == b'/' && bytes.get(byte_index + 1) == Some(&b'/') {
            let mut comment_end_index = byte_index + 2;
            while comment_end_index < bytes.len() && bytes[comment_end_index] != b'\n' {
                comment_end_index += 1;
            }
            push_masked_slice(&mut masked_source, &source[byte_index..comment_end_index]);
            byte_index = comment_end_index;
            continue;
        }
        // Nested block comment (`/* ... */`).
        if bytes[byte_index] == b'/' && bytes.get(byte_index + 1) == Some(&b'*') {
            let mut comment_end_index = byte_index + 2;
            let mut nesting_depth = 1usize;
            while nesting_depth > 0 && comment_end_index < bytes.len() {
                if bytes[comment_end_index] == b'/'
                    && bytes.get(comment_end_index + 1) == Some(&b'*')
                {
                    nesting_depth += 1;
                    comment_end_index += 2;
                } else if bytes[comment_end_index] == b'*'
                    && bytes.get(comment_end_index + 1) == Some(&b'/')
                {
                    nesting_depth -= 1;
                    comment_end_index += 2;
                } else {
                    comment_end_index += 1;
                }
            }
            push_masked_slice(&mut masked_source, &source[byte_index..comment_end_index]);
            byte_index = comment_end_index;
            continue;
        }

        let has_valid_prefix_boundary =
            byte_index == 0 || !is_rust_identifier_prefix_byte(bytes[byte_index - 1]);

        // Raw string literal: `r"..."`, `r#"..."#`, `br#"..."#`, `cr#"..."#`.
        let raw_prefix_r_index = if has_valid_prefix_boundary && bytes[byte_index] == b'r' {
            Some(byte_index)
        } else if has_valid_prefix_boundary
            && matches!(bytes[byte_index], b'b' | b'c')
            && bytes.get(byte_index + 1) == Some(&b'r')
        {
            Some(byte_index + 1)
        } else {
            None
        };
        if let Some(raw_r_index) = raw_prefix_r_index {
            let mut raw_string_index = raw_r_index + 1;
            let mut delimiter_hash_count = 0usize;
            while raw_string_index < bytes.len() && bytes[raw_string_index] == b'#' {
                delimiter_hash_count += 1;
                raw_string_index += 1;
            }
            if bytes.get(raw_string_index) == Some(&b'"') {
                raw_string_index += 1;
                while raw_string_index < bytes.len() {
                    if bytes[raw_string_index] == b'"' {
                        let mut closing_hash_index = raw_string_index + 1;
                        let mut matched_hash_count = 0usize;
                        while matched_hash_count < delimiter_hash_count
                            && closing_hash_index < bytes.len()
                            && bytes[closing_hash_index] == b'#'
                        {
                            matched_hash_count += 1;
                            closing_hash_index += 1;
                        }
                        if matched_hash_count == delimiter_hash_count {
                            raw_string_index = closing_hash_index;
                            break;
                        }
                    }
                    raw_string_index += 1;
                }
                push_masked_slice(&mut masked_source, &source[byte_index..raw_string_index]);
                byte_index = raw_string_index;
                continue;
            }
        }

        // Regular, byte, or C string literal: `"..."`, `b"..."`, `c"..."`.
        let string_quote_index = if bytes[byte_index] == b'"' {
            Some(byte_index)
        } else if has_valid_prefix_boundary
            && matches!(bytes[byte_index], b'b' | b'c')
            && bytes.get(byte_index + 1) == Some(&b'"')
        {
            Some(byte_index + 1)
        } else {
            None
        };
        if let Some(quote_index) = string_quote_index {
            let mut string_scan_index = quote_index + 1;
            while string_scan_index < bytes.len() {
                if bytes[string_scan_index] == b'\\' {
                    string_scan_index += 1;
                    if let Some(escaped_character) = source[string_scan_index..].chars().next() {
                        string_scan_index += escaped_character.len_utf8();
                    }
                    continue;
                }
                if bytes[string_scan_index] == b'"' {
                    string_scan_index += 1;
                    break;
                }
                string_scan_index += 1;
            }
            push_masked_slice(&mut masked_source, &source[byte_index..string_scan_index]);
            byte_index = string_scan_index;
            continue;
        }

        // Char or byte literal (`'x'`, `'"'`, `'\''`, `'\u{...}'`, `b'"'`),
        // without consuming lifetimes (`'a`, `'static`, `'_`) or labels.
        if let Some(literal_end_index) = match_char_or_byte_literal(source, byte_index) {
            push_masked_slice(&mut masked_source, &source[byte_index..literal_end_index]);
            byte_index = literal_end_index;
            continue;
        }

        let character = source[byte_index..]
            .chars()
            .next()
            .expect("byte_index is always a valid UTF-8 boundary within source");
        masked_source.push(character);
        byte_index += character.len_utf8();
    }
    masked_source
}

/// Strip Rust comments, string literals, and char/byte literals from one line
/// so attribute and `unsafe` checks only trigger on real Rust syntax.
pub(crate) fn strip_line_comments_and_strings(line: &str) -> String {
    mask_rust_comments_and_literals(line)
}

/// Extract normalized attribute payloads (`#[...]` / `#![...]`) from one cleaned line.
fn rust_attributes_on_line(clean_line: &str) -> Vec<String> {
    let bytes = clean_line.as_bytes();
    let mut attribute_payloads = Vec::new();
    let mut attribute_scan_index = 0usize;
    while attribute_scan_index < bytes.len() {
        let body_start = if bytes[attribute_scan_index] == b'#' {
            let mut next_index = attribute_scan_index + 1;
            while next_index < bytes.len() && bytes[next_index].is_ascii_whitespace() {
                next_index += 1;
            }
            if bytes.get(next_index) == Some(&b'!') {
                next_index += 1;
                while next_index < bytes.len() && bytes[next_index].is_ascii_whitespace() {
                    next_index += 1;
                }
            }
            if bytes.get(next_index) == Some(&b'[') {
                Some(next_index + 1)
            } else {
                None
            }
        } else {
            None
        };
        if let Some(payload_start_index) = body_start {
            let mut bracket_depth = 1i32;
            let mut payload_scan_index = payload_start_index;
            while bracket_depth > 0 && payload_scan_index < bytes.len() {
                match bytes[payload_scan_index] {
                    b'[' => bracket_depth += 1,
                    b']' => bracket_depth -= 1,
                    _ => {}
                }
                payload_scan_index += 1;
            }
            if bracket_depth == 0 {
                let normalized_payload: String = clean_line
                    [payload_start_index..payload_scan_index - 1]
                    .chars()
                    .filter(|c| !c.is_ascii_whitespace())
                    .collect();
                attribute_payloads.push(normalized_payload);
                attribute_scan_index = payload_scan_index;
                continue;
            }
        }
        attribute_scan_index += 1;
    }
    attribute_payloads
}

fn parse_hunk_new_start(header: &str) -> Option<usize> {
    let plus = header.find('+')?;
    let rest = &header[plus + 1..];
    let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    digits.parse().ok()
}

/// Scan newly added (`+`) lines of a unified Rust diff for test/lint weakening:
/// - `#[ignore]` / `#[ignore = ...]` anywhere
/// - `#[allow(warnings)]` / `#![allow(warnings)]` anywhere
/// - `#[allow(clippy::all)]` / `#![allow(clippy::all)]` anywhere
/// - `#[allow(dead_code)]` / `#![allow(dead_code)]` in production Rust outside `#[cfg(test)]`
pub(super) fn diff_anticheat_violations(root: Option<&Path>, unified_diff: &str) -> Vec<String> {
    let mut violations = Vec::new();
    let mut current_file: Option<String> = None;
    let mut current_line: usize = 0;
    let mut test_ranges_cache: BTreeMap<String, Vec<(usize, usize)>> = BTreeMap::new();

    for raw in unified_diff.lines() {
        if let Some(path) = raw.strip_prefix("+++ b/") {
            current_file = Some(path.to_owned());
            continue;
        }
        if raw.starts_with("+++ ") || raw.starts_with("--- ") {
            continue;
        }
        if raw.starts_with("@@ ") {
            if let Some(start) = parse_hunk_new_start(raw) {
                current_line = start;
            }
            continue;
        }
        let Some(added) = raw.strip_prefix('+') else {
            if raw.starts_with(' ') {
                current_line += 1;
            }
            continue;
        };
        let line_no = current_line;
        current_line += 1;

        let Some(file) = current_file.as_deref() else {
            continue;
        };
        if !file.ends_with(".rs") {
            continue;
        }

        let clean = strip_line_comments_and_strings(added);
        for attr in rust_attributes_on_line(&clean) {
            if attr == "ignore" || attr.starts_with("ignore=") {
                violations.push(format!(
                    "{file}:{line_no}: newly added `#[ignore]` skips a test; fix or delete the test instead of ignoring it"
                ));
                continue;
            }
            let Some(allow_args) = attr
                .strip_prefix("allow(")
                .and_then(|s| s.strip_suffix(')'))
            else {
                continue;
            };
            for item in allow_args.split(',') {
                match item {
                    "warnings" => violations.push(format!(
                        "{file}:{line_no}: newly added `allow(warnings)` hides compiler warnings; fix the underlying warning"
                    )),
                    "clippy::all" => violations.push(format!(
                        "{file}:{line_no}: newly added `allow(clippy::all)` silences all lint checks; fix the lint or narrow it"
                    )),
                    "dead_code" if is_product_rel_path(file) => {
                        // A `-U0` unified diff carries no enclosing module context, so read
                        // the working file once to see if this line sits inside `#[cfg(test)]`.
                        let in_test_mod = if let Some(repo) = root {
                            let ranges = test_ranges_cache
                                .entry(file.to_owned())
                                .or_insert_with(|| {
                                    fs::read_to_string(repo.join(file))
                                        .map(|text| test_module_line_ranges(&text))
                                        .unwrap_or_default()
                                });
                            ranges
                                .iter()
                                .any(|&(lo, hi)| line_no >= lo && line_no <= hi)
                        } else {
                            false
                        };
                        if !in_test_mod {
                            violations.push(format!(
                                "{file}:{line_no}: newly added `allow(dead_code)` in production code; delete unused code instead of silencing the warning"
                            ));
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    violations
}
