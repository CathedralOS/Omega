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

/// Strip Rust line comments (`//...`) and string literals (`"..."`, `r#"..."#`)
/// so attribute checks only trigger on real Rust syntax, never test fixture strings.
pub(crate) fn strip_line_comments_and_strings(line: &str) -> String {
    let bytes = line.as_bytes();
    let mut stripped_line = String::with_capacity(line.len());
    let mut line_byte_index = 0usize;
    while line_byte_index < bytes.len() {
        // Line comment outside string.
        if bytes[line_byte_index] == b'/' && bytes.get(line_byte_index + 1) == Some(&b'/') {
            break;
        }
        // Raw string literal: `r"..."`, `r#"..."#`, `br#"..."#`.
        if bytes[line_byte_index] == b'r'
            && (line_byte_index == 0
                || bytes[line_byte_index - 1] == b'b'
                || !(bytes[line_byte_index - 1].is_ascii_alphanumeric()
                    || bytes[line_byte_index - 1] == b'_'))
        {
            let mut raw_string_index = line_byte_index + 1;
            let mut delimiter_hash_count = 0usize;
            while raw_string_index < bytes.len() && bytes[raw_string_index] == b'#' {
                delimiter_hash_count += 1;
                raw_string_index += 1;
            }
            if raw_string_index < bytes.len() && bytes[raw_string_index] == b'"' {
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
                stripped_line.push(' ');
                line_byte_index = raw_string_index;
                continue;
            }
        }
        // Regular string literal `"..."`.
        if bytes[line_byte_index] == b'"' {
            line_byte_index += 1;
            while line_byte_index < bytes.len() {
                if bytes[line_byte_index] == b'\\' {
                    line_byte_index += 2;
                    continue;
                }
                if bytes[line_byte_index] == b'"' {
                    line_byte_index += 1;
                    break;
                }
                line_byte_index += 1;
            }
            stripped_line.push(' ');
            continue;
        }
        stripped_line.push(bytes[line_byte_index] as char);
        line_byte_index += 1;
    }
    stripped_line
}

/// Extract normalized attribute payloads (`#[...]` / `#![...]`) from one cleaned line.
fn rust_attributes_on_line(clean_line: &str) -> Vec<String> {
    let bytes = clean_line.as_bytes();
    let mut attribute_payloads = Vec::new();
    let mut attribute_scan_index = 0usize;
    while attribute_scan_index < bytes.len() {
        let body_start = if bytes[attribute_scan_index..].starts_with(b"#![") {
            Some(attribute_scan_index + 3)
        } else if bytes[attribute_scan_index..].starts_with(b"#[") {
            Some(attribute_scan_index + 2)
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
