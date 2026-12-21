/*
Support module for `rules`: computes the seven repository count ratchets and
checking interior-state scans, formats baseline files, and enforces monotonic
ceilings.
*/

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use super::{collect_files_with_ext, is_ident_byte};
use crate::repository::RUST_ROOT;

const READS_BASELINE: &str = "tools/ratchets/source_text_reads.txt";
const STATUS_BASELINE: &str = "tools/ratchets/contract_status_phrases.txt";
pub(super) const SEMANTIC_RECORDS: &str =
    "source-rust/subsystems/compiler/foundation/semantic-records/src";
const DENSE_MAP_BASELINE: &str = "tools/ratchets/dense_id_maps.txt";
const CACHE_STATE_BASELINE: &str = "tools/ratchets/cache_state.txt";
const PLACE_TRANSPORT_BASELINE: &str = "tools/ratchets/place_transport.txt";
const WORKSPACE_CRATE_COUNT_BASELINE: &str = "tools/ratchets/workspace_crate_count.txt";
const FAIL_OPEN_BASELINE: &str = "tools/ratchets/fail_open_patterns.txt";
const FAIL_OPEN_SILENT_DROPS_BASELINE: &str = "tools/ratchets/fail_open_silent_drops.txt";
const FAIL_OPEN_RUST_ROOTS: &[&str] = &[
    "source-rust/subsystems/compiler",
    "source-rust/subsystems/interpreter",
];
const FAIL_OPEN_IS_NONE_OR_ROOTS: &[&str] = &[
    "source-rust/subsystems/compiler/source-to-psi/pipeline/03_check",
    "source-rust/subsystems/compiler/psi/semantics",
    "source-rust/subsystems/compiler/psi/artifact",
    "source-rust/subsystems/interpreter",
];
const FAIL_OPEN_OMEGA_ROOT: &str = "source/subsystems/compiler";
// Source checking and the portable representations that carry facts into Psi.
const PLACE_TRANSPORT_ROOTS: &[&str] = &[
    "source-rust/subsystems/compiler/source-to-psi",
    "source-rust/subsystems/compiler/foundation/declaration-identity",
    "source-rust/subsystems/compiler/foundation/declaration-scope",
    "source-rust/subsystems/compiler/foundation/language-core",
    "source-rust/subsystems/compiler/foundation/numeric-literals",
    "source-rust/subsystems/compiler/foundation/numerics",
    "source-rust/subsystems/compiler/foundation/semantic-records",
    "source-rust/subsystems/compiler/foundation/source-provenance",
    "source-rust/subsystems/compiler/psi",
];

/*
    Source preparation and lowered-form checking own their mutable work explicitly.
    Scan every surviving owner for hidden state. A configured root that cannot
    be read is a violation rather than an empty successful scan.
    :CheckingInteriorState
*/
pub(super) const CHECKING_STATE_ROOTS: &[&str] = &[
    "source-rust/subsystems/compiler/source-to-psi/pipeline/01_analyze/04_typed-trees-to-prepared-typed-trees",
    "source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program",
    "source-rust/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-program-to-checked-program",
];
const CHECKING_STATE_FORBIDDEN: &[&str] = &["thread_local!", "RefCell"];

#[cfg(test)]
pub(super) fn checking_interior_state_violations(root: &Path) -> Vec<String> {
    let mut files = Vec::new();
    let mut violations = Vec::new();
    for dir in CHECKING_STATE_ROOTS {
        let configured = root.join(dir);
        if let Err(error) = collect_files_with_ext(&configured, root, "rs", &mut files) {
            violations.push(error);
        }
    }
    for path in files {
        if path
            .file_name()
            .is_some_and(|n| n == "immutable_checking_input.rs")
        {
            continue;
        }
        let text = match fs::read_to_string(&path) {
            Ok(text) => text,
            Err(error) => {
                violations.push(format!("{}: {error}", path.display()));
                continue;
            }
        };
        for token in CHECKING_STATE_FORBIDDEN {
            if text.contains(token) {
                let rel = path
                    .strip_prefix(root)
                    .unwrap_or(&path)
                    .to_string_lossy()
                    .replace('\\', "/");
                violations.push(format!(
                    "{rel}: contains `{token}`. Checking holds no hidden mutable state (immutable_checking_input.rs): pass the state explicitly"
                ));
            }
        }
    }
    violations
}

fn rust_files(root: &Path, directories: &[&str]) -> Result<Vec<PathBuf>, String> {
    let mut files = Vec::new();
    for directory in directories {
        collect_files_with_ext(&root.join(directory), root, "rs", &mut files)?;
    }
    Ok(files)
}

fn is_test_filename(name: &str) -> bool {
    matches!(name, "test.rs" | "tests.rs" | "test.omg" | "tests.omg")
        || name.ends_with("_test.rs")
        || name.ends_with("_tests.rs")
        || name.ends_with("_test.omg")
        || name.ends_with("_tests.omg")
}

pub(super) fn is_product_path(root: &Path, path: &Path) -> bool {
    let Ok(rel) = path.strip_prefix(root) else {
        return false;
    };
    is_product_rel_path(&rel.to_string_lossy().replace('\\', "/"))
}

pub(crate) fn is_product_rel_path(rel: &str) -> bool {
    let has_test_dir = rel.split('/').any(|c| matches!(c, "tests" | "benches"));
    let name = rel.rsplit('/').next().unwrap_or(rel);
    !has_test_dir && !is_test_filename(name)
}

/// 1-based inclusive line ranges of `#[cfg(test)] mod ... { ... }` blocks in `text`.
pub(crate) fn test_module_line_ranges(text: &str) -> Vec<(usize, usize)> {
    let masked = super::diff_hygiene::mask_rust_comments_and_literals(text);
    let mut ranges = Vec::new();
    let bytes = masked.as_bytes();
    let mut offset = 0usize;
    while let Some((relative_start, relative_open_after)) = find_test_module(&masked[offset..]) {
        let start = offset + relative_start;
        let open_after = offset + relative_open_after;
        let mut brace_depth = 1i32;
        let mut scan_index = open_after;
        while brace_depth > 0 && scan_index < bytes.len() {
            match bytes[scan_index] {
                b'{' => brace_depth += 1,
                b'}' => brace_depth -= 1,
                _ => {}
            }
            scan_index += 1;
        }
        let start_line = masked[..start].bytes().filter(|&b| b == b'\n').count() + 1;
        let end_line = masked[..scan_index].bytes().filter(|&b| b == b'\n').count() + 1;
        ranges.push((start_line, end_line));
        offset = scan_index;
    }
    ranges
}

fn product_rust_files(root: &Path, directories: &[&str]) -> Result<Vec<PathBuf>, String> {
    Ok(rust_files(root, directories)?
        .into_iter()
        .filter(|path| is_product_path(root, path))
        .collect())
}

fn count_workspace_crates(root: &Path) -> Result<usize, String> {
    let mut manifests = Vec::new();
    collect_files_with_ext(&root.join(RUST_ROOT), root, "toml", &mut manifests)?;
    Ok(manifests
        .into_iter()
        .filter(|path| path.file_name().is_some_and(|name| name == "Cargo.toml"))
        .count())
}

fn contract_files(root: &Path) -> Result<Vec<PathBuf>, String> {
    let mut files = vec![root.join(super::COMPILER_GUIDE)];
    collect_files_with_ext(&root.join("wiki/spec"), root, "md", &mut files)?;
    Ok(files)
}

pub(super) fn read_baseline(text: &str) -> BTreeMap<String, usize> {
    let mut map = BTreeMap::new();
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        let mut parts = trimmed.splitn(2, char::is_whitespace);
        if let (Some(count_str), Some(path)) = (parts.next(), parts.next())
            && let Ok(count) = count_str.parse::<usize>()
        {
            map.insert(path.trim().to_owned(), count);
        }
    }
    map
}

// --- 1. Source-text reads ---

fn has_source_string_literal(source: &str) -> bool {
    let bytes = source.as_bytes();
    let mut byte_index = 0;
    while byte_index < bytes.len() {
        if bytes[byte_index] == b'"' {
            let literal_start = byte_index + 1;
            let mut literal_end = literal_start;
            while literal_end < bytes.len()
                && bytes[literal_end] != b'"'
                && bytes[literal_end] != b'\n'
            {
                literal_end += 1;
            }
            if literal_end < bytes.len() && bytes[literal_end] == b'"' {
                let literal_text = &source[literal_start..literal_end];
                if literal_text.ends_with(".rs") || literal_text.ends_with(".toml") {
                    return true;
                }
                byte_index = literal_end + 1;
                continue;
            }
        }
        byte_index += 1;
    }
    false
}

fn macro_arguments(text: &str, arguments_start: usize) -> &str {
    let bytes = text.as_bytes();
    let mut parenthesis_depth = 1i32;
    let mut byte_index = arguments_start;
    while parenthesis_depth > 0 && byte_index < bytes.len() {
        match bytes[byte_index] {
            b'(' => parenthesis_depth += 1,
            b')' => parenthesis_depth -= 1,
            _ => {}
        }
        byte_index += 1;
    }
    &text[arguments_start..byte_index]
}

fn count_source_reads(text: &str) -> usize {
    let bytes = text.as_bytes();
    let mut count = 0;
    let mut scan_offset = 0;
    while scan_offset < bytes.len() {
        for function_name in ["include_str!", "include_bytes!"] {
            if bytes[scan_offset..].starts_with(function_name.as_bytes())
                && (scan_offset == 0 || !is_ident_byte(bytes[scan_offset - 1]))
            {
                let mut call_open_offset = scan_offset + function_name.len();
                while call_open_offset < bytes.len()
                    && bytes[call_open_offset].is_ascii_whitespace()
                {
                    call_open_offset += 1;
                }
                if call_open_offset < bytes.len() && bytes[call_open_offset] == b'(' {
                    let argument_source = macro_arguments(text, call_open_offset + 1);
                    if has_source_string_literal(argument_source) {
                        count += 1;
                    }
                }
            }
        }
        for function_name in ["read_to_string", "fs::read"] {
            if bytes[scan_offset..].starts_with(function_name.as_bytes())
                && (scan_offset == 0 || !is_ident_byte(bytes[scan_offset - 1]))
                && !is_ident_byte(
                    *bytes
                        .get(scan_offset + function_name.len())
                        .unwrap_or(&b' '),
                )
            {
                let mut call_open_offset = scan_offset + function_name.len();
                while call_open_offset < bytes.len()
                    && bytes[call_open_offset].is_ascii_whitespace()
                {
                    call_open_offset += 1;
                }
                if call_open_offset < bytes.len() && bytes[call_open_offset] == b'(' {
                    let call_source = &text[call_open_offset + 1..];
                    // Match `[^;]{0,240}?"[^"]*\.(?:rs|toml)"`
                    let mut argument_offset = 0usize;
                    let mut matched_end = None;
                    for (chars_seen, character) in call_source.chars().enumerate() {
                        if character == ';' || chars_seen > 240 {
                            break;
                        }
                        let candidate = &call_source[argument_offset..];
                        if let Some(inner_rest) = candidate.strip_prefix('"')
                            && let Some(closing_quote_offset) = inner_rest.find('"')
                        {
                            let literal_path = &inner_rest[..closing_quote_offset];
                            if literal_path.ends_with(".rs") || literal_path.ends_with(".toml") {
                                matched_end = Some(
                                    call_open_offset
                                        + 1
                                        + argument_offset
                                        + 1
                                        + closing_quote_offset
                                        + 1,
                                );
                                break;
                            }
                        }
                        argument_offset += character.len_utf8();
                    }
                    if let Some(next_scan_offset) = matched_end {
                        count += 1;
                        scan_offset = next_scan_offset;
                        continue;
                    }
                }
            }
        }
        scan_offset += 1;
    }
    count
}

// --- 2. Status phrases in contracts ---

fn tokenize_words_with_positions(text: &str) -> Vec<(usize, usize, String)> {
    let bytes = text.as_bytes();
    let mut words = Vec::new();
    let mut byte_index = 0;
    while byte_index < bytes.len() {
        if is_ident_byte(bytes[byte_index]) {
            let word_start = byte_index;
            while byte_index < bytes.len() && is_ident_byte(bytes[byte_index]) {
                byte_index += 1;
            }
            words.push((
                word_start,
                byte_index,
                text[word_start..byte_index].to_ascii_lowercase(),
            ));
        } else {
            byte_index += 1;
        }
    }
    words
}

fn is_status_heading(line: &str) -> bool {
    let trimmed_end = line.trim_end_matches([' ', '\t']);
    let hashes = trimmed_end.bytes().take_while(|&b| b == b'#').count();
    if !(1..=6).contains(&hashes) {
        return false;
    }
    let rest = &trimmed_end[hashes..];
    if !rest.starts_with([' ', '\t']) {
        return false;
    }
    let rest = rest.trim_start_matches([' ', '\t']).to_ascii_lowercase();
    if rest == "status" {
        return true;
    }
    for prefix in ["implementation", "acceptance"] {
        if let Some(after) = rest.strip_prefix(prefix)
            && after.starts_with([' ', '\t'])
            && after.trim_start_matches([' ', '\t']) == "status"
        {
            return true;
        }
    }
    false
}

fn count_status_phrases(text: &str) -> usize {
    let mut count = text.lines().filter(|l| is_status_heading(l)).count();
    let words = tokenize_words_with_positions(text);
    let mut word_index = 0;
    while word_index < words.len() {
        let current_word = words[word_index].2.as_str();
        let next_word = words.get(word_index + 1).map(|(_, _, w)| w.as_str());
        let third_word = words.get(word_index + 2).map(|(_, _, w)| w.as_str());

        let between = |a: usize, b: usize| -> bool {
            text[words[a].1..words[b].0]
                .chars()
                .all(char::is_whitespace)
        };

        // Check `re-verified`: tokenized as `re` `-` `verified`
        if current_word == "re"
            && next_word == Some("verified")
            && text.get(words[word_index].1..words[word_index + 1].0) == Some("-")
        {
            count += 1;
            word_index += 2;
            continue;
        }

        let matched_word_count = if word_index + 1 < words.len()
            && between(word_index, word_index + 1)
        {
            match (current_word, next_word.unwrap_or(""), third_word) {
                ("not", "yet", _) | ("no", "longer", _) => 2,
                (
                    "now",
                    "passes" | "clears" | "lives" | "owns" | "has" | "retains" | "admits"
                    | "rejects" | "accepts" | "runs" | "takes" | "belongs" | "projects" | "joins"
                    | "closes" | "carries",
                    _,
                ) => 2,
                ("exits" | "exit" | "returns" | "return", num, Some("on" | "in"))
                    if num.chars().all(|c| c.is_ascii_digit())
                        && word_index + 2 < words.len()
                        && between(word_index + 1, word_index + 2) =>
                {
                    3
                }
                ("enforced" | "claimed", "today", _) => 2,
                ("is" | "are", "still", Some("open"))
                    if word_index + 2 < words.len() && between(word_index + 1, word_index + 2) =>
                {
                    3
                }
                ("remain" | "remains", "open" | "unfinished" | "unimplemented", _) => 2,
                ("remain", "migration", _) | ("migration", "work", _) => 2,
                ("not", "a", Some("claim"))
                    if word_index + 2 < words.len() && between(word_index + 1, word_index + 2) =>
                {
                    3
                }
                ("does", "not", Some("claim"))
                    if word_index + 2 < words.len() && between(word_index + 1, word_index + 2) =>
                {
                    3
                }
                ("is" | "are", "implemented", _) => 2,
                _ => 0,
            }
        } else {
            0
        };

        if matched_word_count > 0 {
            count += 1;
            word_index += matched_word_count;
        } else {
            word_index += 1;
        }
    }
    count
}

// --- 3. Product text stripping, Dense-ID maps, and 4. Cache state ---

fn product_text(text: &str) -> String {
    // Strip `//[^\n]*` first
    let mut stripped = String::with_capacity(text.len());
    for (idx, line) in text.split('\n').enumerate() {
        if idx > 0 {
            stripped.push('\n');
        }
        if let Some(comment_pos) = line.find("//") {
            stripped.push_str(&line[..comment_pos]);
        } else {
            stripped.push_str(line);
        }
    }
    // Strip `#[cfg((?:all\()?test\b[^\]]*\]\s*(?:#\[[^\]]*\]\s*)*(?:pub(?:\([^)]*\))?\s+)?mod\s+\w+\s*\{` balanced block
    while let Some((start, open_brace_after)) = find_test_module(&stripped) {
        let bytes = stripped.as_bytes();
        let mut depth = 1i32;
        let mut pos = open_brace_after;
        while depth > 0 && pos < bytes.len() {
            match bytes[pos] {
                b'{' => depth += 1,
                b'}' => depth -= 1,
                _ => {}
            }
            pos += 1;
        }
        stripped.replace_range(start..pos, "");
    }
    stripped
}

fn find_test_module(text: &str) -> Option<(usize, usize)> {
    let bytes = text.as_bytes();
    let mut attribute_search_offset = 0;
    while let Some(relative_offset) = text[attribute_search_offset..].find("#[cfg(") {
        let start = attribute_search_offset + relative_offset;
        let after_cfg = start + "#[cfg(".len();
        let rest = &text[after_cfg..];
        let after_prefix = rest.strip_prefix("all(").unwrap_or(rest);
        if after_prefix.starts_with("test")
            && !is_ident_byte(*after_prefix.as_bytes().get(4).unwrap_or(&b')'))
            && let Some(close_bracket) = text[after_cfg..].find(']')
        {
            let mut module_scan_offset = after_cfg + close_bracket + 1;
            // Skip whitespace and any following `#[...]` attributes
            loop {
                while module_scan_offset < bytes.len()
                    && bytes[module_scan_offset].is_ascii_whitespace()
                {
                    module_scan_offset += 1;
                }
                if text[module_scan_offset..].starts_with("#[")
                    && let Some(attribute_end_offset) = text[module_scan_offset + 2..].find(']')
                {
                    module_scan_offset += 2 + attribute_end_offset + 1;
                    continue;
                }
                break;
            }
            // Optional `pub` / `pub(...)`
            if text[module_scan_offset..].starts_with("pub") {
                let visibility_end = module_scan_offset + 3;
                if visibility_end < bytes.len() && bytes[visibility_end] == b'(' {
                    if let Some(closing_paren_offset) = text[visibility_end..].find(')') {
                        module_scan_offset = visibility_end + closing_paren_offset + 1;
                    }
                } else if visibility_end < bytes.len()
                    && bytes[visibility_end].is_ascii_whitespace()
                {
                    module_scan_offset = visibility_end;
                }
                while module_scan_offset < bytes.len()
                    && bytes[module_scan_offset].is_ascii_whitespace()
                {
                    module_scan_offset += 1;
                }
            }
            if text[module_scan_offset..].starts_with("mod")
                && bytes
                    .get(module_scan_offset + 3)
                    .is_some_and(|b| b.is_ascii_whitespace())
            {
                module_scan_offset += 3;
                while module_scan_offset < bytes.len()
                    && bytes[module_scan_offset].is_ascii_whitespace()
                {
                    module_scan_offset += 1;
                }
                let name_start = module_scan_offset;
                while module_scan_offset < bytes.len() && is_ident_byte(bytes[module_scan_offset]) {
                    module_scan_offset += 1;
                }
                if module_scan_offset > name_start {
                    while module_scan_offset < bytes.len()
                        && bytes[module_scan_offset].is_ascii_whitespace()
                    {
                        module_scan_offset += 1;
                    }
                    if module_scan_offset < bytes.len() && bytes[module_scan_offset] == b'{' {
                        return Some((start, module_scan_offset + 1));
                    }
                }
            }
        }
        attribute_search_offset = start + "#[cfg(".len();
    }
    None
}

pub(super) fn semantic_id_names(root: &Path) -> Result<BTreeSet<String>, String> {
    let mut ids = BTreeSet::new();
    for file in rust_files(root, &[SEMANTIC_RECORDS])? {
        let text =
            fs::read_to_string(&file).map_err(|error| format!("{}: {error}", file.display()))?;
        for declaration in text.split("semantic_id!(").skip(1) {
            let name: String = declaration
                .trim_start()
                .chars()
                .take_while(|c| c.is_ascii_alphanumeric() || *c == '_')
                .collect();
            if !name.is_empty() {
                ids.insert(name);
            }
        }
    }
    if ids.is_empty() {
        return Err(format!(
            "{SEMANTIC_RECORDS}: dense-ID catalog contains no semantic_id declarations"
        ));
    }
    Ok(ids)
}

pub(super) fn count_dense_id_maps(text: &str, semantic_ids: &BTreeSet<String>) -> usize {
    count_dense_id_maps_clean(&product_text(text), semantic_ids)
}

fn count_dense_id_maps_clean(clean: &str, semantic_ids: &BTreeSet<String>) -> usize {
    let bytes = clean.as_bytes();
    let mut count = 0;
    let mut map_search_offset = 0;
    const BACKEND_DENSE_IDS: &[&str] = &[
        "VirtualRegisterId",
        "SelectedBlockId",
        "SelectedInstructionId",
    ];
    const MAP_TYPES: &[&str] = &[
        "FxBTreeMap",
        "FxHashMap",
        "FxIndexMap",
        "FxBTreeSet",
        "FxHashSet",
        "FxIndexSet",
        "BTreeMap",
        "HashMap",
        "IndexMap",
        "BTreeSet",
        "HashSet",
        "IndexSet",
    ];
    while map_search_offset < bytes.len() {
        let mut matched_key_end = None;
        if map_search_offset == 0 || !is_ident_byte(bytes[map_search_offset - 1]) {
            for map_type in MAP_TYPES {
                if bytes[map_search_offset..].starts_with(map_type.as_bytes()) {
                    let mut key_scan_offset = map_search_offset + map_type.len();
                    while key_scan_offset < bytes.len()
                        && bytes[key_scan_offset].is_ascii_whitespace()
                    {
                        key_scan_offset += 1;
                    }
                    if key_scan_offset < bytes.len() && bytes[key_scan_offset] == b'<' {
                        key_scan_offset += 1;
                        while key_scan_offset < bytes.len()
                            && bytes[key_scan_offset].is_ascii_whitespace()
                        {
                            key_scan_offset += 1;
                        }
                        if key_scan_offset < bytes.len() && bytes[key_scan_offset] == b'&' {
                            key_scan_offset += 1;
                            while key_scan_offset < bytes.len()
                                && bytes[key_scan_offset].is_ascii_whitespace()
                            {
                                key_scan_offset += 1;
                            }
                        }
                        // Zero or more `\w+::`
                        loop {
                            let segment_start = key_scan_offset;
                            while key_scan_offset < bytes.len()
                                && is_ident_byte(bytes[key_scan_offset])
                            {
                                key_scan_offset += 1;
                            }
                            if key_scan_offset > segment_start
                                && bytes[key_scan_offset..].starts_with(b"::")
                            {
                                key_scan_offset += 2;
                                continue;
                            }
                            key_scan_offset = segment_start;
                            break;
                        }
                        let key_start = key_scan_offset;
                        while key_scan_offset < bytes.len() && is_ident_byte(bytes[key_scan_offset])
                        {
                            key_scan_offset += 1;
                        }
                        if key_scan_offset > key_start {
                            let key = &clean[key_start..key_scan_offset];
                            if key.ends_with("Handle")
                                || semantic_ids.contains(key)
                                || BACKEND_DENSE_IDS.contains(&key)
                            {
                                matched_key_end = Some(key_scan_offset);
                            }
                        }
                    }
                    break;
                }
            }
        }
        if let Some(end) = matched_key_end {
            count += 1;
            map_search_offset = end;
        } else {
            map_search_offset += 1;
        }
    }
    count
}

fn is_cache_name(ident: &str) -> bool {
    let bytes = ident.as_bytes();
    if bytes.len() < 2 || !(bytes[0].is_ascii_lowercase() || bytes[0] == b'_') {
        return false;
    }
    if !bytes
        .iter()
        .all(|&b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_')
    {
        return false;
    }
    let tail = &ident[1..];
    let tail_bytes = tail.as_bytes();
    if tail.contains("cache") {
        return true;
    }
    let mut pos = 0;
    while let Some(rel) = tail[pos..].find("memo") {
        let after = pos + rel + 4;
        // Exclude `memory` / `memories` while still catching `memo` / `memoize`.
        if tail_bytes.get(after) != Some(&b'r') {
            return true;
        }
        pos = after;
    }
    false
}

fn is_cache_type(ident: &str) -> bool {
    if ident.is_empty() || !ident.bytes().all(is_ident_byte) {
        return false;
    }
    if ident.contains("Cache") {
        return true;
    }
    let bytes = ident.as_bytes();
    let mut pos = 0;
    while let Some(rel) = ident[pos..].find("Memo") {
        let after = pos + rel + 4;
        // Exclude `Memory*` types while still catching `Memo*`.
        if bytes.get(after) != Some(&b'r') {
            return true;
        }
        pos = after;
    }
    false
}

/// The keyword and name of a `fn`, `struct` or `enum` declared on this line.
fn declared_item(line: &str) -> Option<(&'static str, &str)> {
    let mut rest = line.trim_start();
    if let Some(after) = rest.strip_prefix("pub") {
        rest = after.trim_start();
        if rest.starts_with('(') {
            rest = rest.split_once(')')?.1.trim_start();
        }
    }
    for modifier in ["const ", "unsafe ", "async "] {
        if let Some(after) = rest.strip_prefix(modifier) {
            rest = after.trim_start();
        }
    }
    ["fn", "struct", "enum"].into_iter().find_map(|keyword| {
        let after = rest.strip_prefix(keyword)?.strip_prefix(' ')?;
        let name = after
            .trim_start()
            .split(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .next()?;
        (!name.is_empty()).then_some((keyword, name))
    })
}

/// Copies of the machinery the fact-transport design replaces with one of
/// each: functions that compare or re-root places, and types that spell a
/// place a new way.
pub(super) fn count_place_transport(text: &str) -> usize {
    if !["overlap", "rebase", "Place", "Path", "Projection"]
        .iter()
        .any(|word| text.contains(word))
    {
        return 0;
    }
    count_place_transport_clean(&product_text(text))
}

fn count_place_transport_clean(clean: &str) -> usize {
    if !["overlap", "rebase", "Place", "Path", "Projection"]
        .iter()
        .any(|word| clean.contains(word))
    {
        return 0;
    }
    clean
        .lines()
        .filter_map(declared_item)
        .filter(|(keyword, name)| {
            if *keyword == "fn" {
                name.contains("overlap") || name.contains("rebase")
            } else {
                ["Place", "Path", "Projection"]
                    .iter()
                    .any(|word| name.contains(word))
            }
        })
        .count()
}

fn count_cache_state(text: &str) -> usize {
    if !["cache", "Cache", "memo", "Memo", "OwnedIndex", "KeyedRows"]
        .iter()
        .any(|w| text.contains(w))
    {
        return 0;
    }
    count_cache_state_clean(&product_text(text))
}

fn count_cache_state_clean(clean: &str) -> usize {
    if !["cache", "Cache", "memo", "Memo", "OwnedIndex", "KeyedRows"]
        .iter()
        .any(|w| clean.contains(w))
    {
        return 0;
    }
    let bytes = clean.as_bytes();
    let mut count = 0;
    let mut scan_byte_index = 0;
    while scan_byte_index < bytes.len() {
        // Branch 1: `\blet\s+(?:mut\s+)?{CACHE_NAME}\b`
        if (scan_byte_index == 0 || !is_ident_byte(bytes[scan_byte_index - 1]))
            && bytes[scan_byte_index..].starts_with(b"let")
            && bytes
                .get(scan_byte_index + 3)
                .is_some_and(|b| b.is_ascii_whitespace())
        {
            let mut lookahead_byte_index = scan_byte_index + 3;
            while lookahead_byte_index < bytes.len()
                && bytes[lookahead_byte_index].is_ascii_whitespace()
            {
                lookahead_byte_index += 1;
            }
            if bytes[lookahead_byte_index..].starts_with(b"mut")
                && bytes
                    .get(lookahead_byte_index + 3)
                    .is_some_and(|b| b.is_ascii_whitespace())
            {
                lookahead_byte_index += 3;
                while lookahead_byte_index < bytes.len()
                    && bytes[lookahead_byte_index].is_ascii_whitespace()
                {
                    lookahead_byte_index += 1;
                }
            }
            let identifier_start_index = lookahead_byte_index;
            while lookahead_byte_index < bytes.len() && is_ident_byte(bytes[lookahead_byte_index]) {
                lookahead_byte_index += 1;
            }
            if lookahead_byte_index > identifier_start_index
                && is_cache_name(&clean[identifier_start_index..lookahead_byte_index])
            {
                count += 1;
                scan_byte_index = lookahead_byte_index;
                continue;
            }
        }
        // Branch 2: `\b{CACHE_NAME}\s*:(?!:)`
        // Branch 4: `\b(?:OwnedIndex|KeyedRows)\b`
        if (scan_byte_index == 0 || !is_ident_byte(bytes[scan_byte_index - 1]))
            && is_ident_byte(bytes[scan_byte_index])
        {
            let mut lookahead_byte_index = scan_byte_index;
            while lookahead_byte_index < bytes.len() && is_ident_byte(bytes[lookahead_byte_index]) {
                lookahead_byte_index += 1;
            }
            let identifier = &clean[scan_byte_index..lookahead_byte_index];
            if is_cache_name(identifier) {
                let mut field_colon_index = lookahead_byte_index;
                while field_colon_index < bytes.len()
                    && bytes[field_colon_index].is_ascii_whitespace()
                {
                    field_colon_index += 1;
                }
                if field_colon_index < bytes.len()
                    && bytes[field_colon_index] == b':'
                    && bytes.get(field_colon_index + 1) != Some(&b':')
                {
                    count += 1;
                    scan_byte_index = field_colon_index + 1;
                    continue;
                }
            }
            if matches!(identifier, "OwnedIndex" | "KeyedRows") {
                count += 1;
                scan_byte_index = lookahead_byte_index;
                continue;
            }
        }
        // Branch 3: `(?<!:):(?!:)\s*&?\s*(?:mut\s+)?(?:\w+::)*\w*(?:Cache|Memo(?!r))\w*\b`
        if bytes[scan_byte_index] == b':'
            && (scan_byte_index == 0 || bytes[scan_byte_index - 1] != b':')
            && bytes.get(scan_byte_index + 1) != Some(&b':')
        {
            let mut lookahead_byte_index = scan_byte_index + 1;
            while lookahead_byte_index < bytes.len()
                && bytes[lookahead_byte_index].is_ascii_whitespace()
            {
                lookahead_byte_index += 1;
            }
            if lookahead_byte_index < bytes.len() && bytes[lookahead_byte_index] == b'&' {
                lookahead_byte_index += 1;
                while lookahead_byte_index < bytes.len()
                    && bytes[lookahead_byte_index].is_ascii_whitespace()
                {
                    lookahead_byte_index += 1;
                }
            }
            if bytes[lookahead_byte_index..].starts_with(b"mut")
                && bytes
                    .get(lookahead_byte_index + 3)
                    .is_some_and(|b| b.is_ascii_whitespace())
            {
                lookahead_byte_index += 3;
                while lookahead_byte_index < bytes.len()
                    && bytes[lookahead_byte_index].is_ascii_whitespace()
                {
                    lookahead_byte_index += 1;
                }
            }
            // Match `(?:\w+::)*\w*(?:Cache|Memo(?!r))\w*\b`
            let mut type_segment_end = lookahead_byte_index;
            let mut matched_type_end = None;
            loop {
                let type_segment_start = type_segment_end;
                while type_segment_end < bytes.len() && is_ident_byte(bytes[type_segment_end]) {
                    type_segment_end += 1;
                }
                if type_segment_end > type_segment_start
                    && is_cache_type(&clean[type_segment_start..type_segment_end])
                {
                    matched_type_end = Some(type_segment_end);
                }
                if type_segment_end > type_segment_start
                    && bytes[type_segment_end..].starts_with(b"::")
                {
                    type_segment_end += 2;
                    continue;
                }
                break;
            }
            if let Some(end) = matched_type_end {
                count += 1;
                scan_byte_index = end;
            } else {
                scan_byte_index += 1;
            }
            continue;
        }
        scan_byte_index += 1;
    }
    count
}

// --- Ratchet runner ---

const CLAUSE_READER_ROOT: &str = "source-rust/subsystems/compiler/source-to-psi/pipeline/02_lower/05_prepared-typed-trees-to-lowered-program/src/read";

/// Count term-producing functions by their return type so a new reader also
/// counts when it lives in a new file or has a different name.
pub(super) fn count_clause_term_readers(text: &str) -> usize {
    count_clause_term_readers_clean(&product_text(text))
}

fn count_clause_term_readers_clean(clean: &str) -> usize {
    let mut lines = clean.lines();
    let mut count = 0;
    while let Some(line) = lines.next() {
        if !matches!(declared_item(line), Some(("fn", _))) {
            continue;
        }
        let mut signature = line.trim().to_owned();
        while !signature.contains('{') && !signature.ends_with(';') {
            let Some(next) = lines.next() else { break };
            signature.push(' ');
            signature.push_str(next.trim());
        }
        let signature = signature.split('{').next().unwrap_or_default();
        if let Some((_, result)) = signature.rsplit_once("->")
            && result
                .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
                .any(|word| {
                    matches!(
                        word,
                        "ScalarTerm" | "IntegerMathTerm" | "ProofTerm" | "ClauseTerm"
                    )
                })
        {
            count += 1;
        }
    }
    count
}

fn is_ident_char(ch: char) -> bool {
    ch.is_ascii_alphanumeric() || ch == '_'
}

fn starts_with_keyword(text: &str, keyword: &str) -> bool {
    let Some(rest) = text.strip_prefix(keyword) else {
        return false;
    };
    !rest.chars().next().is_some_and(is_ident_char)
}

fn rhs_is_fail_open_rust(after_arrow: &str) -> bool {
    let trimmed = after_arrow.trim_start();
    let trimmed = if starts_with_keyword(trimmed, "return") {
        trimmed["return".len()..].trim_start()
    } else {
        trimmed
    };
    starts_with_keyword(trimmed, "true") || trimmed.starts_with("Ok(")
}

fn prev_token_is_fail_open_arm(before_arrow: &str) -> bool {
    let trimmed = before_arrow.trim_end();
    if let Some(prefix) = trimmed.strip_suffix("None") {
        return !prefix.chars().next_back().is_some_and(is_ident_char);
    }
    if let Some(prefix) = trimmed.strip_suffix('_') {
        return !prefix.chars().next_back().is_some_and(is_ident_char);
    }
    false
}

pub(super) fn count_fail_open_patterns_rust(text: &str) -> usize {
    count_fail_open_patterns_rust_clean(&product_text(text))
}

fn count_fail_open_patterns_rust_clean(clean: &str) -> usize {
    let masked = super::diff_hygiene::mask_rust_comments_and_literals(clean);
    let clean = masked.as_str();
    let mut count = 0;
    let bytes = clean.as_bytes();
    let mut offset = 0;
    while let Some(rel_pos) = clean[offset..].find("=>") {
        let arrow_pos = offset + rel_pos;
        if prev_token_is_fail_open_arm(&clean[..arrow_pos])
            && rhs_is_fail_open_rust(&clean[arrow_pos + 2..])
        {
            count += 1;
        }
        offset = arrow_pos + 2;
    }

    offset = 0;
    while let Some(rel_pos) = clean[offset..].find("unwrap_or") {
        let pos = offset + rel_pos;
        let preceded_by_dot = clean[..pos].trim_end().ends_with('.');
        let after_name = pos + "unwrap_or".len();
        if preceded_by_dot && !bytes.get(after_name).copied().is_some_and(is_ident_byte) {
            let rest = clean[after_name..].trim_start();
            if let Some(inside) = rest.strip_prefix('(') {
                let inside = inside.trim_start();
                if starts_with_keyword(inside, "true")
                    && inside["true".len()..].trim_start().starts_with(')')
                {
                    count += 1;
                }
            }
        }
        offset = after_name;
    }
    count
}

fn strip_omega_comments_and_strings(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for line in text.lines() {
        let bytes = line.as_bytes();
        let mut index = 0;
        let mut in_string = false;
        while index < bytes.len() {
            if in_string {
                if bytes[index] == b'\\' && index + 1 < bytes.len() {
                    out.push_str("  ");
                    index += 2;
                    continue;
                }
                if bytes[index] == b'"' {
                    in_string = false;
                }
                out.push(' ');
                index += 1;
            } else if bytes[index] == b'/' && bytes.get(index + 1) == Some(&b'/') {
                break;
            } else if bytes[index] == b'"' {
                in_string = true;
                out.push(' ');
                index += 1;
            } else {
                out.push(bytes[index] as char);
                index += 1;
            }
        }
        out.push('\n');
    }
    out
}

pub(super) fn count_fail_open_patterns_omega(text: &str) -> usize {
    count_wildcard_result(text, "true")
}

pub(super) fn count_zero_defaults(text: &str) -> usize {
    count_wildcard_result(text, "0u8")
}

fn count_wildcard_result(text: &str, keyword: &str) -> usize {
    let clean = strip_omega_comments_and_strings(text);
    let mut count = 0;
    let mut offset = 0;
    while let Some(rel_pos) = clean[offset..].find("->") {
        let arrow_pos = offset + rel_pos;
        let before = clean[..arrow_pos].trim_end();
        let is_wildcard = before
            .strip_suffix('_')
            .is_some_and(|prefix| !prefix.chars().next_back().is_some_and(is_ident_char));
        if is_wildcard && starts_with_keyword(clean[arrow_pos + 2..].trim_start(), keyword) {
            count += 1;
        }
        offset = arrow_pos + 2;
    }
    count
}

fn extended_wildcard_counts(root: &Path) -> Result<BTreeMap<String, usize>, String> {
    let mut counts = BTreeMap::new();
    let mut files = product_omega_files(root, "source/subsystems/interpreter")?;
    collect_files_with_ext(
        &root.join("bootstrap/omega/compiler"),
        root,
        "epsilon",
        &mut files,
    )?;
    for path in files.into_iter().filter(|path| is_product_path(root, path)) {
        let text =
            fs::read_to_string(&path).map_err(|error| format!("{}: {error}", path.display()))?;
        let count = count_fail_open_patterns_omega(&text)
            + count_fail_open_silent_drops_omega(&text)
            + count_zero_defaults(&text);
        if count > 0
            && let Ok(relative) = path.strip_prefix(root)
        {
            counts.insert(relative.to_string_lossy().replace('\\', "/"), count);
        }
    }
    Ok(counts)
}

pub(super) fn count_fail_open_is_none_or_rust(text: &str) -> usize {
    count_fail_open_is_none_or_rust_clean(&product_text(text))
}

fn count_fail_open_is_none_or_rust_clean(clean: &str) -> usize {
    let masked = super::diff_hygiene::mask_rust_comments_and_literals(clean);
    let clean = masked.as_str();
    let bytes = clean.as_bytes();
    let mut count = 0;
    let mut offset = 0;
    while let Some(rel_pos) = clean[offset..].find("is_none_or") {
        let pos = offset + rel_pos;
        let preceded_by_dot = clean[..pos].trim_end().ends_with('.');
        let after_name = pos + "is_none_or".len();
        if preceded_by_dot
            && !bytes.get(after_name).copied().is_some_and(is_ident_byte)
            && clean[after_name..].trim_start().starts_with('(')
        {
            count += 1;
        }
        offset = after_name;
    }
    count
}

fn rhs_is_omega_silent_drop_or_ok(after_arrow: &str) -> bool {
    let trimmed = after_arrow.trim_start();
    if let Some(rest) = trimmed.strip_prefix('{')
        && rest.trim_start().starts_with('}')
    {
        return true;
    }
    let token_end = trimmed
        .find(|ch: char| !is_ident_char(ch) && ch != ':' && ch != '|')
        .unwrap_or(trimmed.len());
    let token = &trimmed[..token_end];
    let leaf = token.rsplit("::").next().unwrap_or(token);
    matches!(leaf, "OK" | "PROVED" | "PROVEN" | "proven" | "Admitted") || leaf.ends_with("_OK")
}

pub(super) fn count_fail_open_silent_drops_omega(text: &str) -> usize {
    let clean = strip_omega_comments_and_strings(text);
    let mut count = 0;
    let mut offset = 0;
    while let Some(rel_pos) = clean[offset..].find("->") {
        let arrow_pos = offset + rel_pos;
        let before = clean[..arrow_pos].trim_end();
        let is_wildcard = before
            .strip_suffix('_')
            .is_some_and(|prefix| !prefix.chars().next_back().is_some_and(is_ident_char));
        if is_wildcard && rhs_is_omega_silent_drop_or_ok(&clean[arrow_pos + 2..]) {
            count += 1;
        }
        offset = arrow_pos + 2;
    }
    count
}

fn product_omega_files(root: &Path, directory: &str) -> Result<Vec<PathBuf>, String> {
    let mut files = Vec::new();
    collect_files_with_ext(&root.join(directory), root, "omg", &mut files)?;
    Ok(files
        .into_iter()
        .filter(|path| is_product_path(root, path))
        .collect())
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum RatchetMode {
    Exact, // Fails on both growth and un-lowered shrinkage so baselines stay tight.
    Ceiling { default_limit: usize }, // Descending cap: passes when equal or smaller.
}

pub(super) struct RatchetSpec {
    pub(super) baseline: &'static str, // Repo-relative baseline file under `tools/ratchets/`.
    pub(super) flag: &'static str,     // CLI `--<flag>` that rewrites this baseline.
    pub(super) noun: &'static str,
    pub(super) header: &'static [&'static str],
    pub(super) advice: &'static str,
    pub(super) mode: RatchetMode,
}

pub(super) const RATCHET_SPECS: &[RatchetSpec] = &[
    RatchetSpec {
        baseline: READS_BASELINE,
        flag: "update-source-reads",
        noun: "source-text reads",
        header: &[
            "Source-text reads (include_str!/read_to_string of .rs or .toml) per file.",
            "Counts may only fall: express the rule as a dependency in",
            "`cargo xtask check-boundary`, a type or visibility, or a test that runs code.",
        ],
        advice: "Tests check behavior or structure, never source text (AGENTS.md): state the rule as a dependency, a type, or a test that runs the code.",
        mode: RatchetMode::Exact,
    },
    RatchetSpec {
        baseline: STATUS_BASELINE,
        flag: "update-status-phrases",
        noun: "status phrases",
        header: &[
            "Status phrasing (\"not yet\", \"now passes\", \"exits N on <host>\", an",
            "\"Implementation status\" heading, ...) per contract file.",
            "Counts may only fall: put open work on its TASKS.md item, not in the contract.",
        ],
        advice: "Contracts state rules; record where the implementation stands as a remaining bullet on the owning TASKS.md item, and phrase the rule without it.",
        mode: RatchetMode::Exact,
    },
    RatchetSpec {
        baseline: DENSE_MAP_BASELINE,
        flag: "update-dense-id-maps",
        noun: "maps keyed by dense IDs",
        header: &[
            "BTreeMap/HashMap/BTreeSet/HashSet (Fx, Index) keyed by a semantic_id! type or",
            "an arena Handle, per non-test file. Counts may only fall: dense IDs index",
            "flat tables (AGENTS.md conventions).",
        ],
        advice: "Dense IDs index flat tables, not maps (AGENTS.md): store the rows in an IdTable/IdSet, or a Vec indexed by the ID.",
        mode: RatchetMode::Exact,
    },
    RatchetSpec {
        baseline: CACHE_STATE_BASELINE,
        flag: "update-cache-state",
        noun: "cache-shaped names",
        header: &[
            "Fields, parameters and locals named *cache*/*memo* (not memory) or typed",
            "*Cache*/*Memo*, plus OwnedIndex/KeyedRows uses, per non-test file. Counts",
            "may only fall: derived data is computed once by its owner, not cached",
            "(AGENTS.md conventions).",
        ],
        advice: "Derived data is computed once by its owner, not cached (AGENTS.md): have the producing stage publish it as a table its consumers index.",
        mode: RatchetMode::Exact,
    },
    RatchetSpec {
        baseline: PLACE_TRANSPORT_BASELINE,
        flag: "update-place-transport",
        noun: "place-transport copies",
        header: &[
            "Functions named *overlap* or *rebase*, and struct or enum types named",
            "*Place*, *Path* or *Projection*, per non-test file under",
            "the source compiler and its shared Psi representations. Counts may only fall:",
            "facts travel on one place key, one overlap relation and one formal-to-actual map",
            "(https://github.com/CathedralOS/Omega/blob/3b24dc9383e37416021ff19b350869a147c57432/wiki/drafts/designs/fact_transport.md).",
        ],
        advice: "Do not add another place comparison, rebaser or path type. The checker on the lowered form names places by terminal_check_tables::ExactPlaceId (wiki/drafts/designs/check_on_lowered_form.md).",
        mode: RatchetMode::Exact,
    },
    RatchetSpec {
        baseline: "tools/ratchets/clause_term_readers.txt",
        flag: "update-clause-term-readers",
        noun: "clause term readers",
        header: &[
            "Stage 05 reader functions returning a scalar, mathematical integer, erased or clause term.",
            "Count the whole reader directory so moving a form between files does not change the limit.",
        ],
        advice: "Read each clause term form once and supply its bindings through the clause scope.",
        mode: RatchetMode::Exact,
    },
    RatchetSpec {
        baseline: WORKSPACE_CRATE_COUNT_BASELINE,
        flag: "update-workspace-crate-count",
        noun: "workspace crates",
        header: &[
            "Workspace crates (Cargo.toml manifests) under source-rust/.",
            "Descending ceiling: fails if crate count grows, passes if equal or smaller.",
        ],
        advice: "Do not add new Cargo crates under source-rust/; place new modules inside an existing crate or consolidate existing crates.",
        mode: RatchetMode::Ceiling { default_limit: 0 },
    },
    RatchetSpec {
        baseline: FAIL_OPEN_BASELINE,
        flag: "update-fail-open-patterns",
        noun: "fail-open wildcard/default patterns",
        header: &[
            "Potential fail-open patterns (`None => true`/`Ok(`, `.unwrap_or(true)`,",
            "`_ => true`/`Ok(` in Rust compiler/interpreter; `_ -> true` in Omega compiler)",
            "per non-test file. Counts may only fall: match every valid variant exhaustively",
            "and fail closed when unsure (AGENTS.md Law of completion).",
        ],
        advice: "Fail closed when unsure (AGENTS.md): replace `None => true`, `.unwrap_or(true)`, `_ => true`/`Ok(`, or `_ -> true` with exhaustive matching or explicit refusal.",
        mode: RatchetMode::Exact,
    },
    RatchetSpec {
        baseline: FAIL_OPEN_SILENT_DROPS_BASELINE,
        flag: "update-fail-open-silent-drops",
        noun: "fail-open silent-drop/is_none_or patterns",
        header: &[
            "Potential fail-open silent drops (`.is_none_or(` in Rust checker/semantics/artifact/interpreter;",
            "`_ -> {}` and `_ -> *OK`/`PROVED`/`Admitted` in Omega compiler) per non-test file.",
            "Counts may only fall: match every valid variant exhaustively and fail closed (AGENTS.md).",
        ],
        advice: "Fail closed when unsure (AGENTS.md): replace `.is_none_or(`, `_ -> {}`, or `_ -> *OK`/`PROVED`/`Admitted` with exhaustive matching or explicit refusal.",
        mode: RatchetMode::Exact,
    },
    RatchetSpec {
        baseline: "tools/ratchets/wildcard_defaults.txt",
        flag: "update-wildcard-defaults",
        noun: "wildcard defaults",
        header: &[
            "Wildcard 0u8 in the Omega compiler, plus 0u8, true, success and empty defaults",
            "in the Omega interpreter and Epsilon-written Omega compiler. Counts may only fall.",
        ],
        advice: "Match valid variants explicitly and refuse unsupported input.",
        mode: RatchetMode::Exact,
    },
];

fn collect_rust_and_manifests(
    dir: &Path,
    root: &Path,
    rs_out: &mut Vec<PathBuf>,
    manifest_count: &mut usize,
) -> Result<(), String> {
    let read_error = |error| {
        format!(
            "{}: cannot read directory: {error}",
            dir.strip_prefix(root).unwrap_or(dir).display()
        )
    };
    let mut entries = Vec::new();
    for entry in fs::read_dir(dir).map_err(read_error)? {
        let entry = entry.map_err(read_error)?;
        let path = entry.path();
        let is_dir = match entry.file_type().map_err(read_error)? {
            ft if ft.is_symlink() => path.is_dir(),
            ft => ft.is_dir(),
        };
        entries.push((path, is_dir));
    }
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    for (path, is_dir) in entries {
        if path.file_name().is_some_and(|name| name == "target") {
            continue;
        }
        if is_dir {
            collect_rust_and_manifests(&path, root, rs_out, manifest_count)?;
        } else if path.extension().and_then(|e| e.to_str()) == Some("rs") {
            rs_out.push(path);
        } else if path.file_name().is_some_and(|name| name == "Cargo.toml") {
            *manifest_count += 1;
        }
    }
    Ok(())
}

fn path_under_dir(rel: &str, dir: &str) -> bool {
    rel == dir || (rel.starts_with(dir) && rel.as_bytes().get(dir.len()) == Some(&b'/'))
}

/// Compute all ratchets and `checking_interior_state_violations` in a single
/// parallel pass, reading each `.rs`, `.omg`, and contract `.md` file once.
pub(super) fn compute_all_ratchet_counts(
    root: &Path,
    semantic_ids: &BTreeSet<String>,
) -> Result<([BTreeMap<String, usize>; RATCHET_SPECS.len()], Vec<String>), String> {
    let mut all_rs = Vec::new();
    let mut crate_count = 0usize;
    collect_rust_and_manifests(&root.join(RUST_ROOT), root, &mut all_rs, &mut crate_count)?;

    let mut interior_violations = Vec::new();
    for dir in CHECKING_STATE_ROOTS {
        let configured = root.join(dir);
        if let Err(error) = fs::read_dir(&configured) {
            interior_violations.push(format!("{dir}: cannot read directory: {error}"));
        }
    }
    for dir in PLACE_TRANSPORT_ROOTS {
        let configured = root.join(dir);
        if let Err(error) = fs::read_dir(&configured) {
            return Err(format!("{dir}: cannot read directory: {error}"));
        }
    }
    if let Err(error) = fs::read_dir(root.join(CLAUSE_READER_ROOT)) {
        return Err(format!(
            "{CLAUSE_READER_ROOT}: cannot read directory: {error}"
        ));
    }

    let contracts = contract_files(root)?;
    let omega_compiler_files = product_omega_files(root, FAIL_OPEN_OMEGA_ROOT)?;

    let workers = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
        .clamp(1, 8);
    let chunk_size = all_rs.len().div_ceil(workers).max(1);

    let (rust_scan_results, contract_counts_result, omega_fail_open_result) = std::thread::scope(
        |s| {
            let contract_handle = s.spawn(|| -> Result<BTreeMap<String, usize>, String> {
                let mut status_counts = BTreeMap::new();
                for path in &contracts {
                    let text = fs::read_to_string(path)
                        .map_err(|error| format!("{}: {error}", path.display()))?;
                    let status_phrase_count = count_status_phrases(&text);
                    if status_phrase_count > 0
                        && let Ok(rel) = path.strip_prefix(root)
                    {
                        status_counts.insert(
                            rel.to_string_lossy().replace('\\', "/"),
                            status_phrase_count,
                        );
                    }
                }
                Ok(status_counts)
            });

            let omega_handle = s.spawn(|| -> Result<_, String> {
                let mut defaults = extended_wildcard_counts(root)?;
                let mut omega_counts = BTreeMap::new();
                let mut omega_silent_drops = BTreeMap::new();
                for path in &omega_compiler_files {
                    let text = fs::read_to_string(path)
                        .map_err(|error| format!("{}: {error}", path.display()))?;
                    let fail_open_count = count_fail_open_patterns_omega(&text);
                    let silent_drop_count = count_fail_open_silent_drops_omega(&text);
                    let zero_count = count_zero_defaults(&text);
                    if (zero_count > 0 || fail_open_count > 0 || silent_drop_count > 0)
                        && let Ok(rel) = path.strip_prefix(root)
                    {
                        let rel_str = rel.to_string_lossy().replace('\\', "/");
                        if zero_count > 0 {
                            defaults.insert(rel_str.clone(), zero_count);
                        }
                        if fail_open_count > 0 {
                            omega_counts.insert(rel_str.clone(), fail_open_count);
                        }
                        if silent_drop_count > 0 {
                            omega_silent_drops.insert(rel_str, silent_drop_count);
                        }
                    }
                }
                Ok((omega_counts, omega_silent_drops, defaults))
            });

            let mut rust_scan_handles = Vec::new();
            for chunk in all_rs.chunks(chunk_size) {
                rust_scan_handles.push(s.spawn(move || {
                    let mut worker_counts: [BTreeMap<String, usize>; RATCHET_SPECS.len()] = Default::default();
                    let mut worker_interior_violations = Vec::new();
                    for path in chunk {
                        let text = fs::read_to_string(path)
                            .map_err(|error| format!("{}: {error}", path.display()))?;
                        let rel = path
                            .strip_prefix(root)
                            .unwrap_or(path)
                            .to_string_lossy()
                            .replace('\\', "/");

                        let reads = count_source_reads(&text);
                        if reads > 0 {
                            worker_counts[0].insert(rel.clone(), reads);
                        }

                        if CHECKING_STATE_ROOTS.iter().any(|d| path_under_dir(&rel, d))
                            && path
                                .file_name()
                                .is_none_or(|n| n != "immutable_checking_input.rs")
                        {
                            for token in CHECKING_STATE_FORBIDDEN {
                                if text.contains(token) {
                                    worker_interior_violations.push(format!(
                                        "{rel}: contains `{token}`. Checking holds no hidden mutable state (immutable_checking_input.rs): pass the state explicitly"
                                    ));
                                }
                            }
                        }

                        if is_product_rel_path(&rel) {
                            let clean = product_text(&text);
                            let dense = count_dense_id_maps_clean(&clean, semantic_ids);
                            if dense > 0 {
                                worker_counts[2].insert(rel.clone(), dense);
                            }
                            let cache = count_cache_state_clean(&clean);
                            if cache > 0 {
                                worker_counts[3].insert(rel.clone(), cache);
                            }
                            if PLACE_TRANSPORT_ROOTS.iter().any(|d| path_under_dir(&rel, d)) {
                                let pt = count_place_transport_clean(&clean);
                                if pt > 0 {
                                    worker_counts[4].insert(rel.clone(), pt);
                                }
                            }
                            if path_under_dir(&rel, CLAUSE_READER_ROOT) {
                                let clause_reader_count = count_clause_term_readers_clean(&clean);
                                *worker_counts[5]
                                    .entry(CLAUSE_READER_ROOT.to_owned())
                                    .or_default() += clause_reader_count;
                            }
                            if FAIL_OPEN_RUST_ROOTS.iter().any(|d| path_under_dir(&rel, d)) {
                                let fail_open = count_fail_open_patterns_rust_clean(&clean);
                                if fail_open > 0 {
                                    worker_counts[7].insert(rel.clone(), fail_open);
                                }
                            }
                            if FAIL_OPEN_IS_NONE_OR_ROOTS
                                .iter()
                                .any(|d| path_under_dir(&rel, d))
                            {
                                let is_none_or = count_fail_open_is_none_or_rust_clean(&clean);
                                if is_none_or > 0 {
                                    worker_counts[8].insert(rel.clone(), is_none_or);
                                }
                            }
                        }
                    }
                    Ok::<_, String>((worker_counts, worker_interior_violations))
                }));
            }

            let mut rust_scan_results = Vec::with_capacity(rust_scan_handles.len());
            for scan_handle in rust_scan_handles {
                rust_scan_results.push(scan_handle.join().expect("ratchet worker thread panicked"));
            }
            let contract_counts_result = contract_handle
                .join()
                .expect("contract ratchet thread panicked");
            let omega_fail_open_result = omega_handle
                .join()
                .expect("omega fail-open ratchet thread panicked");
            (
                rust_scan_results,
                contract_counts_result,
                omega_fail_open_result,
            )
        },
    );

    let mut all_counts: [BTreeMap<String, usize>; RATCHET_SPECS.len()] = Default::default();
    all_counts[1] = contract_counts_result?;
    all_counts[6].insert(RUST_ROOT.to_owned(), crate_count);
    let (omega_fail_open, omega_silent_drops, defaults) = omega_fail_open_result?;
    all_counts[7] = omega_fail_open;
    all_counts[8] = omega_silent_drops;
    all_counts[9] = defaults;

    for scan_result in rust_scan_results {
        let (worker_counts, worker_interior_violations) = scan_result?;
        for ratchet_index in [0, 2, 3, 4, 7, 8] {
            all_counts[ratchet_index].extend(worker_counts[ratchet_index].clone());
        }
        if let Some(&clause_reader_count) = worker_counts[5].get(CLAUSE_READER_ROOT) {
            *all_counts[5]
                .entry(CLAUSE_READER_ROOT.to_owned())
                .or_default() += clause_reader_count;
        }
        interior_violations.extend(worker_interior_violations);
    }
    interior_violations.sort();

    Ok((all_counts, interior_violations))
}

/// Single-ratchet scan used by `--update-*` rewrites and verified against
/// `compute_all_ratchet_counts` in `rules/tests.rs`.
pub(super) fn compute_ratchet_counts(
    root: &Path,
    index: usize,
    semantic_ids: &BTreeSet<String>,
) -> Result<BTreeMap<String, usize>, String> {
    if index == 9 {
        let mut counts = extended_wildcard_counts(root)?;
        for path in product_omega_files(root, FAIL_OPEN_OMEGA_ROOT)? {
            let text = fs::read_to_string(&path)
                .map_err(|error| format!("{}: {error}", path.display()))?;
            let count = count_zero_defaults(&text);
            if count > 0
                && let Ok(relative) = path.strip_prefix(root)
            {
                counts.insert(relative.to_string_lossy().replace('\\', "/"), count);
            }
        }
        return Ok(counts);
    }
    if index == 6 {
        let mut counts = BTreeMap::new();
        counts.insert(RUST_ROOT.to_owned(), count_workspace_crates(root)?);
        return Ok(counts);
    }
    if index == 7 {
        let mut counts = BTreeMap::new();
        for path in product_rust_files(root, FAIL_OPEN_RUST_ROOTS)? {
            let text = fs::read_to_string(&path)
                .map_err(|error| format!("{}: {error}", path.display()))?;
            let match_count = count_fail_open_patterns_rust(&text);
            if match_count > 0
                && let Ok(rel) = path.strip_prefix(root)
            {
                counts.insert(rel.to_string_lossy().replace('\\', "/"), match_count);
            }
        }
        for path in product_omega_files(root, FAIL_OPEN_OMEGA_ROOT)? {
            let text = fs::read_to_string(&path)
                .map_err(|error| format!("{}: {error}", path.display()))?;
            let match_count = count_fail_open_patterns_omega(&text);
            if match_count > 0
                && let Ok(rel) = path.strip_prefix(root)
            {
                counts.insert(rel.to_string_lossy().replace('\\', "/"), match_count);
            }
        }
        return Ok(counts);
    }
    if index == 8 {
        let mut counts = BTreeMap::new();
        for path in product_rust_files(root, FAIL_OPEN_IS_NONE_OR_ROOTS)? {
            let text = fs::read_to_string(&path)
                .map_err(|error| format!("{}: {error}", path.display()))?;
            let match_count = count_fail_open_is_none_or_rust(&text);
            if match_count > 0
                && let Ok(rel) = path.strip_prefix(root)
            {
                counts.insert(rel.to_string_lossy().replace('\\', "/"), match_count);
            }
        }
        for path in product_omega_files(root, FAIL_OPEN_OMEGA_ROOT)? {
            let text = fs::read_to_string(&path)
                .map_err(|error| format!("{}: {error}", path.display()))?;
            let match_count = count_fail_open_silent_drops_omega(&text);
            if match_count > 0
                && let Ok(rel) = path.strip_prefix(root)
            {
                counts.insert(rel.to_string_lossy().replace('\\', "/"), match_count);
            }
        }
        return Ok(counts);
    }
    let files = match index {
        0 => rust_files(root, &[RUST_ROOT])?,
        1 => contract_files(root)?,
        2 | 3 => product_rust_files(root, &[RUST_ROOT])?,
        4 => product_rust_files(root, PLACE_TRANSPORT_ROOTS)?,
        5 => product_rust_files(root, &[CLAUSE_READER_ROOT])?,
        _ => return Err(format!("unknown count rule {index}")),
    };
    let mut counts = BTreeMap::new();
    for path in files {
        let text =
            fs::read_to_string(&path).map_err(|error| format!("{}: {error}", path.display()))?;
        let match_count = match index {
            0 => count_source_reads(&text),
            1 => count_status_phrases(&text),
            2 => count_dense_id_maps(&text, semantic_ids),
            3 => count_cache_state(&text),
            4 => count_place_transport(&text),
            5 => count_clause_term_readers(&text),
            _ => 0,
        };
        if index == 5 {
            *counts.entry(CLAUSE_READER_ROOT.to_owned()).or_default() += match_count;
        } else if match_count > 0
            && let Ok(rel) = path.strip_prefix(root)
        {
            counts.insert(rel.to_string_lossy().replace('\\', "/"), match_count);
        }
    }
    Ok(counts)
}

pub(super) fn format_ratchet_file(spec: &RatchetSpec, counts: &BTreeMap<String, usize>) -> String {
    let mut lines: Vec<String> = spec.header.iter().map(|h| format!("# {h}")).collect();
    lines.push(format!(
        "# Written by `cargo xtask check-rules --{}`.",
        spec.flag
    ));
    for (path, count) in counts {
        lines.push(format!("{count} {path}"));
    }
    lines.join("\n") + "\n"
}

/// Reject PRs that raise a ratchet baseline ceiling relative to `base`.
/// Rename-safe: moving a file under `git diff -M` preserves its prior ceiling.
pub(super) fn ratchet_baseline_increase_violations(
    spec: &RatchetSpec,
    base: &BTreeMap<String, usize>,
    head: &BTreeMap<String, usize>,
    renames: &BTreeMap<String, String>,
) -> Vec<String> {
    let mut violations = Vec::new();
    let default_base = match spec.mode {
        RatchetMode::Exact => 0,
        RatchetMode::Ceiling { default_limit } => default_limit,
    };
    for (path, &head_allowed) in head {
        let base_allowed = base
            .get(path)
            .copied()
            .or_else(|| renames.get(path).and_then(|old| base.get(old).copied()))
            .unwrap_or(default_base);
        if head_allowed > base_allowed {
            violations.push(format!(
                "{}: ceiling increased for `{path}` from {base_allowed} to {head_allowed} relative to base; ratchet baselines may only stay flat or move down",
                spec.baseline
            ));
        }
    }
    if matches!(spec.mode, RatchetMode::Exact) {
        let base_total: usize = base.values().sum();
        let head_total: usize = head.values().sum();
        if head_total > base_total && violations.is_empty() {
            violations.push(format!(
                "{}: total ratchet ceiling increased from {base_total} to {head_total} relative to base; ratchet baselines may only stay flat or move down",
                spec.baseline
            ));
        }
    }
    violations
}

pub(super) fn ratchet_violations(
    spec: &RatchetSpec,
    counts: &BTreeMap<String, usize>,
    baseline: &BTreeMap<String, usize>,
) -> Vec<String> {
    let mut violations = Vec::new();
    match spec.mode {
        RatchetMode::Exact => {
            let all_paths: BTreeSet<&String> = counts.keys().chain(baseline.keys()).collect();
            for path in all_paths {
                let now = counts.get(path).copied().unwrap_or(0);
                let allowed = baseline.get(path).copied().unwrap_or(0);
                if now > allowed {
                    violations.push(format!(
                        "{path}: {now} {}, baseline {allowed}. {}",
                        spec.noun, spec.advice
                    ));
                } else if now < allowed {
                    violations.push(format!(
                        "{path}: {now} {}, baseline {allowed}. Lower the baseline: cargo xtask check-rules --{}",
                        spec.noun, spec.flag
                    ));
                }
            }
        }
        RatchetMode::Ceiling { default_limit } => {
            for (path, &now) in counts {
                let allowed = baseline.get(path).copied().unwrap_or(default_limit);
                if now > allowed {
                    violations.push(format!(
                        "{path}: {now} {}, baseline {allowed}. {}",
                        spec.noun, spec.advice
                    ));
                }
            }
        }
    }
    violations
}
