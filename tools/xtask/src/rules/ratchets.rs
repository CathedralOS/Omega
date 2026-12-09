//! Code and specification count ratchets plus interior-state source checks.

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
const LARGE_FILES_BASELINE: &str = "tools/ratchets/large_files.txt";
const OMEGA_SOURCE_ROOT: &str = "source";
pub(super) const LARGE_FILE_LINE_LIMIT: usize = 3_000;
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
    let mut ranges = Vec::new();
    let bytes = text.as_bytes();
    let mut offset = 0usize;
    while let Some((rel_start, rel_open_after)) = find_test_module(&text[offset..]) {
        let start = offset + rel_start;
        let open_after = offset + rel_open_after;
        let mut depth = 1i32;
        let mut pos = open_after;
        while depth > 0 && pos < bytes.len() {
            match bytes[pos] {
                b'{' => depth += 1,
                b'}' => depth -= 1,
                _ => {}
            }
            pos += 1;
        }
        let start_line = text[..start].bytes().filter(|&b| b == b'\n').count() + 1;
        let end_line = text[..pos].bytes().filter(|&b| b == b'\n').count() + 1;
        ranges.push((start_line, end_line));
        offset = pos;
    }
    ranges
}

fn product_rust_files(root: &Path, directories: &[&str]) -> Result<Vec<PathBuf>, String> {
    Ok(rust_files(root, directories)?
        .into_iter()
        .filter(|path| is_product_path(root, path))
        .collect())
}

fn product_omega_files(root: &Path, directories: &[&str]) -> Result<Vec<PathBuf>, String> {
    let mut files = Vec::new();
    for directory in directories {
        collect_files_with_ext(&root.join(directory), root, "omg", &mut files)?;
    }
    Ok(files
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

fn has_source_string_literal(s: &str) -> bool {
    let bytes = s.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'"' {
            let start = i + 1;
            let mut end = start;
            while end < bytes.len() && bytes[end] != b'"' && bytes[end] != b'\n' {
                end += 1;
            }
            if end < bytes.len() && bytes[end] == b'"' {
                let inner = &s[start..end];
                if inner.ends_with(".rs") || inner.ends_with(".toml") {
                    return true;
                }
                i = end + 1;
                continue;
            }
        }
        i += 1;
    }
    false
}

fn macro_arguments(text: &str, start: usize) -> &str {
    let bytes = text.as_bytes();
    let mut depth = 1i32;
    let mut pos = start;
    while depth > 0 && pos < bytes.len() {
        match bytes[pos] {
            b'(' => depth += 1,
            b')' => depth -= 1,
            _ => {}
        }
        pos += 1;
    }
    &text[start..pos]
}

fn count_source_reads(text: &str) -> usize {
    let bytes = text.as_bytes();
    let mut count = 0;
    let mut i = 0;
    while i < bytes.len() {
        for kw in ["include_str!", "include_bytes!"] {
            if bytes[i..].starts_with(kw.as_bytes()) && (i == 0 || !is_ident_byte(bytes[i - 1])) {
                let mut j = i + kw.len();
                while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if j < bytes.len() && bytes[j] == b'(' {
                    let args = macro_arguments(text, j + 1);
                    if has_source_string_literal(args) {
                        count += 1;
                    }
                }
            }
        }
        for kw in ["read_to_string", "fs::read"] {
            if bytes[i..].starts_with(kw.as_bytes())
                && (i == 0 || !is_ident_byte(bytes[i - 1]))
                && !is_ident_byte(*bytes.get(i + kw.len()).unwrap_or(&b' '))
            {
                let mut j = i + kw.len();
                while j < bytes.len() && bytes[j].is_ascii_whitespace() {
                    j += 1;
                }
                if j < bytes.len() && bytes[j] == b'(' {
                    let rest = &text[j + 1..];
                    // Match `[^;]{0,240}?"[^"]*\.(?:rs|toml)"`
                    let mut byte_pos = 0usize;
                    let mut matched_end = None;
                    for (chars_seen, ch) in rest.chars().enumerate() {
                        if ch == ';' || chars_seen > 240 {
                            break;
                        }
                        let candidate = &rest[byte_pos..];
                        if let Some(inner_rest) = candidate.strip_prefix('"')
                            && let Some(q_end) = inner_rest.find('"')
                        {
                            let lit = &inner_rest[..q_end];
                            if lit.ends_with(".rs") || lit.ends_with(".toml") {
                                matched_end = Some(j + 1 + byte_pos + 1 + q_end + 1);
                                break;
                            }
                        }
                        byte_pos += ch.len_utf8();
                    }
                    if let Some(next_i) = matched_end {
                        count += 1;
                        i = next_i;
                        continue;
                    }
                }
            }
        }
        i += 1;
    }
    count
}

// --- 2. Status phrases in contracts ---

fn tokenize_words_with_positions(text: &str) -> Vec<(usize, usize, String)> {
    let bytes = text.as_bytes();
    let mut words = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        if is_ident_byte(bytes[i]) {
            let start = i;
            while i < bytes.len() && is_ident_byte(bytes[i]) {
                i += 1;
            }
            words.push((start, i, text[start..i].to_ascii_lowercase()));
        } else {
            i += 1;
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
    let mut idx = 0;
    while idx < words.len() {
        let w0 = words[idx].2.as_str();
        let w1 = words.get(idx + 1).map(|(_, _, w)| w.as_str());
        let w2 = words.get(idx + 2).map(|(_, _, w)| w.as_str());

        let between = |a: usize, b: usize| -> bool {
            text[words[a].1..words[b].0]
                .chars()
                .all(char::is_whitespace)
        };

        // Check `re-verified`: tokenized as `re` `-` `verified`
        if w0 == "re"
            && w1 == Some("verified")
            && text.get(words[idx].1..words[idx + 1].0) == Some("-")
        {
            count += 1;
            idx += 2;
            continue;
        }

        let matched_len = if idx + 1 < words.len() && between(idx, idx + 1) {
            match (w0, w1.unwrap_or(""), w2) {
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
                        && idx + 2 < words.len()
                        && between(idx + 1, idx + 2) =>
                {
                    3
                }
                ("enforced" | "claimed", "today", _) => 2,
                ("is" | "are", "still", Some("open"))
                    if idx + 2 < words.len() && between(idx + 1, idx + 2) =>
                {
                    3
                }
                ("remain" | "remains", "open" | "unfinished" | "unimplemented", _) => 2,
                ("remain", "migration", _) | ("migration", "work", _) => 2,
                ("not", "a", Some("claim"))
                    if idx + 2 < words.len() && between(idx + 1, idx + 2) =>
                {
                    3
                }
                ("does", "not", Some("claim"))
                    if idx + 2 < words.len() && between(idx + 1, idx + 2) =>
                {
                    3
                }
                ("is" | "are", "implemented", _) => 2,
                _ => 0,
            }
        } else {
            0
        };

        if matched_len > 0 {
            count += 1;
            idx += matched_len;
        } else {
            idx += 1;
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
    let mut i = 0;
    while let Some(rel) = text[i..].find("#[cfg(") {
        let start = i + rel;
        let after_cfg = start + "#[cfg(".len();
        let rest = &text[after_cfg..];
        let after_prefix = rest.strip_prefix("all(").unwrap_or(rest);
        if after_prefix.starts_with("test")
            && !is_ident_byte(*after_prefix.as_bytes().get(4).unwrap_or(&b')'))
            && let Some(close_bracket) = text[after_cfg..].find(']')
        {
            let mut pos = after_cfg + close_bracket + 1;
            // Skip whitespace and any following `#[...]` attributes
            loop {
                while pos < bytes.len() && bytes[pos].is_ascii_whitespace() {
                    pos += 1;
                }
                if text[pos..].starts_with("#[")
                    && let Some(attr_end) = text[pos + 2..].find(']')
                {
                    pos += 2 + attr_end + 1;
                    continue;
                }
                break;
            }
            // Optional `pub` / `pub(...)`
            if text[pos..].starts_with("pub") {
                let p_after = pos + 3;
                if p_after < bytes.len() && bytes[p_after] == b'(' {
                    if let Some(rp) = text[p_after..].find(')') {
                        pos = p_after + rp + 1;
                    }
                } else if p_after < bytes.len() && bytes[p_after].is_ascii_whitespace() {
                    pos = p_after;
                }
                while pos < bytes.len() && bytes[pos].is_ascii_whitespace() {
                    pos += 1;
                }
            }
            if text[pos..].starts_with("mod")
                && bytes.get(pos + 3).is_some_and(|b| b.is_ascii_whitespace())
            {
                pos += 3;
                while pos < bytes.len() && bytes[pos].is_ascii_whitespace() {
                    pos += 1;
                }
                let name_start = pos;
                while pos < bytes.len() && is_ident_byte(bytes[pos]) {
                    pos += 1;
                }
                if pos > name_start {
                    while pos < bytes.len() && bytes[pos].is_ascii_whitespace() {
                        pos += 1;
                    }
                    if pos < bytes.len() && bytes[pos] == b'{' {
                        return Some((start, pos + 1));
                    }
                }
            }
        }
        i = start + "#[cfg(".len();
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
    let mut i = 0;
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
    while i < bytes.len() {
        let mut matched_end = None;
        if i == 0 || !is_ident_byte(bytes[i - 1]) {
            for map_ty in MAP_TYPES {
                if bytes[i..].starts_with(map_ty.as_bytes()) {
                    let mut pos = i + map_ty.len();
                    while pos < bytes.len() && bytes[pos].is_ascii_whitespace() {
                        pos += 1;
                    }
                    if pos < bytes.len() && bytes[pos] == b'<' {
                        pos += 1;
                        while pos < bytes.len() && bytes[pos].is_ascii_whitespace() {
                            pos += 1;
                        }
                        if pos < bytes.len() && bytes[pos] == b'&' {
                            pos += 1;
                            while pos < bytes.len() && bytes[pos].is_ascii_whitespace() {
                                pos += 1;
                            }
                        }
                        // Zero or more `\w+::`
                        loop {
                            let seg_start = pos;
                            while pos < bytes.len() && is_ident_byte(bytes[pos]) {
                                pos += 1;
                            }
                            if pos > seg_start && bytes[pos..].starts_with(b"::") {
                                pos += 2;
                                continue;
                            }
                            pos = seg_start;
                            break;
                        }
                        let key_start = pos;
                        while pos < bytes.len() && is_ident_byte(bytes[pos]) {
                            pos += 1;
                        }
                        if pos > key_start {
                            let key = &clean[key_start..pos];
                            if key.ends_with("Handle")
                                || semantic_ids.contains(key)
                                || BACKEND_DENSE_IDS.contains(&key)
                            {
                                matched_end = Some(pos);
                            }
                        }
                    }
                    break;
                }
            }
        }
        if let Some(end) = matched_end {
            count += 1;
            i = end;
        } else {
            i += 1;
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
    let mut i = 0;
    while i < bytes.len() {
        // Branch 1: `\blet\s+(?:mut\s+)?{CACHE_NAME}\b`
        if (i == 0 || !is_ident_byte(bytes[i - 1]))
            && bytes[i..].starts_with(b"let")
            && bytes.get(i + 3).is_some_and(|b| b.is_ascii_whitespace())
        {
            let mut pos = i + 3;
            while pos < bytes.len() && bytes[pos].is_ascii_whitespace() {
                pos += 1;
            }
            if bytes[pos..].starts_with(b"mut")
                && bytes.get(pos + 3).is_some_and(|b| b.is_ascii_whitespace())
            {
                pos += 3;
                while pos < bytes.len() && bytes[pos].is_ascii_whitespace() {
                    pos += 1;
                }
            }
            let id_start = pos;
            while pos < bytes.len() && is_ident_byte(bytes[pos]) {
                pos += 1;
            }
            if pos > id_start && is_cache_name(&clean[id_start..pos]) {
                count += 1;
                i = pos;
                continue;
            }
        }
        // Branch 2: `\b{CACHE_NAME}\s*:(?!:)`
        // Branch 4: `\b(?:OwnedIndex|KeyedRows)\b`
        if (i == 0 || !is_ident_byte(bytes[i - 1])) && is_ident_byte(bytes[i]) {
            let mut pos = i;
            while pos < bytes.len() && is_ident_byte(bytes[pos]) {
                pos += 1;
            }
            let ident = &clean[i..pos];
            if is_cache_name(ident) {
                let mut colon_pos = pos;
                while colon_pos < bytes.len() && bytes[colon_pos].is_ascii_whitespace() {
                    colon_pos += 1;
                }
                if colon_pos < bytes.len()
                    && bytes[colon_pos] == b':'
                    && bytes.get(colon_pos + 1) != Some(&b':')
                {
                    count += 1;
                    i = colon_pos + 1;
                    continue;
                }
            }
            if matches!(ident, "OwnedIndex" | "KeyedRows") {
                count += 1;
                i = pos;
                continue;
            }
        }
        // Branch 3: `(?<!:):(?!:)\s*&?\s*(?:mut\s+)?(?:\w+::)*\w*(?:Cache|Memo(?!r))\w*\b`
        if bytes[i] == b':' && (i == 0 || bytes[i - 1] != b':') && bytes.get(i + 1) != Some(&b':') {
            let mut pos = i + 1;
            while pos < bytes.len() && bytes[pos].is_ascii_whitespace() {
                pos += 1;
            }
            if pos < bytes.len() && bytes[pos] == b'&' {
                pos += 1;
                while pos < bytes.len() && bytes[pos].is_ascii_whitespace() {
                    pos += 1;
                }
            }
            if bytes[pos..].starts_with(b"mut")
                && bytes.get(pos + 3).is_some_and(|b| b.is_ascii_whitespace())
            {
                pos += 3;
                while pos < bytes.len() && bytes[pos].is_ascii_whitespace() {
                    pos += 1;
                }
            }
            // Match `(?:\w+::)*\w*(?:Cache|Memo(?!r))\w*\b`
            let mut seg_pos = pos;
            let mut last_match_end = None;
            loop {
                let s = seg_pos;
                while seg_pos < bytes.len() && is_ident_byte(bytes[seg_pos]) {
                    seg_pos += 1;
                }
                if seg_pos > s && is_cache_type(&clean[s..seg_pos]) {
                    last_match_end = Some(seg_pos);
                }
                if seg_pos > s && bytes[seg_pos..].starts_with(b"::") {
                    seg_pos += 2;
                    continue;
                }
                break;
            }
            if let Some(end) = last_match_end {
                count += 1;
                i = end;
            } else {
                i += 1;
            }
            continue;
        }
        i += 1;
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

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum RatchetMode {
    Exact,
    Ceiling { default_limit: usize },
}

pub(super) struct RatchetSpec {
    pub(super) baseline: &'static str,
    pub(super) flag: &'static str,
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
        baseline: LARGE_FILES_BASELINE,
        flag: "update-large-files",
        noun: "lines",
        header: &[
            "Production .omg files (> 3,000 lines) under source/ and production .rs files (> 3,000 lines) under source-rust/.",
            "Descending ceiling: fails if a new file crosses 3,000 lines or an existing ratcheted file grows beyond its cap.",
        ],
        advice: "Keep production source files at or below 3,000 lines (or within their existing cap) by splitting cohesive helpers into sibling modules.",
        mode: RatchetMode::Ceiling {
            default_limit: LARGE_FILE_LINE_LIMIT,
        },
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

/// Compute all 8 ratchets and `checking_interior_state_violations` in a single
/// parallel pass, reading each `.rs`, `.omg`, and contract `.md` file once.
pub(super) fn compute_all_ratchet_counts(
    root: &Path,
    semantic_ids: &BTreeSet<String>,
) -> Result<([BTreeMap<String, usize>; 8], Vec<String>), String> {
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

    let omega_files = product_omega_files(root, &[OMEGA_SOURCE_ROOT])?;
    let contracts = contract_files(root)?;

    let workers = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(4)
        .clamp(1, 8);
    let chunk_size = all_rs.len().div_ceil(workers).max(1);

    let (rs_results, (omg_res, contract_res)) = std::thread::scope(|s| {
        let omg_handle = s.spawn(|| -> Result<BTreeMap<String, usize>, String> {
            let mut large = BTreeMap::new();
            for path in &omega_files {
                let text = fs::read_to_string(path)
                    .map_err(|error| format!("{}: {error}", path.display()))?;
                let lines = text.lines().count();
                if lines > LARGE_FILE_LINE_LIMIT
                    && let Ok(rel) = path.strip_prefix(root)
                {
                    large.insert(rel.to_string_lossy().replace('\\', "/"), lines);
                }
            }
            Ok(large)
        });
        let contract_handle = s.spawn(|| -> Result<BTreeMap<String, usize>, String> {
            let mut status_counts = BTreeMap::new();
            for path in &contracts {
                let text = fs::read_to_string(path)
                    .map_err(|error| format!("{}: {error}", path.display()))?;
                let c = count_status_phrases(&text);
                if c > 0
                    && let Ok(rel) = path.strip_prefix(root)
                {
                    status_counts.insert(rel.to_string_lossy().replace('\\', "/"), c);
                }
            }
            Ok(status_counts)
        });

        let mut rs_handles = Vec::new();
        for chunk in all_rs.chunks(chunk_size) {
            rs_handles.push(s.spawn(move || {
                let mut local_maps: [BTreeMap<String, usize>; 8] = Default::default();
                let mut local_interior = Vec::new();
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
                        local_maps[0].insert(rel.clone(), reads);
                    }

                    if CHECKING_STATE_ROOTS.iter().any(|d| path_under_dir(&rel, d))
                        && path
                            .file_name()
                            .is_none_or(|n| n != "immutable_checking_input.rs")
                    {
                        for token in CHECKING_STATE_FORBIDDEN {
                            if text.contains(token) {
                                local_interior.push(format!(
                                    "{rel}: contains `{token}`. Checking holds no hidden mutable state (immutable_checking_input.rs): pass the state explicitly"
                                ));
                            }
                        }
                    }

                    if is_product_rel_path(&rel) {
                        let lines = text.lines().count();
                        if lines > LARGE_FILE_LINE_LIMIT {
                            local_maps[7].insert(rel.clone(), lines);
                        }
                        let clean = product_text(&text);
                        let dense = count_dense_id_maps_clean(&clean, semantic_ids);
                        if dense > 0 {
                            local_maps[2].insert(rel.clone(), dense);
                        }
                        let cache = count_cache_state_clean(&clean);
                        if cache > 0 {
                            local_maps[3].insert(rel.clone(), cache);
                        }
                        if PLACE_TRANSPORT_ROOTS.iter().any(|d| path_under_dir(&rel, d)) {
                            let pt = count_place_transport_clean(&clean);
                            if pt > 0 {
                                local_maps[4].insert(rel.clone(), pt);
                            }
                        }
                        if path_under_dir(&rel, CLAUSE_READER_ROOT) {
                            let cr = count_clause_term_readers_clean(&clean);
                            *local_maps[5]
                                .entry(CLAUSE_READER_ROOT.to_owned())
                                .or_default() += cr;
                        }
                    }
                }
                Ok::<_, String>((local_maps, local_interior))
            }));
        }

        let mut rs_out = Vec::with_capacity(rs_handles.len());
        for h in rs_handles {
            rs_out.push(h.join().expect("ratchet worker thread panicked"));
        }
        let omg_out = omg_handle.join().expect("omega ratchet thread panicked");
        let contract_out = contract_handle
            .join()
            .expect("contract ratchet thread panicked");
        (rs_out, (omg_out, contract_out))
    });

    let mut all_counts: [BTreeMap<String, usize>; 8] = Default::default();
    all_counts[1] = contract_res?;
    all_counts[6].insert(RUST_ROOT.to_owned(), crate_count);
    all_counts[7] = omg_res?;

    for res in rs_results {
        let (local_maps, local_interior) = res?;
        for idx in [0, 2, 3, 4, 7] {
            all_counts[idx].extend(local_maps[idx].clone());
        }
        if let Some(&cr) = local_maps[5].get(CLAUSE_READER_ROOT) {
            *all_counts[5]
                .entry(CLAUSE_READER_ROOT.to_owned())
                .or_default() += cr;
        }
        interior_violations.extend(local_interior);
    }
    interior_violations.sort();

    Ok((all_counts, interior_violations))
}

pub(super) fn compute_ratchet_counts(
    root: &Path,
    index: usize,
    semantic_ids: &BTreeSet<String>,
) -> Result<BTreeMap<String, usize>, String> {
    if index == 6 {
        let mut counts = BTreeMap::new();
        counts.insert(RUST_ROOT.to_owned(), count_workspace_crates(root)?);
        return Ok(counts);
    }
    if index == 7 {
        let mut files = product_rust_files(root, &[RUST_ROOT])?;
        files.extend(product_omega_files(root, &[OMEGA_SOURCE_ROOT])?);
        let mut counts = BTreeMap::new();
        for path in files {
            let text = fs::read_to_string(&path)
                .map_err(|error| format!("{}: {error}", path.display()))?;
            let lines = text.lines().count();
            if lines > LARGE_FILE_LINE_LIMIT
                && let Ok(rel) = path.strip_prefix(root)
            {
                counts.insert(rel.to_string_lossy().replace('\\', "/"), lines);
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
        let c = match index {
            0 => count_source_reads(&text),
            1 => count_status_phrases(&text),
            2 => count_dense_id_maps(&text, semantic_ids),
            3 => count_cache_state(&text),
            4 => count_place_transport(&text),
            5 => count_clause_term_readers(&text),
            _ => 0,
        };
        if index == 5 {
            *counts.entry(CLAUSE_READER_ROOT.to_owned()).or_default() += c;
        } else if c > 0
            && let Ok(rel) = path.strip_prefix(root)
        {
            counts.insert(rel.to_string_lossy().replace('\\', "/"), c);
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
