// Entry points for `omega source format` across in-memory text, single files, and directories.
//
// Formatting runs as a four-step pipeline:
// 1. Parse the input with `source_syntax::parse_text` so syntactically invalid files fail
//    immediately with a line:column diagnostic instead of being mangled.
// 2. Pack the raw token stream into `FormatterTokenStream` (`stream.rs`), separating code
//    tokens from comments and anchoring every comment and blank-line gap to a code token.
// 3. Render the stream through the width-aware printer (`printer.rs`) under `FormatRules`
//    (`rules.rs`).
// 4. Whenever the output differs from the input, re-parse and verify (`verify.rs`) that
//    every comment and code token survived verbatim (modulo permitted trailing-comma and
//    redundant default import-alias removals). If output equals input, we skip verification
//    because the input already parsed identically.
//
// Directory traversal (`format_paths`) skips `.git`, `target`, `build`, and `.agents`, then
// sorts and deduplicates paths so `--check` reports stay deterministic across filesystems.

// Scope boundary: this module only rewrites layout, trailing commas, and redundant default
// `as <stem>` import aliases. Semantic rewrites belong in `rewrite/`. `FormatRules` stays
// crate-private so the canonical style can evolve without committing to a public config
// schema.

// End-to-end idempotence tests over the bundled library and Omega compiler sources live in
// `format/tests.rs`.

mod printer;
mod rules;
mod stream;
mod verify;

use rules::FormatRules;
use source_syntax::SourceParseError;
use std::path::{Path, PathBuf};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum FormatOutcome {
    /// File was already formatted identically.
    Unchanged,
    /// File needed formatting (and was updated in place when `check == false`).
    Changed,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FormatReport {
    pub checked_files: usize, // Total unique `.omg` files inspected after directory expansion.
    pub changed_files: Vec<PathBuf>, // Subset whose formatted text differed from disk (sorted).
}

/// Format one in-memory Omega source string using the default internal ruleset.
pub fn format_text(source: &str) -> Result<String, String> {
    format_text_with_rules(source, &FormatRules::default())
}

pub(crate) fn format_text_with_rules(source: &str, rules: &FormatRules) -> Result<String, String> {
    let parsed_source = source_syntax::parse_text(source).map_err(|error| {
        let (message, span) = match error {
            SourceParseError::Lex { message, span } | SourceParseError::Parse { message, span } => {
                (message, span)
            }
        };
        format_diagnostic(None, source.as_bytes(), span.start, span.end, &message)
    })?;
    let formatter_tokens =
        stream::FormatterTokenStream::from_source_tokens(source, &parsed_source.tokens);
    let formatted_source = printer::print(&formatter_tokens, rules);
    if formatted_source != source {
        verify::verify_tokens_and_comments_preserved(&formatter_tokens, &formatted_source)?;
    }
    Ok(formatted_source)
}

/// Format one file or recursively format all `.omg` files under each directory
/// in `paths`. When `check` is true, reports files needing formatting without
/// modifying any file on disk.
pub fn format_paths(paths: &[PathBuf], check: bool) -> Result<FormatReport, String> {
    let mut source_files = Vec::new();
    for requested_path in paths {
        collect_omg_files(requested_path, &mut source_files)?;
    }
    if source_files.len() > 1 {
        if !source_files.is_sorted() {
            source_files.sort();
        }
        source_files.dedup();
    }

    let mut changed_files = Vec::new();
    for source_path in &source_files {
        match format_file(source_path, check)? {
            FormatOutcome::Unchanged => {}
            FormatOutcome::Changed => changed_files.push(source_path.clone()),
        }
    }
    Ok(FormatReport {
        checked_files: source_files.len(),
        changed_files,
    })
}

pub fn format_file(path: &Path, check: bool) -> Result<FormatOutcome, String> {
    let source_bytes =
        std::fs::read(path).map_err(|error| format!("{}: {error}", path.display()))?;
    let source_text = std::str::from_utf8(&source_bytes).map_err(|error| {
        let invalid_start_offset = error.valid_up_to();
        let invalid_end_offset = error
            .error_len()
            .map_or(source_bytes.len(), |invalid_byte_count| {
                invalid_start_offset + invalid_byte_count
            });
        format_diagnostic(
            Some(path),
            &source_bytes,
            invalid_start_offset,
            invalid_end_offset,
            "invalid UTF-8",
        )
    })?;

    let parsed_source = source_syntax::parse_text(source_text).map_err(|error| {
        let (message, span) = match error {
            SourceParseError::Lex { message, span } | SourceParseError::Parse { message, span } => {
                (message, span)
            }
        };
        format_diagnostic(Some(path), &source_bytes, span.start, span.end, &message)
    })?;

    let formatter_tokens =
        stream::FormatterTokenStream::from_source_tokens(source_text, &parsed_source.tokens);
    let formatted_source = printer::print(&formatter_tokens, &FormatRules::default());
    if formatted_source == source_text {
        return Ok(FormatOutcome::Unchanged);
    }
    verify::verify_tokens_and_comments_preserved(&formatter_tokens, &formatted_source)
        .map_err(|error| format!("{}: {error}", path.display()))?;

    if !check {
        std::fs::write(path, formatted_source.as_bytes())
            .map_err(|error| format!("{}: {error}", path.display()))?;
    }
    Ok(FormatOutcome::Changed)
}

fn collect_omg_files(path: &Path, source_files: &mut Vec<PathBuf>) -> Result<(), String> {
    let path_metadata =
        std::fs::metadata(path).map_err(|error| format!("{}: {error}", path.display()))?;
    if path_metadata.is_file() {
        source_files.push(path.to_path_buf());
        return Ok(());
    }
    if path_metadata.is_dir() {
        return collect_omg_files_in_dir(path, source_files);
    }
    Err(format!(
        "{}: not a regular file or directory",
        path.display()
    ))
}

#[derive(Clone, Copy)]
enum ChildEntryKind {
    Directory,
    File,
    NeedsMetadata, // Symlink or filesystem where `DirEntry::file_type` requires a `stat` fallback.
}

fn collect_omg_files_in_dir(dir: &Path, source_files: &mut Vec<PathBuf>) -> Result<(), String> {
    let mut children: Vec<(PathBuf, ChildEntryKind)> = Vec::new();
    for entry in std::fs::read_dir(dir).map_err(|error| format!("{}: {error}", dir.display()))? {
        let directory_entry = entry.map_err(|error| format!("{}: {error}", dir.display()))?;
        let child_path = directory_entry.path();
        let entry_kind = match directory_entry.file_type() {
            Ok(file_type) if file_type.is_dir() => {
                if let Some(directory_name) =
                    child_path.file_name().and_then(std::ffi::OsStr::to_str)
                    && matches!(directory_name, ".git" | "target" | "build" | ".agents")
                {
                    continue;
                }
                ChildEntryKind::Directory
            }
            Ok(file_type) if file_type.is_file() => {
                if child_path.extension().and_then(std::ffi::OsStr::to_str) != Some("omg") {
                    continue;
                }
                ChildEntryKind::File
            }
            Ok(_) | Err(_) => ChildEntryKind::NeedsMetadata,
        };
        children.push((child_path, entry_kind));
    }
    if !children.windows(2).all(|pair| pair[0].0 <= pair[1].0) {
        children.sort_by(|(left, _), (right, _)| left.cmp(right));
    }
    for (child_path, entry_kind) in children {
        match entry_kind {
            ChildEntryKind::Directory => collect_omg_files_in_dir(&child_path, source_files)?,
            ChildEntryKind::File => source_files.push(child_path),
            ChildEntryKind::NeedsMetadata => {
                let child_metadata = std::fs::metadata(&child_path)
                    .map_err(|error| format!("{}: {error}", child_path.display()))?;
                if child_metadata.is_dir() {
                    if let Some(directory_name) =
                        child_path.file_name().and_then(std::ffi::OsStr::to_str)
                        && matches!(directory_name, ".git" | "target" | "build" | ".agents")
                    {
                        continue;
                    }
                    collect_omg_files_in_dir(&child_path, source_files)?;
                } else if child_metadata.is_file()
                    && child_path.extension().and_then(std::ffi::OsStr::to_str) == Some("omg")
                {
                    source_files.push(child_path);
                }
            }
        }
    }
    Ok(())
}

fn format_diagnostic(
    path: Option<&Path>,
    bytes: &[u8],
    start_byte_offset: usize,
    end_byte_offset: usize,
    message: &str,
) -> String {
    let bytes_before_error = &bytes[..start_byte_offset.min(bytes.len())];
    let mut line_number = 1usize;
    let mut last_line_start = 0usize;
    for (index, &byte) in bytes_before_error.iter().enumerate() {
        if byte == b'\n' {
            line_number += 1;
            last_line_start = index + 1;
        }
    }
    let byte_column = 1 + (bytes_before_error.len() - last_line_start);
    match path {
        Some(path) => format!(
            "{}:{line_number}:{byte_column}: {message} (bytes {start_byte_offset}..{end_byte_offset})",
            path.display()
        ),
        None => format!(
            "{line_number}:{byte_column}: {message} (bytes {start_byte_offset}..{end_byte_offset})"
        ),
    }
}

#[cfg(test)]
mod tests;
