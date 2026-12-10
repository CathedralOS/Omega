//! Formatting entry points for `omega source format`.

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
    pub checked_files: usize,
    pub changed_files: Vec<PathBuf>,
}

/// Format one in-memory Omega source string using the default internal ruleset.
pub fn format_text(source: &str) -> Result<String, String> {
    format_text_with_rules(source, &FormatRules::default())
}

pub(crate) fn format_text_with_rules(source: &str, rules: &FormatRules) -> Result<String, String> {
    let parsed = source_syntax::parse_text(source).map_err(|error| {
        let (message, span) = match error {
            SourceParseError::Lex { message, span } | SourceParseError::Parse { message, span } => {
                (message, span)
            }
        };
        format_diagnostic(None, source.as_bytes(), span.start, span.end, &message)
    })?;
    let model = stream::TokenModel::from_stream(source, &parsed.tokens);
    let formatted = printer::print(&model, rules);
    if formatted != source {
        verify::verify_preserved(source, &parsed.tokens, &formatted)?;
    }
    Ok(formatted)
}

/// Format one file or recursively format all `.omg` files under each directory
/// in `paths`. When `check` is true, reports files needing formatting without
/// modifying any file on disk.
pub fn format_paths(paths: &[PathBuf], check: bool) -> Result<FormatReport, String> {
    let mut files = Vec::new();
    for path in paths {
        collect_omg_files(path, &mut files)?;
    }
    files.sort();
    files.dedup();

    let mut changed_files = Vec::new();
    for file in &files {
        match format_file(file, check)? {
            FormatOutcome::Unchanged => {}
            FormatOutcome::Changed => changed_files.push(file.clone()),
        }
    }
    Ok(FormatReport {
        checked_files: files.len(),
        changed_files,
    })
}

pub fn format_file(path: &Path, check: bool) -> Result<FormatOutcome, String> {
    let bytes = std::fs::read(path).map_err(|error| format!("{}: {error}", path.display()))?;
    let text = std::str::from_utf8(&bytes).map_err(|error| {
        let start = error.valid_up_to();
        let end = error
            .error_len()
            .map_or(bytes.len(), |length| start + length);
        format_diagnostic(Some(path), &bytes, start, end, "invalid UTF-8")
    })?;

    let parsed = source_syntax::parse_text(text).map_err(|error| {
        let (message, span) = match error {
            SourceParseError::Lex { message, span } | SourceParseError::Parse { message, span } => {
                (message, span)
            }
        };
        format_diagnostic(Some(path), &bytes, span.start, span.end, &message)
    })?;

    let model = stream::TokenModel::from_stream(text, &parsed.tokens);
    let formatted = printer::print(&model, &FormatRules::default());
    if formatted == text {
        return Ok(FormatOutcome::Unchanged);
    }
    verify::verify_preserved(text, &parsed.tokens, &formatted)
        .map_err(|error| format!("{}: {error}", path.display()))?;

    if !check {
        std::fs::write(path, formatted.as_bytes())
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
        let mut entries: Vec<PathBuf> = std::fs::read_dir(path)
            .map_err(|error| format!("{}: {error}", path.display()))?
            .map(|entry| {
                entry
                    .map(|directory_entry| directory_entry.path())
                    .map_err(|error| format!("{}: {error}", path.display()))
            })
            .collect::<Result<Vec<_>, _>>()?;
        entries.sort();
        for entry in entries {
            let entry_metadata = std::fs::metadata(&entry)
                .map_err(|error| format!("{}: {error}", entry.display()))?;
            if entry_metadata.is_dir() {
                if let Some(name) = entry.file_name().and_then(std::ffi::OsStr::to_str)
                    && matches!(name, ".git" | "target" | "build" | ".agents")
                {
                    continue;
                }
                collect_omg_files(&entry, source_files)?;
            } else if entry_metadata.is_file()
                && entry.extension().and_then(std::ffi::OsStr::to_str) == Some("omg")
            {
                source_files.push(entry);
            }
        }
        return Ok(());
    }
    Err(format!(
        "{}: not a regular file or directory",
        path.display()
    ))
}

fn format_diagnostic(
    path: Option<&Path>,
    bytes: &[u8],
    start: usize,
    end: usize,
    message: &str,
) -> String {
    let prefix = &bytes[..start.min(bytes.len())];
    let line = 1 + prefix.iter().filter(|&&byte| byte == b'\n').count();
    let column = 1 + prefix
        .rsplit(|&byte| byte == b'\n')
        .next()
        .unwrap_or_default()
        .len();
    match path {
        Some(path) => format!(
            "{}:{line}:{column}: {message} (bytes {start}..{end})",
            path.display()
        ),
        None => format!("{line}:{column}: {message} (bytes {start}..{end})"),
    }
}

#[cfg(test)]
mod tests;
