// Entry point for source-level tooling over authored Omega (`.omg`) files.
//
// Always exposes syntax checking (`parse_file`, re-exported `parse_text`), the lossless
// formatter (`format`), and the transactional span rewriter (`rewrite`). The optional
// `analysis` and `complexity` submodules are feature-gated and share `requires` for
// advisory bound extraction over published `requires` clauses.
//
// `parse_file` reads raw bytes, validates UTF-8, and runs `source_syntax::parse_text`,
// turning any UTF-8, lex, or parse byte span into a `path:line:column: message (bytes
// start..end)` diagnostic.

// Scope boundary: this crate works on authored source text and (when feature-gated)
// advisory queries over already-published semantic products outside the compiler TCB.
// Import resolution, type checking, proof checking, and Psi lowering belong to
// `source-to-psi`, not here.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

#[cfg(feature = "analysis")]
#[path = "analysis/analysis.rs"]
pub mod analysis;
#[cfg(feature = "complexity")]
#[path = "complexity/complexity.rs"]
pub mod complexity;
mod atomic_file;
#[path = "format/format.rs"]
pub mod format;
#[cfg(any(feature = "analysis", feature = "complexity"))]
mod requires;
#[path = "rewrite/rewrite.rs"]
pub mod rewrite;

pub use format::{FormatOutcome, FormatReport, format_file, format_paths, format_text};
pub use rewrite::{
    FileRewriteCommit, PlannedEdit, RewriteCandidate, RewriteRule, RewriteTarget, apply_edits,
    commit_file_edits, pending_recovery_journal, plan_file_edits, rollback_recovery_journal,
};

use source_syntax::SourceParseError;
pub use source_syntax::parse_text;
use std::path::Path;

/// Format a source diagnostic with 1-based line and Unicode scalar column,
/// matching `source_text::SourcePosition::of` while tolerating invalid UTF-8
/// suffixes after `start_byte_offset`.
pub(crate) fn format_source_diagnostic(
    path: Option<&Path>,
    bytes: &[u8],
    start_byte_offset: usize,
    end_byte_offset: usize,
    message: &str,
) -> String {
    let bytes_before_error = &bytes[..start_byte_offset.min(bytes.len())];
    let mut line_number = 1usize;
    let mut column_number = 1usize;
    for &byte in bytes_before_error {
        if byte == b'\n' {
            line_number += 1;
            column_number = 1;
        } else if byte & 0xc0 != 0x80 {
            column_number += 1;
        }
    }
    match path {
        Some(path) => format!(
            "{}:{line_number}:{column_number}: {message} (bytes {start_byte_offset}..{end_byte_offset})",
            path.display()
        ),
        None => format!(
            "{line_number}:{column_number}: {message} (bytes {start_byte_offset}..{end_byte_offset})"
        ),
    }
}

/// Check the named file's syntax without resolving imports.
pub fn parse_file(path: &Path) -> Result<(), String> {
    let source = read_source(path)?;
    parse_source(&source, Some(path)).map(|_| ())
}

fn read_source(path: &Path) -> Result<String, String> {
    let bytes = std::fs::read(path).map_err(|error| format!("{}: {error}", path.display()))?;
    String::from_utf8(bytes).map_err(|error| {
        let bytes = error.as_bytes();
        let invalid = error.utf8_error();
        let start = invalid.valid_up_to();
        let end = invalid
            .error_len()
            .map_or(bytes.len(), |length| start + length);
        format_source_diagnostic(Some(path), bytes, start, end, "invalid UTF-8")
    })
}

fn parse_source<'text>(
    text: &'text str,
    path: Option<&Path>,
) -> Result<source_syntax::ParsedText<'text>, String> {
    parse_text(text).map_err(|error| {
        let (message, span) = match error {
            SourceParseError::Lex { message, span } | SourceParseError::Parse { message, span } => {
                (message, span)
            }
        };
        format_source_diagnostic(path, text.as_bytes(), span.start, span.end, &message)
    })
}

#[cfg(test)]
mod tests {
    use super::parse_file;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicU64, Ordering};

    const ONE_MIB_STACK: usize = 1024 * 1024;
    static TEMP_COUNTER: AtomicU64 = AtomicU64::new(0);

    fn temp_source_path(label: &str) -> PathBuf {
        let id = TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        std::env::temp_dir().join(format!(
            "omega_source_{label}_{}_{id}.omg",
            std::process::id()
        ))
    }

    #[test]
    fn parse_file_reports_the_first_grammar_error_in_source_order() {
        let path = temp_source_path("grammar");
        for (source, diagnostic) in [
            (
                "machine m(a: u64] {}\n",
                "expected `)`, found punctuation `]` (bytes 16..17)",
            ),
            (
                "data Foo { a: u8",
                "expected token, found EOF (bytes 16..16)",
            ),
            ("const X = 1)", "constant needs a type annotation"),
            (
                "machine ok() { let a = 1; }",
                "a named local must declare its type (bytes 21..22)",
            ),
        ] {
            std::fs::write(&path, source).expect("write invalid source");
            let result = parse_file(&path);
            let _ = std::fs::remove_file(&path);
            let error = result.expect_err("invalid declaration must be rejected");
            assert!(error.contains(diagnostic), "{source:?}: {error}");
        }
        std::fs::write(&path, "machine ok() { let a: u8 = 1; }").expect("write typed local");
        let result = parse_file(&path);
        let _ = std::fs::remove_file(&path);
        result.expect("typed local must parse");
    }

    #[test]
    fn parse_file_handles_deep_types_expressions_and_diagnostics_on_one_mib_stack() {
        std::thread::Builder::new()
            .stack_size(ONE_MIB_STACK)
            .spawn(|| {
                let accepted_type = format!("{}u8{}", "[".repeat(1000), "]".repeat(1000));
                let accepted_expr = format!("{}1{}", "(".repeat(1000), ")".repeat(1000));
                let accepted_source = format!(
                    "data Boxed {{ value: {accepted_type} }}\nconst X: u64 = {accepted_expr};\n"
                );
                let accepted_path = temp_source_path("accepted_deep");
                std::fs::write(&accepted_path, accepted_source).expect("write accepted source");
                let accepted = parse_file(&accepted_path);
                let _ = std::fs::remove_file(&accepted_path);
                assert!(
                    accepted.is_ok(),
                    "1,000-level nested source should parse on 1 MiB stack: {accepted:?}"
                );

                let rejected_type = format!("{}u8{}", "[".repeat(1030), "]".repeat(1030));
                let rejected_source = format!("data TooDeep {{ value: {rejected_type} }}\n");
                let rejected_path = temp_source_path("rejected_deep");
                std::fs::write(&rejected_path, rejected_source).expect("write rejected source");
                let rejected = parse_file(&rejected_path);
                let _ = std::fs::remove_file(&rejected_path);
                let error = rejected.expect_err("1,030-level nested type must be refused");
                assert!(
                    error.contains("nesting is too deep"),
                    "unexpected diagnostic: {error}"
                );
            })
            .expect("spawn 1 MiB parse_file test thread")
            .join()
            .expect("parse_file must not overflow a 1 MiB stack");
    }
}
