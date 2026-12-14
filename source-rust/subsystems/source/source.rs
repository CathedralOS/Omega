//! Source operations on authored Omega files.
#![forbid(unsafe_code)]

#[cfg(feature = "analysis")]
#[path = "analysis/analysis.rs"]
pub mod analysis;
#[cfg(feature = "complexity")]
#[path = "complexity/complexity.rs"]
pub mod complexity;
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
use std::path::Path;

/// Check the named file's syntax without resolving imports.
pub fn parse_file(path: &Path) -> Result<(), String> {
    let bytes = std::fs::read(path).map_err(|error| format!("{}: {error}", path.display()))?;
    let diagnostic = |start: usize, end: usize, message: &str| {
        let prefix = &bytes[..start];
        let line = 1 + prefix.iter().filter(|&&byte| byte == b'\n').count();
        let column = 1 + prefix
            .rsplit(|&byte| byte == b'\n')
            .next()
            .unwrap_or_default()
            .len();
        format!(
            "{}:{line}:{column}: {message} (bytes {start}..{end})",
            path.display()
        )
    };
    let text = std::str::from_utf8(&bytes).map_err(|error| {
        let start = error.valid_up_to();
        let end = error
            .error_len()
            .map_or(bytes.len(), |length| start + length);
        diagnostic(start, end, "invalid UTF-8")
    })?;
    source_syntax::parse_text(text)
        .map(|_| ())
        .map_err(|error| {
            let (message, span) = match error {
                SourceParseError::Lex { message, span }
                | SourceParseError::Parse { message, span } => (message, span),
            };
            diagnostic(span.start, span.end, &message)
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
