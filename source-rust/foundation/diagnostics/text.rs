// Plain and bounded/escaped text renderers for diagnostics, plus Windows verbatim path stripping.

use crate::{Diagnostic, DiagnosticSeverity};
use std::borrow::Cow;
use std::fmt;
use std::path::Path;

const MAXIMUM_MESSAGE_BYTES: usize = 4_096;

/// Format a source path for human-facing diagnostics, stripping the Windows
/// verbatim extended-length prefix (`\\?\` / `\\?\UNC\`) added by
/// `std::fs::canonicalize`.
pub fn display_diagnostic_path(path: &Path) -> Cow<'_, str> {
    match path.to_string_lossy() {
        Cow::Borrowed(text) => {
            if let Some(unc) = text.strip_prefix(r"\\?\UNC\") {
                Cow::Owned([r"\\", unc].concat())
            } else if let Some(stripped) = text.strip_prefix(r"\\?\") {
                Cow::Borrowed(stripped)
            } else {
                Cow::Borrowed(text)
            }
        }
        Cow::Owned(mut text) => {
            if text.starts_with(r"\\?\UNC\") {
                // Drop `?\UNC\` so `\\?\UNC\server\share` becomes `\\server\share`.
                text.drain(2..8);
            } else if text.starts_with(r"\\?\") {
                text.drain(..4);
            }
            Cow::Owned(text)
        }
    }
}

/// Render a frontend error with its file coordinates in one output allocation.
#[cold]
#[inline(never)]
pub fn located_message(
    path: &Path,
    position: source_text::SourcePosition,
    message: &str,
) -> String {
    use std::fmt::Write;
    let path = display_diagnostic_path(path);
    let digits = |value: usize| value.checked_ilog10().unwrap_or(0) as usize + 1;
    let mut output = String::with_capacity(
        path.len() + digits(position.line) + digits(position.column) + "::: ".len() + message.len(),
    );
    write!(
        output,
        "{path}:{}:{}: {message}",
        position.line, position.column
    )
    .expect("writing to a String cannot fail");
    output
}

pub type WriteDiagnosticList<'a> =
    dyn Fn(&mut fmt::Formatter<'_>, &[Diagnostic]) -> fmt::Result + 'a;

#[cold]
#[inline(never)]
pub fn write_bounded_diagnostics(
    formatter: &mut fmt::Formatter<'_>,
    diagnostics: &[Diagnostic],
) -> fmt::Result {
    for diagnostic in diagnostics {
        write_one_diagnostic(formatter, diagnostic)?;
    }
    Ok(())
}

/// Escape message bytes and cap their length before writing to a terminal or report.
#[cold]
#[inline(never)]
pub fn write_one_diagnostic(
    formatter: &mut impl fmt::Write,
    diagnostic: &Diagnostic,
) -> fmt::Result {
    write_diagnostic(formatter, diagnostic, MAXIMUM_MESSAGE_BYTES)
}

/// Write every message byte when the caller requests full detail.
#[cold]
#[inline(never)]
pub fn write_full_diagnostic(
    formatter: &mut impl fmt::Write,
    diagnostic: &Diagnostic,
) -> fmt::Result {
    write_diagnostic(formatter, diagnostic, diagnostic.message.len())
}

// Flush maximal runs of printable unescaped ASCII in one `write_str` call and escape
// control/non-ASCII bytes so terminal reports stay single-line and free of raw control sequences.
#[cold]
#[inline(never)]
fn write_escaped_literal_bytes(formatter: &mut impl fmt::Write, bytes: &[u8]) -> fmt::Result {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut plain_run_start_offset = 0usize;
    for (byte_index, &byte) in bytes.iter().enumerate() {
        let is_unescaped_ascii = (0x20..=0x7e).contains(&byte) && byte != b'\\' && byte != b'"';
        if is_unescaped_ascii {
            continue;
        }
        if plain_run_start_offset < byte_index {
            let plain_text = std::str::from_utf8(&bytes[plain_run_start_offset..byte_index])
                .expect("plain ASCII byte run is valid UTF-8");
            formatter.write_str(plain_text)?;
        }
        match byte {
            b'\\' => formatter.write_str("\\\\")?,
            b'"' => formatter.write_str("\\\"")?,
            b'\n' => formatter.write_str("\\n")?,
            b'\r' => formatter.write_str("\\r")?,
            b'\t' => formatter.write_str("\\t")?,
            _ => {
                let hex_escape_bytes = [
                    b'\\',
                    b'x',
                    HEX[(byte >> 4) as usize],
                    HEX[(byte & 0x0f) as usize],
                ];
                let hex_escape =
                    std::str::from_utf8(&hex_escape_bytes).expect("hex escape is valid ASCII");
                formatter.write_str(hex_escape)?;
            }
        }
        plain_run_start_offset = byte_index + 1;
    }
    if plain_run_start_offset < bytes.len() {
        let plain_text = std::str::from_utf8(&bytes[plain_run_start_offset..])
            .expect("plain ASCII byte run is valid UTF-8");
        formatter.write_str(plain_text)?;
    }
    Ok(())
}

#[cold]
#[inline(never)]
fn write_diagnostic(
    formatter: &mut impl fmt::Write,
    diagnostic: &Diagnostic,
    message_byte_limit: usize,
) -> fmt::Result {
    let header_prefix = match diagnostic.severity {
        DiagnosticSeverity::Error => "\n  error: ",
        DiagnosticSeverity::Warning => "\n  warning: ",
        DiagnosticSeverity::Note => "\n  note: ",
    };
    formatter.write_str(header_prefix)?;
    let message_bytes = diagnostic.message.as_bytes();
    let displayed_byte_count = message_bytes.len().min(message_byte_limit);
    write_escaped_literal_bytes(formatter, &message_bytes[..displayed_byte_count])?;
    if displayed_byte_count != message_bytes.len() {
        write!(
            formatter,
            " [truncated; {} message bytes omitted]",
            message_bytes.len() - displayed_byte_count
        )?;
    }
    write_location(formatter, diagnostic)
}

#[cold]
#[inline(never)]
pub(crate) fn write_location(writer: &mut impl fmt::Write, diagnostic: &Diagnostic) -> fmt::Result {
    if let Some(context) = diagnostic.build_context {
        if let Some(stage) = diagnostic.stage {
            write!(
                writer,
                "\n    during {} while {}",
                stage.label(),
                context.label()
            )?;
        } else {
            write!(writer, "\n    while {}", context.label())?;
        }
    }
    if let Some(location) = &diagnostic.resolved_location {
        let display_path = display_diagnostic_path(&location.path);
        match &location.package {
            Some(package) => write!(
                writer,
                "\n    in package `{package}`, {display_path}:{}:{}",
                location.line, location.column
            ),
            None => write!(
                writer,
                "\n    at {display_path}:{}:{}",
                location.line, location.column
            ),
        }?;
        if diagnostic.build_context.is_some()
            && let Some(source) = diagnostic.source_span
        {
            write!(
                writer,
                "\n    source bytes {}..{}",
                source.span.start, source.span.end
            )?;
        }
        Ok(())
    } else if let Some(location) = diagnostic.source_span {
        write!(
            writer,
            "\n    source-unit {}, bytes {}..{}",
            location.source_id.0, location.span.start, location.span.end
        )
    } else {
        Ok(())
    }
}

#[cold]
#[inline(never)]
pub fn write_diagnostics(writer: &mut impl fmt::Write, diagnostics: &[Diagnostic]) -> fmt::Result {
    for (diagnostic_index, diagnostic) in diagnostics.iter().enumerate() {
        if diagnostic_index > 0 {
            writer.write_char('\n')?;
        }
        writer.write_str(diagnostic.severity.prefix())?;
        writer.write_str(&diagnostic.message)?;
        write_location(writer, diagnostic)?;
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn render(diagnostics: &[Diagnostic]) -> String {
        let mut text = String::new();
        write_diagnostics(&mut text, diagnostics).expect("a String target accepts every render");
        text
    }

    #[test]
    fn formats_diagnostics_without_trailing_newline() {
        let diagnostics = [
            Diagnostic::error("first problem"),
            Diagnostic::error("second problem"),
        ];

        assert_eq!(
            render(&diagnostics),
            "error: first problem\nerror: second problem"
        );
    }

    #[test]
    fn located_diagnostics_render_their_location_line_after_the_message() {
        let span = source_text::SourceSpan {
            source_id: source_text::SourceId(3),
            span: source_text::Span { start: 7, end: 12 },
        };
        let mut resolved = Diagnostic::error("resolved problem").with_source_span(span);
        resolved.resolved_location = Some(crate::ResolvedSourceLocation {
            package: None,
            path: "main.omg".into(),
            line: 2,
            column: 18,
        });
        let mut packaged = resolved.clone();
        packaged.message = "packaged problem".into();
        packaged.resolved_location.as_mut().unwrap().package = Some("app".into());
        let diagnostics = [
            resolved,
            packaged,
            Diagnostic::error("unresolved problem").with_source_span(span),
            Diagnostic::error("unlocated problem"),
        ];

        assert_eq!(
            render(&diagnostics),
            "error: resolved problem\n    at main.omg:2:18\n\
             error: packaged problem\n    in package `app`, main.omg:2:18\n\
             error: unresolved problem\n    source-unit 3, bytes 7..12\n\
             error: unlocated problem"
        );
    }

    #[test]
    fn windows_verbatim_prefix_is_stripped_when_displaying_diagnostic_paths() {
        assert_eq!(
            display_diagnostic_path(Path::new(r"\\?\C:\Development\Omega\main.omg")),
            r"C:\Development\Omega\main.omg"
        );
        assert_eq!(
            display_diagnostic_path(Path::new(r"\\?\UNC\server\share\main.omg")),
            r"\\server\share\main.omg"
        );
        assert_eq!(
            display_diagnostic_path(Path::new("/home/user/main.omg")),
            "/home/user/main.omg"
        );
    }

    #[test]
    fn bounded_diagnostic_escapes_control_bytes_and_truncates_over_limit() {
        let escaped = Diagnostic::warning("line1\nline2\t\"\\");
        let mut rendered = String::new();
        write_one_diagnostic(&mut rendered, &escaped).unwrap();
        assert_eq!(rendered, "\n  warning: line1\\nline2\\t\\\"\\\\");

        let long_message = "a".repeat(MAXIMUM_MESSAGE_BYTES + 7);
        let long_diagnostic = Diagnostic::error(long_message);
        let mut bounded = String::new();
        write_one_diagnostic(&mut bounded, &long_diagnostic).unwrap();
        assert!(bounded.ends_with(" [truncated; 7 message bytes omitted]"));

        let mut full = String::new();
        write_full_diagnostic(&mut full, &long_diagnostic).unwrap();
        assert_eq!(full.len(), "\n  error: ".len() + MAXIMUM_MESSAGE_BYTES + 7);
    }
}
