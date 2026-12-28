// Plain and bounded/escaped text renderers for diagnostics, plus Windows verbatim path stripping.

use crate::{Diagnostic, DiagnosticSeverity};
use std::borrow::Cow;
use std::fmt;
use std::ops::Range;
use std::path::Path;

const MAXIMUM_MESSAGE_BYTES: usize = 4_096;

/// Format a source path for human-facing diagnostics, stripping the Windows
/// verbatim extended-length prefix (`\\?\` / `\\?\UNC\`) added by
/// `std::fs::canonicalize`.
pub fn display_diagnostic_path(path: &Path) -> Cow<'_, str> {
    let text = path.to_string_lossy();
    let omitted = verbatim_path_omission(&text);
    match text {
        Cow::Borrowed(text) if omitted.start == 0 => Cow::Borrowed(&text[omitted.end..]),
        Cow::Borrowed(text) => Cow::Owned([&text[..omitted.start], &text[omitted.end..]].concat()),
        Cow::Owned(mut text) => {
            text.drain(omitted);
            Cow::Owned(text)
        }
    }
}

// Keep both leading separators on network paths. Renderers can write the
// retained slices directly, even when a single borrowed string cannot hold both.
fn verbatim_path_omission(text: &str) -> Range<usize> {
    if let Some(remainder) = text.strip_prefix(r"\\?\") {
        if remainder.starts_with(r"UNC\") {
            2..8
        } else {
            0..4
        }
    } else {
        0..0
    }
}

fn diagnostic_path_parts(text: &str) -> (&str, &str) {
    let omitted = verbatim_path_omission(text);
    (&text[..omitted.start], &text[omitted.end..])
}

fn write_path_position(
    writer: &mut impl fmt::Write,
    (prefix, remainder): (&str, &str),
    line: impl fmt::Display,
    column: impl fmt::Display,
) -> fmt::Result {
    write!(writer, "{prefix}{remainder}:{line}:{column}")
}

/// Render a frontend error with its file coordinates in one output allocation.
#[cold]
#[inline(never)]
pub fn located_message(
    path: &Path,
    position: source_text::SourcePosition,
    message: &str,
) -> String {
    let path = path.to_string_lossy();
    let (prefix, remainder) = diagnostic_path_parts(&path);
    let digits = |value: usize| value.checked_ilog10().unwrap_or(0) as usize + 1;
    let mut output = String::with_capacity(
        prefix.len()
            + remainder.len()
            + digits(position.line)
            + digits(position.column)
            + "::: ".len()
            + message.len(),
    );
    write_path_position(
        &mut output,
        (prefix, remainder),
        position.line,
        position.column,
    )
    .expect("writing to a String cannot fail");
    output.push_str(": ");
    output.push_str(message);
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
    source_text::write_escaped_bytes(formatter, &message_bytes[..displayed_byte_count])?;
    if displayed_byte_count != message_bytes.len() {
        write!(
            formatter,
            " [truncated; {} message bytes omitted]",
            message_bytes.len() - displayed_byte_count
        )?;
    }
    write_location_with_escaping(formatter, diagnostic, true)
}

fn write_control_escaped_text(writer: &mut impl fmt::Write, text: &str) -> fmt::Result {
    let mut plain_start = 0usize;
    for (index, character) in text.char_indices() {
        if !character.is_control() {
            continue;
        }
        if plain_start < index {
            writer.write_str(&text[plain_start..index])?;
        }
        match character {
            '\n' => writer.write_str("\\n")?,
            '\r' => writer.write_str("\\r")?,
            '\t' => writer.write_str("\\t")?,
            _ if (character as u32) <= 0x7f => write!(writer, "\\x{:02x}", character as u32)?,
            _ => write!(writer, "\\u{{{:x}}}", character as u32)?,
        }
        plain_start = index + character.len_utf8();
    }
    if plain_start < text.len() {
        writer.write_str(&text[plain_start..])?;
    }
    Ok(())
}

#[cold]
#[inline(never)]
pub(crate) fn write_location(writer: &mut impl fmt::Write, diagnostic: &Diagnostic) -> fmt::Result {
    write_location_with_escaping(writer, diagnostic, false)
}

#[cold]
#[inline(never)]
fn write_location_with_escaping(
    writer: &mut impl fmt::Write,
    diagnostic: &Diagnostic,
    escape_controls: bool,
) -> fmt::Result {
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
        let path = location.path.to_string_lossy();
        match &location.package {
            Some(package) => {
                writer.write_str("\n    in package `")?;
                if escape_controls {
                    write_control_escaped_text(writer, package)?;
                } else {
                    writer.write_str(package)?;
                }
                writer.write_str("`, ")?;
            }
            None => writer.write_str("\n    at ")?,
        }
        let (prefix, remainder) = diagnostic_path_parts(&path);
        if escape_controls {
            write_control_escaped_text(writer, prefix)?;
            write_control_escaped_text(writer, remainder)?;
            write!(writer, ":{}:{}", location.line, location.column)?;
        } else {
            write_path_position(writer, (prefix, remainder), location.line, location.column)?;
        }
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
    fn located_messages_and_resolved_locations_share_path_display() {
        let position = source_text::SourcePosition {
            line: 12,
            column: 3,
        };
        for (path_text, expected) in [
            (r"\\?\UNC\server\share\α.omg", r"\\server\share\α.omg"),
            (r"\\?\UNC\", r"\\"),
            (r"\\?\UNC", "UNC"),
            (r"\\?\C:\main.omg", r"C:\main.omg"),
            (r"\\?", r"\\?"),
            ("", ""),
        ] {
            let path = Path::new(path_text);
            assert_eq!(display_diagnostic_path(path), expected);
            assert_eq!(
                located_message(path, position, "failure"),
                format!("{expected}:12:3: failure")
            );
            let mut diagnostic = Diagnostic::error("failure");
            diagnostic.resolved_location = Some(crate::ResolvedSourceLocation {
                package: None,
                path: path.into(),
                line: 12,
                column: 3,
            });
            assert_eq!(
                render(&[diagnostic]),
                format!("error: failure\n    at {expected}:12:3")
            );
        }
    }

    #[cfg(unix)]
    #[test]
    fn network_paths_keep_lossy_text_and_leading_separators() {
        use std::ffi::OsStr;
        use std::os::unix::ffi::OsStrExt;

        let path = Path::new(OsStr::from_bytes(b"\\\\?\\UNC\\server\\\xff.omg"));
        assert_eq!(display_diagnostic_path(path), r"\\server\�.omg");
        let position = source_text::SourcePosition { line: 1, column: 1 };
        assert_eq!(
            located_message(path, position, "failure"),
            r"\\server\�.omg:1:1: failure"
        );
    }

    #[test]
    fn bounded_diagnostic_escapes_control_bytes_and_truncates_over_limit() {
        let escaped = Diagnostic::warning("line1\nline2\t\"\\");
        let mut rendered = String::new();
        write_one_diagnostic(&mut rendered, &escaped).unwrap();
        assert_eq!(rendered, "\n  warning: line1\\nline2\\t\\\"\\\\");

        let split_scalar = Diagnostic::error(format!("{}é", "a".repeat(MAXIMUM_MESSAGE_BYTES - 1)));
        rendered.clear();
        write_one_diagnostic(&mut rendered, &split_scalar).unwrap();
        assert!(rendered.ends_with("\\xc3 [truncated; 1 message bytes omitted]"));

        let long_message = "a".repeat(MAXIMUM_MESSAGE_BYTES + 7);
        let long_diagnostic = Diagnostic::error(long_message);
        let mut bounded = String::new();
        write_one_diagnostic(&mut bounded, &long_diagnostic).unwrap();
        assert!(bounded.ends_with(" [truncated; 7 message bytes omitted]"));

        let mut full = String::new();
        write_full_diagnostic(&mut full, &long_diagnostic).unwrap();
        assert_eq!(full.len(), "\n  error: ".len() + MAXIMUM_MESSAGE_BYTES + 7);
    }

    #[test]
    fn bounded_diagnostic_escapes_control_characters_in_package_and_path_locations() {
        let mut injected = Diagnostic::error("bad input");
        injected.resolved_location = Some(crate::ResolvedSourceLocation {
            package: Some("pkg\x1b[31m\nfake".into()),
            path: r"\\?\C:\dir\α\x\r\u{9b}main.omg"
                .replace(r"\r", "\r")
                .replace(r"\u{9b}", "\u{9b}")
                .into(),
            line: 4,
            column: 9,
        });
        let mut rendered = String::new();
        write_one_diagnostic(&mut rendered, &injected).unwrap();
        assert_eq!(
            rendered,
            "\n  error: bad input\n    in package `pkg\\x1b[31m\\nfake`, C:\\dir\\α\\x\\r\\u{9b}main.omg:4:9"
        );
    }
}
