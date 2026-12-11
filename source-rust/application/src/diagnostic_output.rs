//! Group command-line failures by cause, with detail selected for this invocation.
use diagnostics::{Diagnostic, write_full_diagnostic, write_one_diagnostic};
use std::fmt;

#[derive(Clone, Copy)]
pub(crate) struct DiagnosticOutput {
    pub verbose: bool,
}

impl DiagnosticOutput {
    fn write(self, formatter: &mut fmt::Formatter<'_>, diagnostics: &[Diagnostic]) -> fmt::Result {
        write_grouped_diagnostics(formatter, diagnostics, self.verbose)
    }

    pub fn diagnostics<'a>(self, rows: &'a [Diagnostic]) -> impl fmt::Display + 'a {
        fmt::from_fn(move |formatter| self.write(formatter, rows))
    }

    /// Registered tests and run errors keep their reported order.
    pub fn ordered<'a>(self, rows: &'a [Diagnostic]) -> impl fmt::Display + 'a {
        fmt::from_fn(move |f| rows.iter().try_for_each(|row| self.write_row(f, row)))
    }

    fn write_row(self, formatter: &mut impl fmt::Write, row: &Diagnostic) -> fmt::Result {
        if self.verbose {
            write_full_diagnostic(formatter, row)
        } else {
            write_one_diagnostic(formatter, row)
        }
    }

    pub fn package_error(
        self,
        error: &package_manager::PackageCommandError,
    ) -> impl fmt::Display + '_ {
        fmt::from_fn(move |formatter| {
            error.fmt_with_diagnostics(formatter, &|f, rows| self.write(f, rows))
        })
    }
}

fn write_grouped_diagnostics(
    formatter: &mut impl fmt::Write,
    diagnostics: &[Diagnostic],
    every: bool,
) -> fmt::Result {
    let output = DiagnosticOutput { verbose: every };
    // The build returns one verdict per test. Two tests with the same outcome
    // are separate results, even when the user requests a concise report.
    // A single diagnostic (or empty slice) needs no grouping or cause scratch.
    if diagnostics.len() <= 1
        || diagnostics.iter().all(|row| {
            row.build_context == Some(diagnostics::BuildDiagnosticContext::RunningRegisteredTests)
        })
    {
        return diagnostics
            .iter()
            .try_for_each(|row| output.write_row(formatter, row));
    }
    // Few causes, many diagnostics: a linear search over the causes seen so
    // far keeps one small vector instead of a map, reusing one scratch buffer
    // so duplicate diagnostics allocate nothing.
    let mut causes: Vec<((_, _, String), Vec<usize>)> = Vec::new();
    let mut cause_buf = String::new();
    for (position, diagnostic) in diagnostics.iter().enumerate() {
        write_cause_of(&diagnostic.message, &mut cause_buf);
        let key = (
            diagnostic.stage,
            diagnostic.build_context,
            cause_buf.as_str(),
        );
        match causes
            .iter_mut()
            .find(|((stage, context, text), _)| (*stage, *context, text.as_str()) == key)
        {
            Some((_, members)) => members.push(position),
            None => causes.push((
                (
                    diagnostic.stage,
                    diagnostic.build_context,
                    cause_buf.clone(),
                ),
                vec![position],
            )),
        }
    }
    causes.sort_by_key(|(_, members)| std::cmp::Reverse(members.len()));
    for (_, members) in &causes {
        let shown = if every { members.len() } else { 1 };
        for &position in &members[..shown] {
            output.write_row(formatter, &diagnostics[position])?;
        }
        if !every && members.len() > 1 {
            write!(
                formatter,
                "\n    and {} more with this cause; --verbose lists every one",
                members.len() - 1
            )?;
        }
    }
    Ok(())
}

/// What groups diagnostics of one cause: the message up to the "while
/// reading ..." chain that says where the reader was or the "; ..." advice
/// after it, without its quoted names or numbers. It only orders and counts
/// the report; nothing decides on it.
fn write_cause_of(message: &str, cause: &mut String) {
    cause.clear();
    let end = [" while reading ", "; "]
        .iter()
        .filter_map(|marker| message.find(marker))
        .min()
        .unwrap_or(message.len());
    let message = &message[..end];
    cause.reserve(message.len());
    let mut quoted = false;
    let mut digits = false;
    for character in message.chars() {
        if character == '`' {
            if !quoted {
                cause.push('`');
            }
            quoted = !quoted;
            digits = false;
            continue;
        }
        if quoted {
            continue;
        }
        if character.is_ascii_digit() {
            if !digits {
                cause.push('#');
            }
            digits = true;
            continue;
        }
        digits = false;
        cause.push(character);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn grouped(diagnostics: &[Diagnostic], every: bool) -> String {
        let mut text = String::new();
        write_grouped_diagnostics(&mut text, diagnostics, every)
            .expect("a String target accepts every render");
        text
    }

    /// Three machines refused for one reason and one for another: by default
    /// each cause shows its first diagnostic and a count, the largest cause
    /// first; nothing is dropped. The chain and the advice after `; ` do not
    /// split a cause.
    #[test]
    fn each_cause_prints_once_with_how_many_share_it() {
        let diagnostics = [
            Diagnostic::error("target selection 12 while reading the signature of `B`"),
            Diagnostic::error("cannot own a machine `A::one` while reading the body of `A`"),
            Diagnostic::error("cannot own a machine `C::two`; the checker does not support it"),
            Diagnostic::error("cannot own a machine `D::three`"),
        ];
        assert_eq!(
            grouped(&diagnostics, false),
            "\n  error: cannot own a machine `A::one` while reading the body of `A`\
             \n    and 2 more with this cause; --verbose lists every one\
             \n  error: target selection 12 while reading the signature of `B`"
        );
    }

    /// With every diagnostic asked for, all four print, grouped by cause.
    #[test]
    fn every_diagnostic_prints_grouped_by_cause() {
        let diagnostics = [
            Diagnostic::error("cannot own a machine `A::one`"),
            Diagnostic::error("target selection"),
            Diagnostic::error("cannot own a machine `C::two`"),
        ];
        assert_eq!(
            grouped(&diagnostics, true),
            "\n  error: cannot own a machine `A::one`\
             \n  error: cannot own a machine `C::two`\
             \n  error: target selection"
        );
    }

    #[test]
    fn verbose_prints_the_end_of_a_long_diagnostic_and_escapes_it() {
        let rows = [Diagnostic::error(format!(
            "{}\nlast value",
            "x".repeat(5000)
        ))];
        let concise = grouped(&rows, false);
        assert!(concise.contains("message bytes omitted"));
        assert!(!concise.contains("last value"));
        let full = grouped(&rows, true);
        assert!(full.ends_with(r"\nlast value"));
        assert_eq!(full.matches('\n').count(), 1);
    }

    /// A message cannot forge a line of its own: a newline in it is escaped
    /// however many diagnostics are listed.
    #[test]
    fn a_message_cannot_add_a_line_of_its_own() {
        let text = grouped(&[Diagnostic::error("bad\n  error: forged")], true);
        assert_eq!(text.matches('\n').count(), 1, "{text}");
    }
}
