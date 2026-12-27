// Command-line diagnostic formatter that groups failures by normalized cause.
//
// When a compilation produces multiple diagnostics, we normalize each message
// into a cause key (`write_cause_of` strips `" while reading ..."` chains,
// `"; ..."` advice suffixes, backtick-quoted identifiers, and digit runs) and
// group primary diagnostics sharing `(severity, stage, build_context, cause)`.
// Each primary carries its following source notes. Groups are sorted
// by descending count so the largest root cause prints first. Under default
// output each group prints only its first diagnostic plus an `"and N more with
// this cause"` trailer; under `--verbose` every member prints in full using a
// single flat `next_member` intrusive link table (avoiding per-group `Vec`
// allocations).
//
// Up to `CAUSE_INLINE_LIMIT` (8) distinct causes are scanned linearly with
// zero hash-table allocation; past that threshold we promote to a power-of-two
// open-addressed `u32` slot table (`EMPTY_CAUSE_SLOT` sentinel) with FNV-1a
// hashing. Single diagnostics and `RunningRegisteredTests` batches bypass
// grouping so each test verdict stays distinct and ordered.
use diagnostics::{Diagnostic, DiagnosticSeverity, write_full_diagnostic, write_one_diagnostic};
use std::fmt;

#[derive(Clone, Copy)]
pub(crate) struct DiagnosticOutput {
    pub verbose: bool, // True prints full diagnostics and every grouped member; false shortens and summarizes repeats.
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
        fmt::from_fn(move |formatter| {
            rows.iter()
                .try_for_each(|row| self.write_row(formatter, row))
        })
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
            error.fmt_with_diagnostics(formatter, &|nested_formatter, rows| {
                self.write(nested_formatter, rows)
            })
        })
    }
}

const CAUSE_INLINE_LIMIT: usize = 8;
const EMPTY_CAUSE_SLOT: u32 = u32::MAX;
const END_OF_CHAIN: u32 = u32::MAX;

struct CauseGroup {
    stage: Option<diagnostics::DiagnosticStage>,
    build_context: Option<diagnostics::BuildDiagnosticContext>,
    cause_hash: u64, // FNV-1a hash of `(stage, build_context, cause)` for fast pre-check and slot probing.
    cause: String,   // Normalized message key from `write_cause_of`.
    first_position: usize, // Index in the input `diagnostics` slice; also head of the `next_member` chain.
    last_position: usize,  // Tail of the `next_member` chain when `--verbose` is set.
    count: usize,          // Total diagnostics sharing this cause; primary descending sort key.
}

fn fnv1a_cause_hash(
    stage: Option<diagnostics::DiagnosticStage>,
    build_context: Option<diagnostics::BuildDiagnosticContext>,
    cause: &str,
) -> u64 {
    let mut hash = 0xcbf29ce484222325u64;
    let stage_byte = stage.map_or(0xffu8, |value| value as u8);
    hash ^= u64::from(stage_byte);
    hash = hash.wrapping_mul(0x100000001b3);
    let context_byte = build_context.map_or(0xffu8, |value| value as u8);
    hash ^= u64::from(context_byte);
    hash = hash.wrapping_mul(0x100000001b3);
    for &byte in cause.as_bytes() {
        hash ^= u64::from(byte);
        hash = hash.wrapping_mul(0x100000001b3);
    }
    hash
}

fn rehash_cause_slots(causes: &[CauseGroup], slots: &mut Vec<u32>) {
    let slot_count = (causes.len() * 2).next_power_of_two().max(16);
    slots.clear();
    slots.resize(slot_count, EMPTY_CAUSE_SLOT);
    let mask = slot_count - 1;
    for (cause_index, group) in causes.iter().enumerate() {
        let mut slot = (group.cause_hash as usize) & mask;
        while slots[slot] != EMPTY_CAUSE_SLOT {
            slot = (slot + 1) & mask;
        }
        slots[slot] = u32::try_from(cause_index).expect("diagnostic cause count exceeds u32");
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
    // Keep few causes inline with zero bucket allocation, promote to a flat u32
    // open-addressed index past CAUSE_INLINE_LIMIT, and avoid per-cause Vec
    // allocations via a single intrusive link table only when `--verbose` is set.
    let mut causes: Vec<CauseGroup> = Vec::new();
    let mut cause_slots: Vec<u32> = Vec::new();
    let mut next_member: Vec<u32> = if every {
        vec![END_OF_CHAIN; diagnostics.len()]
    } else {
        Vec::new()
    };
    let mut cause_buffer = String::new();
    for (position, diagnostic) in diagnostics.iter().enumerate() {
        // Notes describe the preceding diagnostic, even when two declarations
        // have identical note text. Keep a leading note if the input starts with one.
        if position != 0 && diagnostic.severity == DiagnosticSeverity::Note {
            continue;
        }
        write_cause_of(&diagnostic.message, &mut cause_buffer);
        let cause_hash = fnv1a_cause_hash(
            diagnostic.stage,
            diagnostic.build_context,
            cause_buffer.as_str(),
        );
        let same_cause = |group: &CauseGroup| {
            group.cause_hash == cause_hash
                && diagnostics[group.first_position].severity == diagnostic.severity
                && group.stage == diagnostic.stage
                && group.build_context == diagnostic.build_context
                && group.cause == cause_buffer
        };
        let existing_index = if cause_slots.is_empty() {
            causes.iter().position(same_cause)
        } else {
            let mask = cause_slots.len() - 1;
            let mut slot = (cause_hash as usize) & mask;
            loop {
                let stored_group_index = cause_slots[slot];
                if stored_group_index == EMPTY_CAUSE_SLOT {
                    break None;
                }
                let group_index = stored_group_index as usize;
                if same_cause(&causes[group_index]) {
                    break Some(group_index);
                }
                slot = (slot + 1) & mask;
            }
        };
        if let Some(group_index) = existing_index {
            let group = &mut causes[group_index];
            if every {
                next_member[group.last_position] =
                    u32::try_from(position).expect("diagnostic count exceeds u32");
                group.last_position = position;
            }
            group.count += 1;
        } else {
            let group_index = causes.len();
            causes.push(CauseGroup {
                stage: diagnostic.stage,
                build_context: diagnostic.build_context,
                cause_hash,
                cause: cause_buffer.clone(),
                first_position: position,
                last_position: position,
                count: 1,
            });
            if !cause_slots.is_empty() {
                if causes.len() * 2 > cause_slots.len() {
                    rehash_cause_slots(&causes, &mut cause_slots);
                } else {
                    let mask = cause_slots.len() - 1;
                    let mut slot = (cause_hash as usize) & mask;
                    while cause_slots[slot] != EMPTY_CAUSE_SLOT {
                        slot = (slot + 1) & mask;
                    }
                    cause_slots[slot] =
                        u32::try_from(group_index).expect("diagnostic cause count exceeds u32");
                }
            } else if causes.len() > CAUSE_INLINE_LIMIT {
                rehash_cause_slots(&causes, &mut cause_slots);
            }
        }
    }
    causes.sort_by_key(|group| std::cmp::Reverse(group.count));
    for group in &causes {
        let mut position = group.first_position;
        loop {
            output.write_row(formatter, &diagnostics[position])?;
            for note in diagnostics[position + 1..]
                .iter()
                .take_while(|row| row.severity == DiagnosticSeverity::Note)
            {
                output.write_row(formatter, note)?;
            }
            if !every || next_member[position] == END_OF_CHAIN {
                break;
            }
            position = next_member[position] as usize;
        }
        if !every && group.count > 1 {
            write!(
                formatter,
                "\n    and {} more with this cause; --verbose lists every one",
                group.count - 1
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
    fn a_warning_cannot_summarize_an_error_with_the_same_message() {
        let rows = [
            Diagnostic::warning("invalid value `first`"),
            Diagnostic::error("invalid value `second`"),
        ];
        assert_eq!(
            grouped(&rows, false),
            "\n  warning: invalid value `first`\n  error: invalid value `second`"
        );
    }

    #[test]
    fn source_notes_follow_their_error_when_causes_are_sorted_and_summarized() {
        let declaration = |line| {
            let mut note = Diagnostic::note("declared here");
            note.resolved_location = Some(diagnostics::ResolvedSourceLocation {
                package: None,
                path: "main.omg".into(),
                line,
                column: 7,
            });
            note
        };
        let rows = [
            Diagnostic::error("unknown name"),
            declaration(2),
            Diagnostic::error("unestablished storage `first`"),
            declaration(4),
            Diagnostic::note("proof required here"),
            Diagnostic::error("unestablished storage `second`"),
            declaration(8),
        ];
        let first = "\n  error: unestablished storage `first`\n  note: declared here\n    at main.omg:4:7\n  note: proof required here";
        let second =
            "\n  error: unestablished storage `second`\n  note: declared here\n    at main.omg:8:7";
        let other = "\n  error: unknown name\n  note: declared here\n    at main.omg:2:7";
        assert_eq!(
            grouped(&rows, false),
            format!("{first}\n    and 1 more with this cause; --verbose lists every one{other}")
        );
        assert_eq!(grouped(&rows, true), format!("{first}{second}{other}"));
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

    #[test]
    fn many_distinct_causes_promote_index_and_preserve_order() {
        let mut diagnostics = Vec::new();
        for index in 0..20usize {
            let letter = (b'A' + (index as u8)) as char;
            diagnostics.push(Diagnostic::error(format!(
                "cause {letter} failed on `item_{index}`"
            )));
        }
        // Add two more occurrences of cause K (index 10) and one more of cause C (index 2).
        diagnostics.push(Diagnostic::error("cause K failed on `second_k`"));
        diagnostics.push(Diagnostic::error("cause C failed on `second_c`"));
        diagnostics.push(Diagnostic::error("cause K failed on `third_k`"));

        let concise = grouped(&diagnostics, false);
        assert!(concise.starts_with(
            "\n  error: cause K failed on `item_10`\
             \n    and 2 more with this cause; --verbose lists every one\
             \n  error: cause C failed on `item_2`\
             \n    and 1 more with this cause; --verbose lists every one"
        ));

        let verbose = grouped(&diagnostics, true);
        assert!(verbose.starts_with(
            "\n  error: cause K failed on `item_10`\
             \n  error: cause K failed on `second_k`\
             \n  error: cause K failed on `third_k`\
             \n  error: cause C failed on `item_2`\
             \n  error: cause C failed on `second_c`"
        ));
        assert_eq!(verbose.matches("\n  error: ").count(), diagnostics.len());
    }
}
