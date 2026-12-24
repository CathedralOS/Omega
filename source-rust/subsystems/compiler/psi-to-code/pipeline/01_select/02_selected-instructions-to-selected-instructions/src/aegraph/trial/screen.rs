// Support module for `aegraph::trial`: ranks byte-saving aegraph outcomes into
// an order-independent 3-site shortlist (`GraphScreen`) for follow-up probes.
use super::{Arc, Architecture, Mutex, SelectedInstruction, Trial, byte_cost};
use crate::aegraph::SelectedInstructionKind;
use std::cmp::Reverse;

#[derive(Debug, Clone)]
struct Candidate {
    key: Arc<str>,    // 5-part site coordinate (`machine.block.start.len.digest`).
    width: usize,     // Instruction count of the input region.
    input_bytes: u64, // Encoded byte cost of the input region before rewriting.
    saving: u64,      // Strict positive byte reduction (`before - after`).
    copies: usize,    // `CopyI64` count remaining in the rewritten output.
}

#[derive(Debug, Default)]
pub(super) struct Screen {
    pub(super) chains: super::chain::Chains, // Equal-byte chain candidates collected during `chain-screen`.
    eligible: usize,                         // Total strictly byte-saving observations seen.
    widest: Option<Candidate>, // Best by `(width desc, input_bytes desc, saving asc, key asc)`.
    copies: Vec<Candidate>, // Top 3 copy-reducing candidates; 3rd is a spare in case `widest` collides with slot 0.
    diversify: bool, // When true, reserve a slot for a candidate that preserves its leading `MaterializeI64`.
    literal: Option<Candidate>, // Best copy-reducing candidate with an unchanged leading `MaterializeI64`.
}

impl Screen {
    fn consider(&mut self, candidate: Candidate, original_copies: usize, leading_literal: bool) {
        self.eligible += 1;
        let width_order =
            |row: &Candidate| (Reverse(row.width), Reverse(row.input_bytes), row.saving);
        if self.widest.as_ref().is_none_or(|current| {
            (width_order(&candidate), &candidate.key) < (width_order(current), &current.key)
        }) {
            self.widest = Some(candidate.clone());
        }
        if candidate.copies > 0 && candidate.copies < original_copies {
            if self.diversify && leading_literal {
                // Machine numbers are decimal strings in keys. Break equal
                // scores by numeric ID before the full key, independent of
                // the number of digits and worker completion order.
                let machine_id = |row: &Candidate| {
                    row.key
                        .split_once('.')
                        .and_then(|(machine, _)| machine.parse::<u64>().ok())
                };
                let cand_rank = (
                    Reverse(candidate.copies),
                    candidate.saving,
                    machine_id(&candidate),
                    candidate.key.as_ref(),
                );
                if self.literal.as_ref().is_none_or(|prior| {
                    cand_rank
                        < (
                            Reverse(prior.copies),
                            prior.saving,
                            machine_id(prior),
                            prior.key.as_ref(),
                        )
                }) {
                    self.literal = Some(candidate.clone());
                }
            }
            fn copy_key(row: &Candidate) -> (Reverse<usize>, u64, &str) {
                (Reverse(row.copies), row.saving, row.key.as_ref())
            }
            if self.copies.len() < 3 || copy_key(&candidate) < copy_key(&self.copies[2]) {
                self.copies.push(candidate);
                self.copies
                    .sort_unstable_by(|left, right| copy_key(left).cmp(&copy_key(right)));
                // The widest may take a copy slot. Keep one spare.
                self.copies.truncate(3);
            }
        }
    }

    fn keys(&self) -> Vec<String> {
        let mut keys = Vec::new();
        let mut copies = self
            .copies
            .iter()
            .filter(|row| self.widest.as_ref().is_none_or(|wide| row.key != wide.key));
        let best = copies.next();
        for candidate in self
            .widest
            .iter()
            .chain(best)
            .chain(&self.literal)
            .chain(copies)
        {
            if !keys
                .iter()
                .any(|existing: &String| existing.as_str() == candidate.key.as_ref())
            {
                keys.push(candidate.key.as_ref().to_owned());
                if keys.len() == 3 {
                    break;
                }
            }
        }
        keys
    }
}

fn same_leading_literal(
    input: Option<SelectedInstructionKind>,
    output: Option<SelectedInstructionKind>,
) -> bool {
    matches!((input, output), (
        Some(SelectedInstructionKind::MaterializeI64 { value: before }),
        Some(SelectedInstructionKind::MaterializeI64 { value: after }),
    ) if before == after)
}

fn copies(rows: &[SelectedInstruction]) -> usize {
    rows.iter()
        .filter(|row| matches!(row.kind, SelectedInstructionKind::CopyI64))
        .count()
}

pub(super) fn observe(
    key: &str,
    arch: Architecture,
    input: &[SelectedInstruction],
    output: &[SelectedInstruction],
) {
    let Some(before) = byte_cost::sequence_bytes(arch, input) else {
        return;
    };
    let Some(after) = byte_cost::sequence_bytes(arch, output) else {
        return;
    };
    if before > after
        && let Some(trial) = worker_budget::experiment::<Trial>()
        && let Some(screen) = &trial.screen
        && let Ok(mut screen) = screen.lock()
    {
        screen.consider(
            Candidate {
                key: Arc::from(key),
                width: input.len(),
                input_bytes: before,
                saving: before - after,
                copies: copies(output),
            },
            copies(input),
            same_leading_literal(
                input.first().map(|row| row.kind),
                output.first().map(|row| row.kind),
            ),
        );
    }
}

/// Collect one shortlist in the current worker pool, independent of visit order.
pub struct GraphScreen {
    screen: Arc<Mutex<Screen>>,
    _scope: worker_budget::Experiment,
    capture: Option<Arc<Mutex<super::GraphReuse>>>,
}

impl GraphScreen {
    pub fn attach<T: std::any::Any + Send + Sync>(&self, state: Arc<T>) -> Option<()> {
        self._scope.attach(state)
    }

    pub fn begin() -> Option<Self> {
        Self::begin_with_capture(false)
    }

    pub fn begin_with_capture(enabled: bool) -> Option<Self> {
        Self::start(enabled, false, false)
    }

    pub fn begin_literal() -> Option<Self> {
        Self::start(true, true, false)
    }

    pub fn begin_chains() -> Option<Self> {
        Self::start(true, true, true)
    }

    pub fn chain_keys(&self) -> Option<Vec<String>> {
        Some(self.screen.lock().ok()?.chains.keys())
    }

    /// Empty when the second pass would duplicate the first shortlist.
    pub fn extended_chain_keys(&self) -> Option<Vec<String>> {
        Some(self.screen.lock().ok()?.chains.extended())
    }

    fn start(enabled: bool, diversify: bool, chains: bool) -> Option<Self> {
        let capture = enabled.then(|| Arc::new(Mutex::new(super::GraphReuse::default())));
        let screen = Arc::new(Mutex::new(Screen {
            diversify,
            ..Screen::default()
        }));
        let mut trial = Trial::parse("observe")?;
        trial.capture = capture.clone();
        trial.mode = if chains { "chain-screen" } else { "screen" };
        trial.screen = Some(screen.clone());
        let scope = worker_budget::begin_experiment(Arc::new(trial))?;
        Some(Self {
            screen,
            _scope: scope,
            capture,
        })
    }

    pub fn finish(self) -> Option<Vec<String>> {
        self.finish_with_reuse().map(|(keys, _)| keys)
    }

    pub fn finish_with_reuse(self) -> Option<(Vec<String>, Option<super::GraphReuse>)> {
        let screen = self.screen.lock().ok()?;
        let keys = screen.keys();
        eprintln!("frontier screen eligible={} keys={keys:?}", screen.eligible);
        let reuse = match self.capture {
            Some(capture) => Some(std::mem::take(&mut *capture.lock().ok()?)),
            None => None,
        };
        Some((keys, reuse))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn equal_width_prefers_more_input_bytes_before_smaller_savings() {
        let mut screen = Screen::default();
        for (key, input_bytes, saving) in [("small", 42, 10), ("large", 46, 14), ("other", 39, 15)]
        {
            screen.consider(
                Candidate {
                    key: key.into(),
                    width: 10,
                    input_bytes,
                    saving,
                    copies: 0,
                },
                0,
                false,
            );
        }
        assert_eq!(screen.keys(), ["large"]);
    }

    #[test]
    fn shortlist_is_bounded_distinct_and_independent_of_order() {
        let rows = [
            ("wide", 12, 6, 1),
            ("tie", 12, 7, 1),
            ("other", 7, 2, 5),
            ("best", 8, 1, 5),
            ("also", 6, 2, 5),
            ("unchanged", 10, 2, 8),
        ];
        for offset in 0..rows.len() {
            let mut screen = Screen::default();
            assert!(screen.keys().is_empty());
            for &(key, width, saving, copies) in rows.iter().cycle().skip(offset).take(rows.len()) {
                screen.consider(
                    Candidate {
                        key: key.into(),
                        width,
                        input_bytes: 48,
                        saving,
                        copies,
                    },
                    8,
                    false,
                );
            }
            assert_eq!(screen.keys(), ["wide", "best", "also"]);
        }
    }

    #[test]
    fn literal_must_remain_first_with_the_same_value() {
        let literal = |value| {
            Some(SelectedInstructionKind::MaterializeI64 {
                value: semantic_vocabulary::IntegerValue::Unsigned(value),
            })
        };
        assert!(same_leading_literal(literal(0), literal(0)));
        assert!(!same_leading_literal(literal(0), literal(1)));
        assert!(!same_leading_literal(
            literal(7),
            Some(SelectedInstructionKind::CopyI64)
        ));
        assert!(!same_leading_literal(None, None));
    }

    #[test]
    fn literal_slot_is_distinct_and_independent_of_arrival_order() {
        let rows = [
            ("1.wide", 14, 0, false),
            ("2.copies", 12, 9, false),
            ("3.next", 10, 7, false),
            ("10.literal", 6, 4, true),
            ("9.literal", 6, 4, true),
        ];
        for offset in 0..rows.len() {
            let mut screen = Screen {
                diversify: true,
                ..Screen::default()
            };
            for &(key, width, copies, literal) in rows.iter().cycle().skip(offset).take(rows.len())
            {
                screen.consider(
                    Candidate {
                        key: key.into(),
                        width,
                        input_bytes: 48,
                        saving: 4,
                        copies,
                    },
                    10,
                    literal,
                );
            }
            assert_eq!(screen.keys(), ["1.wide", "2.copies", "9.literal"]);
            screen.literal = screen.copies.first().cloned();
            assert_eq!(screen.keys(), ["1.wide", "2.copies", "3.next"]);
        }
    }

    #[test]
    fn overlapping_winner_leaves_two_copy_slots() {
        let mut screen = Screen::default();
        for copies in 0..=4 {
            screen.consider(
                Candidate {
                    key: Arc::from(copies.to_string()),
                    width: copies + 2,
                    input_bytes: 24,
                    saving: 4,
                    copies,
                },
                5,
                false,
            );
        }
        assert_eq!(screen.keys(), ["4", "3", "2"]);
    }
}
