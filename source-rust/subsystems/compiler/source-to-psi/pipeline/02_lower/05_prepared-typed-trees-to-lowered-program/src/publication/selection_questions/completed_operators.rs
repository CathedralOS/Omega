//! Tracking completed primitive operator answers and vacuous transition reads.

use super::SelectionCaptureError;
use crate::source_selections::AuthoredDeclarationSelectionOccurrenceId;
use crate::source_state::TypedTrees;
use crate::source_state::expression::ExpressionHandle;
use crate::source_state::statement::StatementHandle;
use symbols::SymbolHandle;

/// Answers produced while this form reads an actual primitive operation.
/// An answer belongs to the exact expression, occurrence and source owner;
/// another use of a copied expression cannot inherit it.
#[derive(Default)]
pub(crate) struct CompletedOperators {
    reads: Vec<CompletedOperatorRead>,
    /// Disjuncts this form did not read because a static type equation
    /// decides them false for its instantiation (generics.md, "Static type
    /// equality": "For an instantiation where the equation is false, that
    /// conjunction is false and its later conjuncts are not evaluated").
    /// Their operators owe no selection.
    vacuous: Vec<(SymbolHandle, ExpressionHandle)>,
    // A shared statement needs every operand that at least one body read.
    transition_reads: Vec<(SymbolHandle, StatementHandle, TransitionRead)>,
    /// Calls a generic template left open because an operand had a type
    /// parameter's type, each selected by one type alternative's read. The
    /// template's occurrence names every machine its alternatives called.
    calls: Vec<CompletedCall>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct CompletedCall {
    read: CompletedOperatorRead,
    selected: SymbolHandle,
}

impl CompletedCall {
    fn key(&self) -> ((u32, u32, u32, u32, u64), u32, u32) {
        (
            self.read.key(),
            self.selected.arena_index(),
            self.selected.generation(),
        )
    }
}

/// A known-false guard has a checked predicate and no target. After a
/// statically completed arm only another closed type predicate is read.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum TransitionRead {
    None,
    Guard,
    GuardAndTarget,
}

fn source_location<T>(owner: SymbolHandle, node: arena::Handle<T>) -> (u32, u32, u32, u32) {
    (
        owner.arena_index(),
        owner.generation(),
        node.arena_index(),
        node.generation(),
    )
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct CompletedOperatorRead {
    owner: SymbolHandle,
    expression: ExpressionHandle,
    occurrence: AuthoredDeclarationSelectionOccurrenceId,
}

impl CompletedOperatorRead {
    fn key(&self) -> (u32, u32, u32, u32, u64) {
        (
            self.owner.arena_index(),
            self.owner.generation(),
            self.expression.arena_index(),
            self.expression.generation(),
            self.occurrence.ordinal(),
        )
    }
}

impl CompletedOperators {
    pub(crate) fn record_builtin(
        &mut self,
        typed: &TypedTrees,
        owner: SymbolHandle,
        expression: ExpressionHandle,
    ) -> Result<(), SelectionCaptureError> {
        use crate::declaration_selection::AuthoredDeclarationSelectionIntrinsic as Intrinsic;
        use crate::declaration_selection::AuthoredDeclarationSelectionKind as Kind;
        use crate::declaration_selection::AuthoredDeclarationSelectionLateBinding as Binding;
        use crate::declaration_selection::AuthoredDeclarationSelectionTarget as Target;
        if !typed.expression_table.expression_is_valid(expression) {
            return Err(SelectionCaptureError::new(
                "completed operator has a stale expression".into(),
            ));
        }
        for occurrence in typed
            .expression_table
            .authored_selection_occurrences(expression)
        {
            let row = typed
                .authored_declaration_selections()
                .get(occurrence)
                .ok_or_else(|| {
                    SelectionCaptureError::new(
                        "completed operator lost its attached occurrence".into(),
                    )
                })?;
            if row.kind() != Kind::Operator {
                continue;
            }
            if !owner.is_valid() || !typed.symbols.symbols().nodes().is_valid(owner) {
                return Err(SelectionCaptureError::new(
                    "completed operator has no exact source owner".into(),
                ));
            }
            match row.target() {
                Target::LateBound(Binding::CheckedOperator)
                | Target::Intrinsic(Intrinsic::BuiltinOperator) => {
                    self.reads.push(CompletedOperatorRead {
                        owner,
                        expression,
                        occurrence,
                    });
                }
                _ => return Err(SelectionCaptureError::new(
                    "completed primitive operation conflicts with its authored operator selection"
                        .into(),
                )),
            }
        }
        Ok(())
    }

    // This is failure evidence only. Matching another coordinate never
    // authorizes the exact source occurrence queried by `contains`.
    pub(super) fn diagnostic_reads(
        &self,
        owner: SymbolHandle,
        expression: ExpressionHandle,
        occurrence: AuthoredDeclarationSelectionOccurrenceId,
    ) -> String {
        let related = self
            .reads
            .iter()
            .filter(|read| {
                read.occurrence == occurrence
                    || (read.owner == owner && read.expression == expression)
            })
            .take(4)
            .map(|read| (read.owner, read.expression, read.occurrence))
            .collect::<Vec<_>>();
        format!(
            "expected ({owner:?}, {expression:?}, {occurrence:?}); related completed reads {related:?}"
        )
    }

    /// Record a disjunct the reader skipped as vacuous. Only the reader's
    /// own static decision supplies one; capture never infers it.
    pub(crate) fn record_vacuous(&mut self, owner: SymbolHandle, expression: ExpressionHandle) {
        self.vacuous.push((owner, expression));
    }

    pub(crate) fn record_transition(
        &mut self,
        owner: SymbolHandle,
        statement: StatementHandle,
        read: TransitionRead,
    ) {
        self.transition_reads.push((owner, statement, read));
    }

    pub(super) fn transition_read(
        &self,
        owner: SymbolHandle,
        statement: StatementHandle,
    ) -> TransitionRead {
        if self.transition_reads.is_empty() {
            return TransitionRead::GuardAndTarget;
        }
        self.transition_reads
            .binary_search_by_key(
                &source_location(owner, statement),
                |&(owner, statement, _)| source_location(owner, statement),
            )
            .map_or(TransitionRead::GuardAndTarget, |position| {
                self.transition_reads[position].2
            })
    }

    pub(super) fn has_calls(&self) -> bool {
        !self.calls.is_empty()
    }

    /// Record the machine one type alternative's read selected for a call
    /// its generic template left open.
    pub(crate) fn record_call(
        &mut self,
        owner: SymbolHandle,
        expression: ExpressionHandle,
        occurrence: AuthoredDeclarationSelectionOccurrenceId,
        selected: SymbolHandle,
    ) {
        self.calls.push(CompletedCall {
            read: CompletedOperatorRead {
                owner,
                expression,
                occurrence,
            },
            selected,
        });
    }

    /// Every machine the reads selected for this exact call occurrence.
    pub(super) fn calls(
        &self,
        owner: SymbolHandle,
        expression: ExpressionHandle,
        occurrence: AuthoredDeclarationSelectionOccurrenceId,
    ) -> impl ExactSizeIterator<Item = SymbolHandle> + '_ {
        let slice: &[CompletedCall] = if self.calls.is_empty() {
            &[]
        } else {
            let read = CompletedOperatorRead {
                owner,
                expression,
                occurrence,
            };
            let key = read.key();
            let start = self.calls.partition_point(|call| call.read.key() < key);
            let tail = &self.calls[start..];
            let count = tail.iter().take_while(|call| call.read == read).count();
            &tail[..count]
        };
        slice.iter().map(|call| call.selected)
    }

    pub(crate) fn finish(&mut self) {
        if self.reads.len() > 1
            && !self
                .reads
                .windows(2)
                .all(|pair| pair[0].key() < pair[1].key())
        {
            if !self.reads.is_sorted_by_key(CompletedOperatorRead::key) {
                self.reads.sort_unstable_by_key(CompletedOperatorRead::key);
            }
            self.reads.dedup();
        }
        if self.calls.len() > 1
            && !self
                .calls
                .windows(2)
                .all(|pair| pair[0].key() < pair[1].key())
        {
            if !self.calls.is_sorted_by_key(CompletedCall::key) {
                self.calls.sort_unstable_by_key(CompletedCall::key);
            }
            self.calls.dedup();
        }
        if self.vacuous.len() > 1
            && !self.vacuous.windows(2).all(|pair| {
                source_location(pair[0].0, pair[0].1) < source_location(pair[1].0, pair[1].1)
            })
        {
            if !self
                .vacuous
                .is_sorted_by_key(|&(owner, expression)| source_location(owner, expression))
            {
                self.vacuous.sort_unstable_by_key(|&(owner, expression)| {
                    source_location(owner, expression)
                });
            }
            self.vacuous.dedup();
        }
        if self.transition_reads.is_empty() {
            return;
        }
        if self
            .transition_reads
            .iter()
            .any(|&(_, _, read)| read != TransitionRead::GuardAndTarget)
        {
            if self.transition_reads.len() > 1
                && !self.transition_reads.windows(2).all(|pair| {
                    source_location(pair[0].0, pair[0].1) < source_location(pair[1].0, pair[1].1)
                })
            {
                if !self
                    .transition_reads
                    .is_sorted_by_key(|&(owner, statement, read)| {
                        (source_location(owner, statement), std::cmp::Reverse(read))
                    })
                {
                    self.transition_reads
                        .sort_unstable_by_key(|&(owner, statement, read)| {
                            (source_location(owner, statement), std::cmp::Reverse(read))
                        });
                }
                self.transition_reads
                    .dedup_by_key(|&mut (owner, statement, _)| source_location(owner, statement));
            }
            self.transition_reads
                .retain(|&(_, _, read)| read != TransitionRead::GuardAndTarget);
        } else {
            self.transition_reads.clear();
        }
    }

    pub(super) fn is_vacuous(&self, owner: SymbolHandle, expression: ExpressionHandle) -> bool {
        if self.vacuous.is_empty() {
            return false;
        }
        self.vacuous
            .binary_search_by_key(
                &source_location(owner, expression),
                |&(owner, expression)| source_location(owner, expression),
            )
            .is_ok()
    }

    pub(super) fn contains(
        &self,
        owner: SymbolHandle,
        expression: ExpressionHandle,
        occurrence: AuthoredDeclarationSelectionOccurrenceId,
    ) -> bool {
        if self.reads.is_empty() {
            return false;
        }
        self.reads
            .binary_search_by_key(
                &CompletedOperatorRead {
                    owner,
                    expression,
                    occurrence,
                }
                .key(),
                CompletedOperatorRead::key,
            )
            .is_ok()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::declaration_selection::{
        AuthoredDeclarationSelectionExposure, AuthoredDeclarationSelectionKind,
        AuthoredDeclarationSelectionLateBinding,
    };
    use crate::source_selections::AuthoredDeclarationSelections;

    fn sym(index: u32) -> SymbolHandle {
        SymbolHandle::from_parts(index, 1)
    }

    fn expr(index: u32) -> ExpressionHandle {
        ExpressionHandle::from_parts(index, 1)
    }

    fn stmt(index: u32) -> StatementHandle {
        StatementHandle::from_parts(index, 1)
    }

    fn mint_occ(
        ledger: &mut AuthoredDeclarationSelections,
    ) -> AuthoredDeclarationSelectionOccurrenceId {
        ledger
            .record_late_bound(
                source_text::SourceSpan::default(),
                AuthoredDeclarationSelectionExposure::PrivateImplementation,
                AuthoredDeclarationSelectionKind::Call,
                AuthoredDeclarationSelectionLateBinding::CheckedCall,
            )
            .expect("mint occurrence")
    }

    #[test]
    fn binary_search_calls_and_transition_compaction_keep_exact_sets() {
        let mut ledger = AuthoredDeclarationSelections::default();
        let occ_a = mint_occ(&mut ledger);
        let occ_b = mint_occ(&mut ledger);
        let occ_c = mint_occ(&mut ledger);

        let mut ops = CompletedOperators::default();
        assert!(!ops.has_calls());
        assert_eq!(ops.calls(sym(1), expr(2), occ_a).len(), 0);
        assert_eq!(
            ops.transition_read(sym(1), stmt(1)),
            TransitionRead::GuardAndTarget
        );

        ops.record_call(sym(2), expr(9), occ_a, sym(50));
        ops.record_call(sym(1), expr(4), occ_b, sym(20));
        ops.record_call(sym(1), expr(4), occ_b, sym(10));
        ops.record_call(sym(1), expr(4), occ_b, sym(20));
        ops.record_call(sym(1), expr(4), occ_c, sym(30));

        ops.record_vacuous(sym(2), expr(5));
        ops.record_vacuous(sym(1), expr(2));
        ops.record_vacuous(sym(2), expr(5));

        ops.record_transition(sym(1), stmt(10), TransitionRead::None);
        ops.record_transition(sym(1), stmt(10), TransitionRead::Guard);
        ops.record_transition(sym(1), stmt(20), TransitionRead::None);
        ops.record_transition(sym(1), stmt(20), TransitionRead::GuardAndTarget);
        ops.record_transition(sym(2), stmt(5), TransitionRead::None);

        ops.finish();

        assert!(ops.has_calls());
        let selected: Vec<_> = ops.calls(sym(1), expr(4), occ_b).collect();
        assert_eq!(selected, vec![sym(10), sym(20)]);
        assert_eq!(ops.calls(sym(9), expr(1), occ_a).len(), 0);
        assert!(ops.is_vacuous(sym(2), expr(5)));
        assert!(!ops.is_vacuous(sym(2), expr(6)));
        assert_eq!(ops.transition_read(sym(1), stmt(10)), TransitionRead::Guard);
        assert_eq!(
            ops.transition_read(sym(1), stmt(20)),
            TransitionRead::GuardAndTarget
        );
        assert_eq!(ops.transition_read(sym(2), stmt(5)), TransitionRead::None);
    }
}
