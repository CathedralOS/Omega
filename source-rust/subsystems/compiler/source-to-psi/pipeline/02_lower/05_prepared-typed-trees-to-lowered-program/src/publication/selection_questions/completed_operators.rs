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
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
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
        self.transition_reads
            .binary_search_by_key(
                &source_location(owner, statement),
                |&(owner, statement, _)| source_location(owner, statement),
            )
            .map_or(TransitionRead::GuardAndTarget, |position| {
                self.transition_reads[position].2
            })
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
    ) -> Vec<SymbolHandle> {
        let read = CompletedOperatorRead {
            owner,
            expression,
            occurrence,
        };
        self.calls
            .iter()
            .filter(|call| call.read == read)
            .map(|call| call.selected)
            .collect()
    }

    pub(crate) fn finish(&mut self) {
        self.reads.sort_unstable_by_key(CompletedOperatorRead::key);
        self.reads.dedup();
        self.calls.sort_unstable_by_key(CompletedCall::key);
        self.calls.dedup();
        self.vacuous
            .sort_unstable_by_key(|&(owner, expression)| source_location(owner, expression));
        self.vacuous.dedup();
        if self
            .transition_reads
            .iter()
            .any(|&(_, _, read)| read != TransitionRead::GuardAndTarget)
        {
            self.transition_reads
                .sort_unstable_by_key(|&(owner, statement, read)| {
                    (source_location(owner, statement), std::cmp::Reverse(read))
                });
            self.transition_reads
                .dedup_by_key(|&mut (owner, statement, _)| source_location(owner, statement));
            self.transition_reads
                .retain(|&(_, _, read)| read != TransitionRead::GuardAndTarget);
        } else {
            self.transition_reads.clear();
        }
    }

    pub(super) fn is_vacuous(&self, owner: SymbolHandle, expression: ExpressionHandle) -> bool {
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
