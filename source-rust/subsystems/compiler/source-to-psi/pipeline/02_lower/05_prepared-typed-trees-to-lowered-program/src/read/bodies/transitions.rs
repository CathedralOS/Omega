use crate::publication::identity as foreign;
use crate::read::refuse_at;
/*
The transition family of the reader: an arm's guard and value pattern, its
target (a value, a terminal call or Unit) and the crash exit; and dispatch
over a sum, which stage 01 writes as one guarded transition per case arm.
*/

use crate::body::Qualification;
use crate::source_state::expression::{ExpressionHandle, TableDestructurePattern};
use crate::source_state::statement::{
    StatementHandle, StatementNode, TableTransition, TransitionExit, TransitionGuardNode,
    TransitionPattern, TransitionTargetNode,
};
use semantic_vocabulary::{MachineId, ScalarType};
use terminal_check_tables::Checked;

use crate::body::{CaseSelector, Expression, ExpressionKind, Statement, Target, ValueType};
use crate::read::authority::Access;
use crate::read::dispatch::case_test_of;
use crate::read::expressions::same_computation;
use crate::read::{Program, Slot, crash_cause};
use crate::{SourceOrigin, Unserved};

impl Program<'_> {
    /// One transition arm: its guard, read once, and its target. A guard of
    /// `None` is an unconditional arm.
    pub(in crate::read) fn transition(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        statement: StatementHandle,
        result: Option<ValueType>,
    ) -> Checked<(Option<Expression>, Target)> {
        let StatementNode::Transition(transition) = self.typed.statement_table.statement(statement)
        else {
            return Err(foreign(
                id,
                "occurrence does not name a transition statement",
            ));
        };
        if transition.continuation.is_valid() {
            return Err(foreign(id, "transition continuation"));
        }
        if !transition.proof_selectors.is_empty() {
            return Err(refuse_at(id, Unserved::Transition("proof selectors")));
        }
        let patterns = self
            .typed
            .statement_table
            .transition_patterns(transition.patterns);
        let guard = self.transition_predicate(id, slots, transition)?;
        // A `crash Cause;` statement, or an arm `-> crash Cause`,
        // is a transition whose exit is the crash and whose target
        // is the terminal node stage 01 gives it.
        let target = match transition.exit {
            TransitionExit::Ordinary => self.target(id, slots, statement, result)?,
            TransitionExit::Crash(cause) => {
                self.crash_target(id, transition.target)?;
                Target::Crash(crash_cause(cause))
            }
        };
        // How a warning about this arm names it: the value it tests, which
        // stage 03 states as `subject == value`, or `_` for the arm that
        // takes what the arms before it did not.
        let label = match (&guard, patterns) {
            (None, []) => Some("the `_` arm of a transition"),
            (Some(guard), [_]) => match &guard.kind {
                ExpressionKind::Strict {
                    operation: crate::body::Strict::Equal,
                    right,
                    ..
                } => match right.kind {
                    ExpressionKind::Boolean(true) => Some("the `true` arm of a transition"),
                    ExpressionKind::Boolean(false) => Some("the `false` arm of a transition"),
                    _ => None,
                },
                _ => None,
            },
            _ => None,
        };
        if let (Some(label), Some(names)) = (label, self.machine_names_mut(id)) {
            names.push_arm(transition.source_span, label);
        }
        Ok((guard, target))
    }

    /// Read only the predicate, including its independently copied pattern
    /// condition. Static branch pruning still owes both exact source receipts;
    /// it must not read or execute the branch's target merely to obtain them.
    pub(in crate::read) fn transition_predicate(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        transition: &TableTransition,
    ) -> Checked<Option<Expression>> {
        let patterns = self
            .typed
            .statement_table
            .transition_patterns(transition.patterns);
        let boolean = Some(ValueType::plain(ScalarType::Boolean));
        let source = SourceOrigin::of(transition.source_span);
        let guard = match transition.guard {
            TransitionGuardNode::Always => None,
            TransitionGuardNode::When(guard) => Some(self.expression(id, slots, guard, boolean)?),
        };
        let condition = if patterns.is_empty() {
            guard
        } else {
            // A row is the left-to-right conjunction of its component tests.
            // The optional authored guard runs once after all components match.
            let mut tests = Vec::with_capacity(patterns.len());
            for pattern in patterns {
                tests.push(self.pattern_test(id, slots, pattern, source)?);
            }
            if let Some(guard) = guard {
                let row = if transition.has_row_guard {
                    let ExpressionKind::ShortCircuit {
                        conjunction: true,
                        left,
                        ..
                    } = &guard.kind
                    else {
                        return Err(foreign(id, "missing pattern tests before row guard"));
                    };
                    left.as_ref()
                } else {
                    &guard
                };
                if !row_matches(row, &tests) {
                    return Err(foreign(id, "guard and pattern condition differ"));
                }
                // An unguarded product binding with no field tests takes every arrival.
                if tests.iter().all(Option::is_none) && !transition.has_row_guard {
                    None
                } else {
                    Some(guard)
                }
            } else {
                tests
                    .into_iter()
                    .flatten()
                    .reduce(|left, right| Expression {
                        call_context: None,
                        result: boolean,
                        source,
                        kind: ExpressionKind::ShortCircuit {
                            conjunction: true,
                            left: Box::new(left),
                            right: Box::new(right),
                        },
                    })
            }
        };
        if condition.as_ref().is_some_and(|guard| {
            guard.result != Some(ValueType::Scalar(ScalarType::Boolean, Qualification::NONE))
        }) {
            return Err(crate::reject(id, source, "guard is not bool"));
        }
        Ok(condition)
    }

    fn pattern_test(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        pattern: &TransitionPattern,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        if !pattern.is_structural && !pattern.pattern.head.is_valid() {
            let condition = self.value_pattern(id, pattern)?;
            return self
                .expression(
                    id,
                    slots,
                    condition,
                    Some(ValueType::plain(ScalarType::Boolean)),
                )
                .map(Some);
        }
        let subject = self.expression(id, slots, pattern.subject, None)?;
        let domain = self.names_domain(&pattern.pattern);
        let Some(record) = self.opened(id, subject.result, Access::Read)? else {
            return if domain {
                self.scalar_domain_arm(id, slots, subject.result, &pattern.pattern, source)
                    .map(Some)
            } else {
                Err(crate::reject(id, source, "destructuring pattern"))
            };
        };
        if !domain && self.names_case(pattern) {
            let selector =
                self.case_selector(id, slots, record, &pattern.pattern, &subject, source)?;
            return Ok(Some(
                selector
                    .condition
                    .map(|value| *value)
                    .unwrap_or_else(|| case_test_of(&subject, selector.case, source)),
            ));
        }
        if !domain && !self.data_type(id, record.record())?.cases().is_empty() {
            return Err(crate::reject(id, source, "destructuring pattern"));
        }
        self.record_arm(id, slots, record, &pattern.pattern, source)
    }

    /// Whether a transition starts a sum dispatch. A structural transition
    /// with only a subject asks the checker to rule out every declared case.
    pub(in crate::read) fn case_arm(&self, transition: &TableTransition) -> bool {
        if transition.subject_count > 1 {
            return false;
        }
        let patterns = self
            .typed
            .statement_table
            .transition_patterns(transition.patterns);
        matches!(patterns, [pattern] if pattern.pattern.head.is_valid()
            && !self.names_domain(&pattern.pattern)
            && (self.names_case(pattern) || !pattern.is_structural))
            || self.empty_dispatch_subject(transition, patterns).is_some()
    }

    /// Whether a pattern's head names a case, which makes its arm one of a
    /// sum dispatch. A head that names a record, and a positional pattern
    /// with no head, decompose the one shape their subject has.
    fn names_case(&self, pattern: &TransitionPattern) -> bool {
        let head = pattern.pattern.head;
        if !head.is_valid() {
            return false;
        }
        let named = match self.typed.expression_table.expression(head) {
            crate::source_state::expression::ExpressionNode::Name(path) => path.symbol,
            _ => return true,
        };
        !(named.is_valid()
            && self.typed.symbols.get(named).kind == symbols::SymbolKind::Data
            && self
                .typed
                .unique_data_definition_by_symbol(named)
                .is_some_and(|data| {
                    self.typed.data_members(data).iter().all(|member| {
                        matches!(member, crate::source_state::data::DataMember::Field(_))
                    })
                }))
    }

    fn empty_dispatch_subject(
        &self,
        transition: &TableTransition,
        patterns: &[TransitionPattern],
    ) -> Option<ExpressionHandle> {
        let table = &self.typed.statement_table;
        let [pattern] = patterns else {
            return None;
        };
        (pattern.is_structural
            && pattern.subject.is_valid()
            && pattern.pattern == TableDestructurePattern::default()
            && transition.guard == TransitionGuardNode::Always
            && transition.exit == TransitionExit::Ordinary
            && transition.proof_selectors.is_empty()
            && !transition.continuation.is_valid()
            && table.transition_target_is_valid(transition.target)
            && matches!(
                table.transition_target(transition.target),
                TransitionTargetNode::Terminal
            ))
        .then_some(pattern.subject)
    }

    /// `transition subject { S::A { .. } -> x  S::B -> y  _ -> z }` over a
    /// sum. Stage 01 writes it as a local holding the subject followed by
    /// one transition per arm, each guarded by `subject in case`, and
    /// replaces every use of a payload binding by the payload member of the
    /// subject it names. `statements` starts at the first case arm; the
    /// arms read are the run of case arms over that same subject and, when
    /// one follows, the unguarded arm that is the dispatch's `_`. Returns
    /// the dispatch and how many statements it took.
    ///
    /// Every arm completes the machine. Field-value tests, separate row guards,
    /// repeated cases, and crash arms retain their order for the common
    /// decision lowerer. Lowering checks tag coverage, the fallback required
    /// when a guard or field test fails, and crash coverage.
    pub(in crate::read) fn dispatch(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        statements: impl Iterator<Item = StatementHandle>,
        result: Option<ValueType>,
    ) -> Checked<(Statement, usize)> {
        let unserved = |what| refuse_at(id, Unserved::Transition(what));
        let mut subject: Option<Expression> = None;
        let mut arms: Vec<(CaseSelector, Target, SourceOrigin)> = Vec::new();
        let mut default = None;
        let mut taken = 0;
        let mut source = SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
        let mut wildcard = None;
        let mut full_cases = Vec::new();
        let owner = self.machine_symbol(id)?;
        let is_reflected = self
            .symbols
            .get(id)
            .and_then(|&symbol| self.typed.machine_by_symbol(symbol))
            .is_some_and(|machine| {
                machine.purpose
                    == crate::source_state::machine::MachinePurpose::ActiveCaseDispatcher
            });
        let mut reflected_coverage = None;
        for statement in statements {
            let StatementNode::Transition(transition) =
                self.typed.statement_table.statement(statement)
            else {
                break;
            };
            if transition.subject_count > 1 {
                break;
            }
            let patterns = self
                .typed
                .statement_table
                .transition_patterns(transition.patterns);
            if let Some(subject) = self.empty_dispatch_subject(transition, patterns) {
                if taken != 0 {
                    break;
                }
                let subject = self.expression(id, slots, subject, None)?;
                let source = SourceOrigin::of(transition.source_span);
                self.completed_operators.record_transition(
                    owner,
                    statement,
                    crate::publication::selection_questions::TransitionRead::GuardAndTarget,
                );
                return Ok((
                    Statement::Dispatch {
                        subject,
                        arms: Vec::new(),
                        default: None,
                        source,
                    },
                    1,
                ));
            }
            let case = match (transition.guard, patterns, &subject) {
                (TransitionGuardNode::When(guard), [pattern], _)
                    if pattern.pattern.head.is_valid() && !self.names_domain(&pattern.pattern) =>
                {
                    let read = self.expression(id, slots, pattern.subject, None)?;
                    let Some(record) = self.opened(id, read.result, Access::Read)? else {
                        return Err(crate::reject(
                            id,
                            SourceOrigin::of(transition.source_span),
                            "case arm whose subject is not a data local",
                        ));
                    };
                    if !matches!(read.kind, ExpressionKind::Slot(_)) {
                        return Err(foreign(id, "case arm whose subject is not a data local"));
                    }
                    match &subject {
                        Some(known) if !same_computation(known, &read) => break,
                        Some(_) => {}
                        None => {
                            source = SourceOrigin::of(transition.source_span);
                            subject = Some(read.clone());
                        }
                    }
                    if full_cases.is_empty() {
                        full_cases.resize(self.data_type(id, record.record())?.cases().len(), None);
                    }
                    let mut case = self.case_selector(
                        id,
                        slots,
                        record,
                        &pattern.pattern,
                        &read,
                        SourceOrigin::of(transition.source_span),
                    )?;
                    // The arm's test is stored twice, as the transition
                    // guard and as the pattern's condition `test && true`.
                    // A separate row guard wraps the pattern test as the left
                    // operand of a short-circuit conjunction; verify that left
                    // operand against the case selector and attach the row
                    // guard to `case.condition` so failed guards fall through.
                    let guard = self.expression(
                        id,
                        slots,
                        guard,
                        Some(ValueType::Scalar(ScalarType::Boolean, Qualification::NONE)),
                    )?;
                    let matches_pattern = |candidate: &Expression| {
                        same_computation(
                            candidate,
                            &case_test_of(&read, case.case, candidate.source),
                        ) || case
                            .condition
                            .as_deref()
                            .is_some_and(|condition| same_computation(candidate, condition))
                    };
                    if !matches_pattern(&guard) {
                        if transition.has_row_guard {
                            let ExpressionKind::ShortCircuit {
                                conjunction: true,
                                left,
                                right,
                            } = guard.kind
                            else {
                                return Err(foreign(id, "missing pattern tests before row guard"));
                            };
                            if !matches_pattern(left.as_ref()) {
                                return Err(foreign(
                                    id,
                                    "case arm guard and pattern condition differ",
                                ));
                            }
                            case.condition = Some(match case.condition {
                                Some(existing) => Box::new(Expression {
                                    call_context: None,
                                    result: Some(ValueType::plain(ScalarType::Boolean)),
                                    source: guard.source,
                                    kind: ExpressionKind::ShortCircuit {
                                        conjunction: true,
                                        left: existing,
                                        right,
                                    },
                                }),
                                None => right,
                            });
                        } else {
                            return Err(foreign(id, "case arm guard and pattern condition differ"));
                        }
                    }
                    // Skip arms whose case is proved empty by the subject's
                    // default domain (or reflected coverage) before reading
                    // their target; lowering emits `EliminateEmpty` for stage 06.
                    let excluded = self.case_exclusion(id, read.result, case.case)?
                        == crate::read::dispatch::CaseExclusion::DefaultDomain
                        || (is_reflected && {
                            let coverage = reflected_coverage.get_or_insert_with(|| {
                                terminal_semantics::inhabitation::Inhabitation::prepare(
                                    &crate::body::inhabitation::SourceContracts(&self.records),
                                )
                            });
                            coverage.as_ref().is_ok_and(|coverage| {
                                coverage.case_status(record.record(), case.case)
                                    == terminal_semantics::inhabitation::Status::ProvedEmpty
                            })
                        });
                    if excluded {
                        self.completed_operators.record_transition(
                            owner,
                            statement,
                            crate::publication::selection_questions::TransitionRead::Guard,
                        );
                        taken += 1;
                        continue;
                    }
                    Some(case)
                }
                (TransitionGuardNode::Always, [], Some(_)) => None,
                // A final domain arm with no wildcard before it closes a
                // dispatch whose coverage typing has already established
                // (patterns.md, "Coverage and domain tests": "Finite case
                // coverage includes ... pure case-union domains"). Every
                // value that reaches it lies in the domain, so it is the
                // dispatch's default.
                (TransitionGuardNode::When(_), [pattern], Some(known))
                    if transition.ends_dispatch
                        && wildcard.is_none()
                        && !transition.has_row_guard
                        && self.names_domain(&pattern.pattern)
                        && !pattern.pattern.guard.is_valid()
                        && self
                            .typed
                            .expression_table
                            .match_fields(pattern.pattern.fields)
                            .is_empty() =>
                {
                    let read = self.expression(id, slots, pattern.subject, None)?;
                    if !same_computation(known, &read) {
                        break;
                    }
                    None
                }
                (TransitionGuardNode::Always | TransitionGuardNode::When(_), _, _) => break,
            };
            if transition.continuation.is_valid() {
                return Err(foreign(id, "transition continuation"));
            }
            if !transition.proof_selectors.is_empty() {
                return Err(unserved("proof selectors"));
            }
            let target = match transition.exit {
                TransitionExit::Ordinary => self.target(id, slots, statement, result)?,
                TransitionExit::Crash(cause) => {
                    self.crash_target(id, transition.target)?;
                    Target::Crash(crash_cause(cause))
                }
            };
            self.completed_operators.record_transition(
                owner,
                statement,
                crate::publication::selection_questions::TransitionRead::GuardAndTarget,
            );
            taken += 1;
            let arm_source = SourceOrigin::of(transition.source_span);
            if let Some(earlier) =
                wildcard.or_else(|| case.as_ref().and_then(|case| full_cases[case.case]))
            {
                if let Some(names) = self.machine_names_mut(id) {
                    names
                        .shadowed_patterns
                        .push((transition.source_span, earlier));
                }
                continue;
            }
            match case {
                Some(case) => {
                    if case.condition.is_none() {
                        full_cases[case.case] = Some(transition.source_span);
                    }
                    arms.push((case, target, arm_source));
                }
                None => {
                    wildcard = Some(transition.source_span);
                    default = Some((target, arm_source));
                }
            }
        }
        let subject = subject.ok_or_else(|| foreign(id, "dispatch without a case arm"))?;
        Ok((
            Statement::Dispatch {
                subject,
                arms,
                default,
                source,
            },
            taken,
        ))
    }

    /// A value pattern on a scalar subject is its condition. Stage 01 gives a
    /// value arm such as `true -> ...` one non-structural pattern with no head
    /// and no fields whose condition is `subject == value`
    /// (`01_tokens-to-syntax-trees/src/transitions/guards.rs`,
    /// `retain_value_pattern`); the condition already names the captured
    /// subject, so it is the arm's whole guard. Any other pattern destructures
    /// and is refused.
    fn value_pattern(
        &self,
        id: MachineId,
        pattern: &crate::source_state::statement::TransitionPattern,
    ) -> Checked<ExpressionHandle> {
        let destructure = &pattern.pattern;
        if pattern.is_structural
            || destructure.head.is_valid()
            || !destructure.fields.is_empty()
            || destructure.application_type.is_valid()
            || !destructure.proof_selectors.is_empty()
        {
            return Err(foreign(id, "destructuring pattern"));
        }
        // Stage 03 stores the value test as both the pattern's guard and its
        // condition, one handle.
        match (
            destructure.guard.is_valid(),
            destructure.condition.is_valid(),
        ) {
            (true, false) => Ok(destructure.guard),
            (false, true) => Ok(destructure.condition),
            (true, true) if destructure.guard == destructure.condition => Ok(destructure.condition),
            (true, true) => Err(foreign(id, "pattern with a separate guard and condition")),
            (false, false) => Err(foreign(id, "pattern without a condition")),
        }
    }

    fn target(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        statement: StatementHandle,
        result: Option<ValueType>,
    ) -> Checked<Target> {
        let typed = self.typed;
        let StatementNode::Transition(transition) = typed.statement_table.statement(statement)
        else {
            return Err(foreign(id, "target has no exact transition statement"));
        };
        let handle = transition.target;
        if !typed.statement_table.transition_target_is_valid(handle) {
            return Err(foreign(id, "missing target"));
        }
        let mut target = match typed.statement_table.transition_target(handle) {
            TransitionTargetNode::Terminal => {
                if result.is_some() {
                    return Err(crate::reject(
                        id,
                        SourceOrigin::of(transition.source_span),
                        "Unit arm in a value machine",
                    ));
                }
                return Ok(Target::Unit);
            }
            TransitionTargetNode::Value(expression) => {
                self.expression(id, slots, *expression, result)?
            }
            TransitionTargetNode::Named {
                operational_acknowledgement,
                path,
                static_machine_parameter,
                arguments,
                evidence_arguments,
                source_span,
                authored_call_selection,
            } => {
                if !evidence_arguments.is_empty() {
                    return Err(refuse_at(id, Unserved::Call("static or evidence call")));
                }
                // Stage 01 names a successor only by a bare machine name, and
                // stage 02 preserves that single-member path without a receiver
                // (`01_tokens-to-syntax-trees`, `classify_transition_target_handle`).
                // Qualified and receiver arm calls arrive through
                // `TransitionTargetNode::Value`.
                debug_assert_eq!(
                    typed.statement_table.name_path_members(path.members).len(),
                    1,
                    "a named transition target carries a bare machine name"
                );
                debug_assert!(
                    !path.receiver_symbol.is_valid(),
                    "a named transition target carries no receiver symbol"
                );
                let arguments = typed.statement_table.expression_handles(*arguments);
                let source = self.authored_node(
                    id,
                    crate::source_state::SourceNode::Statement(statement),
                    *source_span,
                )?;
                let mut call = if let Some(rigid) = self.rigid_named_call(
                    id,
                    slots,
                    path.symbol,
                    arguments,
                    *authored_call_selection,
                    source,
                )? {
                    rigid
                } else {
                    let (authored, static_reach_binding) =
                        self.static_machine_target(id, path.symbol, *static_machine_parameter)?;
                    self.direct_selection(id, authored, *authored_call_selection, None)?;
                    let call = self.call_selected(
                        id,
                        slots,
                        path.symbol,
                        arguments,
                        source,
                        None,
                        static_reach_binding,
                    )?;
                    let call = self.retain_static_reach(id, call, static_reach_binding)?;
                    let forwarded = if static_reach_binding.is_some() {
                        Vec::new()
                    } else {
                        self.forwarded_machine_binders(
                            id,
                            path.symbol,
                            crate::source_state::static_applications::StaticMachineApplicationHandle::default(),
                        )?
                    };
                    self.retain_forwarded_binders(id, call, forwarded)?
                };
                crate::lower::operational::retain(&mut call, *operational_acknowledgement, true);
                call
            }
        };
        crate::lower::operational::boundary(&mut target);
        if !target.diverges() && !self.agrees(target.result, result) {
            if let Some(expected) = result {
                match self.transport_record_expression(id, target, expected) {
                    Ok(transported) => {
                        return Ok(Target::Value(transported));
                    }
                    Err(original) => target = original,
                }
            }
            if let Some(rejection) = self.unit_result_mismatch(id, result, &target) {
                return Err(rejection);
            }
            return Err(self.mistyped(
                id,
                target.source,
                crate::read::rejections::Destination::Result,
                result,
                target.result,
                "arm value type",
            ));
        }
        Ok(Target::Value(target))
    }

    /// A crash exit carries no target of its own: stage 01 gives it the
    /// terminal node. Any other target is refused, not ignored.
    fn crash_target(
        &self,
        id: MachineId,
        handle: crate::source_state::statement::TransitionTargetHandle,
    ) -> Checked<()> {
        if !handle.is_valid() {
            return Err(foreign(id, "crash without a target"));
        }
        match self.typed.statement_table.transition_target(handle) {
            TransitionTargetNode::Terminal => Ok(()),
            TransitionTargetNode::Value(_) | TransitionTargetNode::Named { .. } => {
                Err(foreign(id, "crash with a value or call target"))
            }
        }
    }
}

/// Resolution builds a left-associated conjunction over the saved subjects.
/// Its leaves may themselves be conjunctions (a case tag and a field test).
fn row_matches(mut row: &Expression, tests: &[Option<Expression>]) -> bool {
    let Some((first, rest)) = tests.split_first() else {
        return false;
    };
    let agrees = |row: &Expression, test: &Option<Expression>| match test {
        Some(test) => same_computation(row, test),
        None => matches!(row.kind, ExpressionKind::Boolean(true)),
    };
    for test in rest.iter().rev() {
        let ExpressionKind::ShortCircuit {
            conjunction: true,
            left,
            right,
        } = &row.kind
        else {
            return false;
        };
        if !agrees(right, test) {
            return false;
        }
        row = left;
    }
    agrees(row, first)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn row_comparison_keeps_each_components_own_conjunction() {
        let slot = |index| Expression {
            call_context: None,
            kind: ExpressionKind::Slot(index),
            result: Some(ValueType::plain(ScalarType::Boolean)),
            source: SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
        };
        let and = |left: &Expression, right: &Expression| Expression {
            kind: ExpressionKind::ShortCircuit {
                conjunction: true,
                left: Box::new(left.clone()),
                right: Box::new(right.clone()),
            },
            ..left.clone()
        };
        let first = slot(0);
        let second = and(&slot(1), &slot(2));
        let guard = and(&first, &second);
        assert!(row_matches(
            &guard,
            &[Some(first.clone()), Some(second.clone())]
        ));
        assert!(!row_matches(&guard, &[Some(second), Some(first.clone())]));
        assert!(!row_matches(
            &guard,
            &[Some(first), Some(slot(1)), Some(slot(2))]
        ));
    }

    #[test]
    fn transition_reader_classifies_positive_foreign_violation_and_unsupported() {
        use crate::source_state::TypedTrees;
        use crate::source_state::expression::{ExpressionNode, TableNamePath};
        use crate::source_state::name::Identifier;
        use crate::source_state::statement::{OutcomeProofSelector, TableTransition};
        use crate::source_symbols::SymbolTableBuilder;
        use semantic_vocabulary::{IntegerSign, IntegerType};
        use symbols::{SymbolKind, SymbolNameRef};
        use terminal_check_tables::RefusalReason;

        let mut builder = SymbolTableBuilder::new();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let children = builder.insert_children(
            root,
            [
                (SymbolKind::Local, SymbolNameRef::Static("x")),
                (SymbolKind::Machine, SymbolNameRef::Static("entry")),
            ],
        );
        let handles: Vec<_> = children.handles().collect();
        let x_sym = handles[0];
        let entry_sym = handles[1];

        let mut typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        let mut names = arena::HandleSpan::empty();
        typed
            .expression_table
            .push_name_path_member(&mut names, Identifier::generated("x"));
        let mut syms = arena::HandleSpan::empty();
        typed
            .expression_table
            .push_name_path_member_symbol(&mut syms, x_sym);
        let x_expr = typed
            .expression_table
            .insert(ExpressionNode::Name(TableNamePath::new(
                names, syms, x_sym, x_sym,
            )));
        let bool_true = typed.expression_table.insert(ExpressionNode::Boolean(true));
        let zero = typed.expression_table.insert(ExpressionNode::Integer(
            numeric_literals::IntegerLiteral::zero(),
        ));
        let span = source_text::SourceSpan::default();

        let terminal_target = typed
            .statement_table
            .insert_transition_target(TransitionTargetNode::Terminal);
        let value_target = typed
            .statement_table
            .insert_transition_target(TransitionTargetNode::Value(bool_true));
        let non_transition_stmt = typed
            .statement_table
            .insert(StatementNode::Expression(bool_true));

        let ok_transition =
            typed
                .statement_table
                .insert(StatementNode::Transition(TableTransition {
                    has_row_guard: false,
                    patterns: arena::HandleSpan::empty(),
                    target: value_target,
                    continuation: Default::default(),
                    guard: TransitionGuardNode::When(bool_true),
                    proof_selectors: arena::HandleSpan::empty(),
                    exit: TransitionExit::Ordinary,
                    subject_count: 0,
                    ends_dispatch: false,
                    source_span: span,
                }));
        let continuation_transition =
            typed
                .statement_table
                .insert(StatementNode::Transition(TableTransition {
                    has_row_guard: false,
                    patterns: arena::HandleSpan::empty(),
                    target: value_target,
                    continuation: terminal_target,
                    guard: TransitionGuardNode::Always,
                    proof_selectors: arena::HandleSpan::empty(),
                    exit: TransitionExit::Ordinary,
                    subject_count: 0,
                    ends_dispatch: false,
                    source_span: span,
                }));
        let proof_selectors = typed
            .statement_table
            .insert_outcome_proof_selectors([OutcomeProofSelector::default()]);
        let proof_selector_transition =
            typed
                .statement_table
                .insert(StatementNode::Transition(TableTransition {
                    has_row_guard: false,
                    patterns: arena::HandleSpan::empty(),
                    target: value_target,
                    continuation: Default::default(),
                    guard: TransitionGuardNode::Always,
                    proof_selectors,
                    exit: TransitionExit::Ordinary,
                    subject_count: 0,
                    ends_dispatch: false,
                    source_span: span,
                }));
        let non_bool_guard_transition = TableTransition {
            has_row_guard: false,
            patterns: arena::HandleSpan::empty(),
            target: value_target,
            continuation: Default::default(),
            guard: TransitionGuardNode::When(x_expr),
            proof_selectors: arena::HandleSpan::empty(),
            exit: TransitionExit::Ordinary,
            subject_count: 0,
            ends_dispatch: false,
            source_span: span,
        };
        let value_patterns =
            typed
                .statement_table
                .insert_transition_patterns([TransitionPattern {
                    is_structural: false,
                    subject: x_expr,
                    pattern: TableDestructurePattern {
                        guard: bool_true,
                        condition: bool_true,
                        ..Default::default()
                    },
                }]);
        let missing_row_tests_transition = TableTransition {
            has_row_guard: true,
            patterns: value_patterns,
            target: value_target,
            continuation: Default::default(),
            guard: TransitionGuardNode::When(bool_true),
            proof_selectors: arena::HandleSpan::empty(),
            exit: TransitionExit::Ordinary,
            subject_count: 1,
            ends_dispatch: false,
            source_span: span,
        };
        let destructure_scalar_patterns =
            typed
                .statement_table
                .insert_transition_patterns([TransitionPattern {
                    is_structural: true,
                    subject: x_expr,
                    pattern: TableDestructurePattern::default(),
                }]);
        let destructure_scalar_transition = TableTransition {
            has_row_guard: false,
            patterns: destructure_scalar_patterns,
            target: value_target,
            continuation: Default::default(),
            guard: TransitionGuardNode::Always,
            proof_selectors: arena::HandleSpan::empty(),
            exit: TransitionExit::Ordinary,
            subject_count: 1,
            ends_dispatch: false,
            source_span: span,
        };
        let missing_target_stmt =
            typed
                .statement_table
                .insert(StatementNode::Transition(TableTransition {
                    has_row_guard: false,
                    patterns: arena::HandleSpan::empty(),
                    target: Default::default(),
                    continuation: Default::default(),
                    guard: TransitionGuardNode::Always,
                    proof_selectors: arena::HandleSpan::empty(),
                    exit: TransitionExit::Ordinary,
                    subject_count: 0,
                    ends_dispatch: false,
                    source_span: span,
                }));
        let unit_target_stmt =
            typed
                .statement_table
                .insert(StatementNode::Transition(TableTransition {
                    has_row_guard: false,
                    patterns: arena::HandleSpan::empty(),
                    target: terminal_target,
                    continuation: Default::default(),
                    guard: TransitionGuardNode::Always,
                    proof_selectors: arena::HandleSpan::empty(),
                    exit: TransitionExit::Ordinary,
                    subject_count: 0,
                    ends_dispatch: false,
                    source_span: span,
                }));
        let evidence_target =
            typed
                .statement_table
                .insert_transition_target(TransitionTargetNode::Named {
                    operational_acknowledgement: Default::default(),
                    path: crate::source_state::statement::TableNamePath::default(),
                    static_machine_parameter: symbols::SymbolHandle::invalid(),
                    arguments: arena::HandleSpan::empty(),
                    evidence_arguments: Box::new([Identifier::generated("ev")]),
                    source_span: span,
                    authored_call_selection: Default::default(),
                });
        let evidence_stmt =
            typed
                .statement_table
                .insert(StatementNode::Transition(TableTransition {
                    has_row_guard: false,
                    patterns: arena::HandleSpan::empty(),
                    target: evidence_target,
                    continuation: Default::default(),
                    guard: TransitionGuardNode::Always,
                    proof_selectors: arena::HandleSpan::empty(),
                    exit: TransitionExit::Ordinary,
                    subject_count: 0,
                    ends_dispatch: false,
                    source_span: span,
                }));

        let mut program = Program::new(&typed, false);
        let id = program.reserve_row(entry_sym).expect("reserve machine row");
        let bool_ty = ValueType::plain(ScalarType::Boolean);
        let u32_ty = ValueType::plain(ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 32).expect("u32"),
        ));
        let slots = [Slot {
            symbol: x_sym,
            value_type: u32_ty,
            assignable: false,
            homed: false,
            erased: false,
            borrowed: None,
            borrowed_regions: crate::body::Regions::NONE,
        }];

        // Positive: guarded boolean transition and terminal crash target succeed.
        let (guard, target) = program
            .transition(id, &slots, ok_transition, Some(bool_ty))
            .expect("valid guarded transition must lower");
        assert!(guard.is_some());
        assert!(matches!(target, Target::Value(_)));
        program
            .crash_target(id, terminal_target)
            .expect("terminal crash target must be accepted");

        // ForeignIdentity: non-transition statement, valid continuation, missing row tests,
        // empty dispatch, malformed value_pattern, missing target, malformed crash_target.
        assert_eq!(
            program
                .transition(id, &slots, non_transition_stmt, Some(bool_ty))
                .unwrap_err()
                .reason,
            RefusalReason::ForeignIdentity
        );
        assert_eq!(
            program
                .transition(id, &slots, continuation_transition, Some(bool_ty))
                .unwrap_err()
                .reason,
            RefusalReason::ForeignIdentity
        );
        assert_eq!(
            program
                .transition_predicate(id, &slots, &missing_row_tests_transition)
                .unwrap_err()
                .reason,
            RefusalReason::ForeignIdentity
        );
        assert_eq!(
            program
                .dispatch(id, &slots, std::iter::empty(), Some(bool_ty))
                .unwrap_err()
                .reason,
            RefusalReason::ForeignIdentity
        );
        assert_eq!(
            program
                .value_pattern(
                    id,
                    &TransitionPattern {
                        is_structural: false,
                        subject: x_expr,
                        pattern: TableDestructurePattern {
                            guard: bool_true,
                            condition: zero,
                            ..Default::default()
                        },
                    }
                )
                .unwrap_err()
                .reason,
            RefusalReason::ForeignIdentity
        );
        assert_eq!(
            program
                .value_pattern(
                    id,
                    &TransitionPattern {
                        is_structural: false,
                        subject: x_expr,
                        pattern: TableDestructurePattern::default(),
                    }
                )
                .unwrap_err()
                .reason,
            RefusalReason::ForeignIdentity
        );
        assert_eq!(
            program
                .target(id, &slots, non_transition_stmt, Some(bool_ty))
                .unwrap_err()
                .reason,
            RefusalReason::ForeignIdentity
        );
        assert_eq!(
            program
                .target(id, &slots, missing_target_stmt, Some(bool_ty))
                .unwrap_err()
                .reason,
            RefusalReason::ForeignIdentity
        );
        assert_eq!(
            program
                .crash_target(id, Default::default())
                .unwrap_err()
                .reason,
            RefusalReason::ForeignIdentity
        );
        assert_eq!(
            program.crash_target(id, value_target).unwrap_err().reason,
            RefusalReason::ForeignIdentity
        );

        // Violation: non-bool guard, destructuring non-data subject, Unit arm in value machine.
        assert_eq!(
            program
                .transition_predicate(id, &slots, &non_bool_guard_transition)
                .unwrap_err()
                .reason,
            RefusalReason::Violation
        );
        assert_eq!(
            program
                .transition_predicate(id, &slots, &destructure_scalar_transition)
                .unwrap_err()
                .reason,
            RefusalReason::Violation
        );
        assert_eq!(
            program
                .target(id, &slots, unit_target_stmt, Some(bool_ty))
                .unwrap_err()
                .reason,
            RefusalReason::Violation
        );

        // Unsupported: proof selectors and evidence arguments remain honestly Unsupported.
        assert_eq!(
            program
                .transition(id, &slots, proof_selector_transition, Some(bool_ty))
                .unwrap_err()
                .reason,
            RefusalReason::Unsupported
        );
        assert_eq!(
            program
                .target(id, &slots, evidence_stmt, Some(bool_ty))
                .unwrap_err()
                .reason,
            RefusalReason::Unsupported
        );
    }
}
