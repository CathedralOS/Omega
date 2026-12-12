use super::*;

/// The scope the callee's body is read in: its parameters, each bound to the
/// caller's argument term, and nothing of the caller's own names.
pub(in crate::read) fn callee_scope<'b>(
    bound: &'b [(SymbolHandle, ScalarTerm)],
    owner: SymbolHandle,
) -> ClauseScope<'b> {
    ClauseScope {
        slots: &[],
        values: &[],
        bound,
        owner,
        result: ResultTerm::Absent("result in a called machine's body"),
        subject: None,
        formal_fields: false,
        logical: None,
    }
}

impl Program<'_> {
    pub(in crate::read) fn closed_unfolding_arguments(
        bound: &[(SymbolHandle, ScalarTerm)],
    ) -> Vec<Option<u128>> {
        bound
            .iter()
            .map(|(_, term)| match term.integer_value() {
                Some((_, semantic_vocabulary::IntegerValue::Unsigned(n))) => Some(n),
                _ => None,
            })
            .collect()
    }

    /// Interpret a pure predicate body under the clause's actual arguments.
    /// Accepts immutable scalar locals followed by a single expression, an
    /// unconditional transition, an exhaustive two-arm Boolean pattern
    /// dispatch, or an exhaustive guarded/scalar-pattern transition chain.
    /// The executable machine still owes its ordinary body, progress, coverage,
    /// and operation-selection checks.
    pub(in crate::read) fn dispatch_proposition(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        machine: SymbolHandle,
    ) -> Checked<semantic_vocabulary::Proposition> {
        use crate::source_state::statement::TransitionTargetNode;
        use semantic_vocabulary::Proposition;

        let unsupported = |reason| refuse_at(id, Unserved::Contract(reason));
        let typed = self.typed;
        let (decl, state) = self.declaration(id, machine)?;
        if decl
            .termination_plan
            .interface
            .published()
            .is_some_and(|g| !g.promises_termination())
        {
            return Err(crate::reject(
                id,
                self.declared_at(machine),
                "predicate dispatch in a clause has no termination guarantee",
            ));
        }
        let statements = typed.statement_table.statements(state.statement_nodes);
        let (locals, tail) = classify_dispatch_tail(typed, statements).ok_or_else(|| {
            unsupported("predicate body is not an exhaustive Boolean or guarded dispatch")
        })?;
        let saved_frame = self
            .unfolding_calls
            .last()
            .map(|frame| (frame.used.len(), frame.qualifications.len()));
        let saved_enclosing = self.enclosing_requires.len();
        let saved_dispatch_subjects = self.clause_dispatch_subjects.len();
        let saved_bound_qualifications = self.clause_bound_qualifications.len();
        let outcome = (|| -> Checked<Proposition> {
            let mut bindings = Vec::new();
            let boolean_subjects = if locals.is_empty() {
                Vec::new()
            } else {
                bindings.reserve(scope.bound.len() + locals.len());
                bindings.extend_from_slice(scope.bound);
                self.bind_dispatch_locals(id, scope, machine, locals, &mut bindings)?
            };
            let local_scope = ClauseScope {
                bound: if locals.is_empty() {
                    scope.bound
                } else {
                    &bindings
                },
                ..*scope
            };
            let arms = self.collect_dispatch_arms(
                id,
                &local_scope,
                tail,
                &boolean_subjects,
                false,
                "closed predicate guard exceeded the evaluation budget",
            )?;
            let mut alternatives = Vec::with_capacity(arms.len());
            for (target, premise) in arms {
                let single_unconditional = premise.is_none();
                if let Some(premise) = &premise {
                    self.enclosing_requires.push(premise.clone());
                }
                if let Some(frame) = self.unfolding_calls.last_mut() {
                    frame.reading_dispatch = true;
                }
                let read = match target {
                    DispatchTarget::Expression(expr) => self.clause(id, &local_scope, expr),
                    DispatchTarget::Transition(target_handle) => {
                        match typed.statement_table.transition_target(target_handle) {
                            TransitionTargetNode::Value(expr) => {
                                self.clause(id, &local_scope, *expr)
                            }
                            TransitionTargetNode::Named {
                                path,
                                arguments,
                                static_machine_parameter,
                                operational_acknowledgement,
                                authored_call_selection,
                                source_span,
                                evidence_arguments,
                            } if !path.receiver_symbol.is_valid()
                                && !static_machine_parameter.is_valid()
                                && evidence_arguments.is_empty() =>
                            {
                                let call = TableCallExpression {
                                    target_symbol: path.symbol,
                                    operational_acknowledgement: *operational_acknowledgement,
                                    authored_call_selection: *authored_call_selection,
                                    ..Default::default()
                                };
                                let args = typed.statement_table.expression_handles(*arguments);
                                let unfolded =
                                    self.unfold(id, &local_scope, *source_span, args, &call)?;
                                self.within_clause_call(
                                    id,
                                    *source_span,
                                    unfolded,
                                    true,
                                    |program, callee, body, result, places| {
                                        let value =
                                            program.predicate_body(id, callee, body, result)?;
                                        Self::rebind_clause_proposition(id, &value, places)
                                            .map(|value| (value, false))
                                    },
                                )
                            }
                            TransitionTargetNode::Terminal => Err(crate::reject(
                                id,
                                self.declared_at(machine),
                                "predicate dispatch in a clause cannot terminate without returning a value",
                            )),
                            _ => Err(unsupported(
                                "predicate dispatch target has no value denotation",
                            )),
                        }
                    }
                };
                if let Some(frame) = self.unfolding_calls.last_mut() {
                    frame.reading_dispatch = false;
                }
                if premise.is_some() {
                    self.enclosing_requires.pop();
                }
                let result = read?;
                if single_unconditional {
                    return Ok(result);
                }
                let premise = premise.expect("guarded arm carries its premise");
                match result {
                    Proposition::Truth => alternatives.push(premise),
                    Proposition::Falsehood => (),
                    _ => {
                        alternatives.push(crate::canonical::conjunction(vec![premise, result], id)?)
                    }
                }
            }
            crate::canonical::disjunction(alternatives, id)
        })();
        self.clause_dispatch_subjects
            .truncate(saved_dispatch_subjects);
        self.clause_bound_qualifications
            .truncate(saved_bound_qualifications);
        self.enclosing_requires.truncate(saved_enclosing);
        if let (Some(frame), Some((used_len, qual_len))) =
            (self.unfolding_calls.last_mut(), saved_frame)
        {
            frame.reading_dispatch = false;
            frame.used.truncate(used_len);
            frame.qualifications.truncate(qual_len);
        }
        outcome
    }

    /// Read a value-returning machine whose body is immutable scalar or
    /// projected structural locals followed by a single expression, an
    /// exhaustive two-arm Boolean pattern dispatch, a guarded/scalar-pattern
    /// transition chain, or an exhaustive sum/record structural dispatch.
    /// Invokes `read_arm` on each reachable arm in the local-extended scope
    /// with its branch premise already pushed onto `enclosing_requires`.
    /// With `closed_only`, returns `Ok(None)` if more than one arm remains
    /// reachable under the caller's actual arguments.
    pub(in crate::read) fn with_value_dispatch<R>(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        machine: SymbolHandle,
        closed_only: bool,
        mut read_arm: impl FnMut(
            &mut Self,
            &ClauseScope<'_>,
            crate::source_state::expression::ExpressionHandle,
            Option<semantic_vocabulary::Proposition>,
        ) -> Checked<R>,
    ) -> Checked<Option<Vec<R>>> {
        use crate::source_state::statement::TransitionTargetNode;

        let typed = self.typed;
        let (decl, state) = self.declaration(id, machine)?;
        if decl
            .termination_plan
            .interface
            .published()
            .is_some_and(|g| !g.promises_termination())
        {
            return Ok(None);
        }
        let statements = typed.statement_table.statements(state.statement_nodes);
        let Some((locals, tail)) = classify_dispatch_tail(typed, statements) else {
            return Ok(None);
        };
        let saved_frame = self
            .unfolding_calls
            .last()
            .map(|frame| (frame.used.len(), frame.qualifications.len()));
        let saved_enclosing = self.enclosing_requires.len();
        let saved_dispatch_subjects = self.clause_dispatch_subjects.len();
        let saved_bound_qualifications = self.clause_bound_qualifications.len();
        let outcome = (|| -> Checked<Option<Vec<R>>> {
            let mut bindings = Vec::new();
            let boolean_subjects = if locals.is_empty() {
                Vec::new()
            } else {
                bindings.reserve(scope.bound.len() + locals.len());
                bindings.extend_from_slice(scope.bound);
                match self.bind_dispatch_locals(id, scope, machine, locals, &mut bindings) {
                    Ok(subjects) => subjects,
                    Err(err)
                        if matches!(
                            err.reason,
                            terminal_check_tables::RefusalReason::Unsupported
                        ) =>
                    {
                        return Ok(None);
                    }
                    Err(err) => return Err(err),
                }
            };
            let local_scope = ClauseScope {
                bound: if locals.is_empty() {
                    scope.bound
                } else {
                    &bindings
                },
                ..*scope
            };
            let arms = self.collect_dispatch_arms(
                id,
                &local_scope,
                tail,
                &boolean_subjects,
                closed_only,
                "closed value guard exceeded the evaluation budget",
            )?;
            if closed_only && arms.len() != 1 {
                return Ok(None);
            }
            let mut value_arms = Vec::with_capacity(arms.len());
            for (target, premise) in arms {
                let expr = match target {
                    DispatchTarget::Expression(expr) => expr,
                    DispatchTarget::Transition(target_handle) => {
                        match typed.statement_table.transition_target(target_handle) {
                            TransitionTargetNode::Value(expr) => *expr,
                            _ => return Ok(None),
                        }
                    }
                };
                value_arms.push((expr, premise));
            }
            let mut results = Vec::with_capacity(value_arms.len());
            for (expr, premise) in value_arms {
                let dispatching = premise.is_some();
                if let Some(premise) = &premise {
                    self.enclosing_requires.push(premise.clone());
                    if let Some(frame) = self.unfolding_calls.last_mut() {
                        frame.reading_dispatch = true;
                    }
                }
                let read = read_arm(self, &local_scope, expr, premise);
                if dispatching {
                    if let Some(frame) = self.unfolding_calls.last_mut() {
                        frame.reading_dispatch = false;
                    }
                    self.enclosing_requires.pop();
                }
                results.push(read?);
            }
            Ok(Some(results))
        })();
        self.clause_dispatch_subjects
            .truncate(saved_dispatch_subjects);
        self.clause_bound_qualifications
            .truncate(saved_bound_qualifications);
        self.enclosing_requires.truncate(saved_enclosing);
        if let (Some(frame), Some((used_len, qual_len))) =
            (self.unfolding_calls.last_mut(), saved_frame)
        {
            frame.reading_dispatch = false;
            frame.used.truncate(used_len);
            frame.qualifications.truncate(qual_len);
        }
        outcome
    }

    fn bind_dispatch_locals(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        machine: SymbolHandle,
        locals: &[crate::source_state::statement::StatementNode],
        bindings: &mut Vec<(SymbolHandle, ScalarTerm)>,
    ) -> Checked<
        Vec<(
            SymbolHandle,
            crate::source_state::expression::ExpressionHandle,
        )>,
    > {
        use crate::source_state::statement::StatementNode;

        let unsupported = |reason| refuse_at(id, Unserved::Contract(reason));
        let mut boolean_subjects = Vec::new();
        for statement in locals {
            let StatementNode::LocalData(local) = statement else {
                unreachable!("classify_dispatch_tail returns only LocalData prefix statements");
            };
            if local.is_mutable {
                return Err(crate::reject(
                    id,
                    self.declared_at(machine),
                    "mutable local in a clause predicate dispatch",
                ));
            }
            if !local.role.has_ordinary_initializer() || !local.initial_value.is_valid() {
                return Err(unsupported("non-value binding in predicate dispatch"));
            }
            let expected = self.value_type(id, local.type_reference)?;
            if local.role == language_core::LocalBindingRole::DispatchSubject
                && expected == ValueType::plain(semantic_vocabulary::ScalarType::Boolean)
            {
                boolean_subjects.push((local.symbol, local.initial_value));
                continue;
            }
            self.bind_clause_local(id, scope, local, expected, bindings)?;
        }
        Ok(boolean_subjects)
    }

    pub(in crate::read) fn bind_clause_local(
        &mut self,
        id: MachineId,
        scope: &ClauseScope<'_>,
        local: &crate::source_state::statement::TableLocalData,
        expected: ValueType,
        bindings: &mut Vec<(SymbolHandle, ScalarTerm)>,
    ) -> Checked<()> {
        let unsupported = |reason| refuse_at(id, Unserved::Contract(reason));
        let typed = self.typed;
        if matches!(expected, ValueType::Record(..)) {
            let local_scope = ClauseScope {
                bound: bindings,
                ..*scope
            };
            let Some((root, path, ty)) = self.projected(id, &local_scope, local.initial_value)?
            else {
                return Err(unsupported(
                    "record local in predicate dispatch has no storage path",
                ));
            };
            if ty != expected {
                return Err(crate::reject(
                    id,
                    crate::SourceOrigin::of(
                        typed.expression_table.source_span(local.initial_value),
                    ),
                    "clause local differs from its declared record type",
                ));
            }
            self.clause_dispatch_subjects.push(ClauseDispatchSubject {
                symbol: local.symbol,
                root,
                path,
                value_type: ty,
            });
            return Ok(());
        }
        let local_scope = ClauseScope {
            bound: bindings,
            ..*scope
        };
        let (value, ty) = self
            .clause_term(
                id,
                &local_scope,
                local.initial_value,
                ClauseUse::Scalar(expected.scalar()),
            )?
            .scalar(id)?;
        if ty != expected {
            return Err(crate::reject(
                id,
                crate::SourceOrigin::of(typed.expression_table.source_span(local.initial_value)),
                "clause local differs from its declared scalar type",
            ));
        }
        self.retain_term_formation(id, [value.clone()])?;
        let position = bindings.len();
        if ty.qualification() != Qualification::NONE {
            if let Some(frame) = self.unfolding_calls.last_mut().filter(|frame| {
                frame.matches_owner(typed, scope.owner) && frame.used.len() == position
            }) {
                frame.qualifications.push((position, ty.qualification()));
            } else {
                self.clause_bound_qualifications
                    .push((scope.owner, position, ty.qualification()));
            }
        }
        bindings.push((local.symbol, value));
        if let Some(frame) = self
            .unfolding_calls
            .last_mut()
            .filter(|frame| frame.matches_owner(typed, scope.owner))
        {
            frame.used.push(false);
        }
        Ok(())
    }

    fn collect_dispatch_arms<'a>(
        &mut self,
        id: MachineId,
        local_scope: &ClauseScope<'_>,
        tail: DispatchTail<'a>,
        boolean_subjects: &[(
            SymbolHandle,
            crate::source_state::expression::ExpressionHandle,
        )],
        closed_only: bool,
        budget_reason: &'static str,
    ) -> Checked<Vec<(DispatchTarget, Option<semantic_vocabulary::Proposition>)>> {
        use crate::source_state::expression::ExpressionNode;
        use semantic_vocabulary::Proposition;

        let unsupported = |reason| refuse_at(id, Unserved::Contract(reason));
        let typed = self.typed;
        let negation = crate::read::clauses::contracts::negated;
        match tail {
            DispatchTail::Expression(expr) => Ok(vec![(DispatchTarget::Expression(expr), None)]),
            DispatchTail::SingleTransition(arm) => {
                Ok(vec![(DispatchTarget::Transition(arm.target), None)])
            }
            DispatchTail::BooleanPair {
                first,
                first_value,
                second,
                second_value,
                mut subject,
            } => {
                let boolean = self.operator_operand_reference(ValueType::plain(
                    semantic_vocabulary::ScalarType::Boolean,
                ));
                for arm in [first, second] {
                    let [pattern] = typed.statement_table.transition_patterns(arm.patterns) else {
                        unreachable!("checked by classify_dispatch_tail")
                    };
                    let crate::source_state::statement::TransitionGuardNode::When(guard) =
                        arm.guard
                    else {
                        unreachable!("checked by classify_dispatch_tail")
                    };
                    self.complete_contract_operator(id, local_scope, guard, [boolean; 2])?;
                    self.complete_contract_operator(
                        id,
                        local_scope,
                        pattern.pattern.condition,
                        [boolean; 2],
                    )?;
                }
                if let ExpressionNode::Name(path) = typed.expression_table.expression(subject)
                    && let Some((_, init)) = boolean_subjects
                        .iter()
                        .rev()
                        .find(|(symbol, _)| *symbol == path.symbol)
                {
                    subject = *init;
                }
                let condition = self.clause(id, local_scope, subject)?;
                let decided = proof_admission::closed_guard(&condition, &mut Default::default())
                    .map_err(|_| unsupported(budget_reason))?;
                if closed_only && decided.is_none() {
                    return Ok(Vec::new());
                }
                let mut arms = Vec::with_capacity(2);
                for (arm, selected) in [(first, first_value), (second, second_value)] {
                    if decided.is_some_and(|value| value != selected) {
                        continue;
                    }
                    let premise = if decided.is_some() {
                        None
                    } else if selected {
                        Some(condition.clone())
                    } else {
                        Some(negation(condition.clone()))
                    };
                    arms.push((DispatchTarget::Transition(arm.target), premise));
                }
                Ok(arms)
            }
            DispatchTail::GuardedChain { guarded, fallback } => {
                let mut prior_negations: Vec<Proposition> = Vec::new();
                let mut arms = Vec::with_capacity(guarded.len() + 1);
                let mut definitely_taken = false;
                for (arm, guard_expr, extra_pattern_cond) in guarded {
                    let saved_enclosing = self.enclosing_requires.len();
                    if !prior_negations.is_empty() {
                        self.enclosing_requires
                            .extend(prior_negations.iter().cloned());
                    }
                    let cond_result = (|| -> Checked<Proposition> {
                        if let Some((subject, expected_bool)) = boolean_pattern(typed, arm)
                            && let ExpressionNode::Name(path) =
                                typed.expression_table.expression(subject)
                            && let Some((_, init)) = boolean_subjects
                                .iter()
                                .rev()
                                .find(|(symbol, _)| *symbol == path.symbol)
                        {
                            let boolean = self.operator_operand_reference(ValueType::plain(
                                semantic_vocabulary::ScalarType::Boolean,
                            ));
                            self.complete_contract_operator(
                                id,
                                local_scope,
                                guard_expr,
                                [boolean; 2],
                            )?;
                            if let Some(extra) = extra_pattern_cond {
                                self.complete_contract_operator(
                                    id,
                                    local_scope,
                                    extra,
                                    [boolean; 2],
                                )?;
                            }
                            let inner = self.clause(id, local_scope, *init)?;
                            return Ok(if expected_bool {
                                inner
                            } else {
                                negation(inner)
                            });
                        }
                        let cond = self.clause(id, local_scope, guard_expr)?;
                        if let Some(extra) = extra_pattern_cond {
                            let _ = self.clause(id, local_scope, extra)?;
                        }
                        Ok(cond)
                    })();
                    if !prior_negations.is_empty() {
                        self.enclosing_requires.truncate(saved_enclosing);
                    }
                    let cond = cond_result?;
                    let decided = proof_admission::closed_guard(&cond, &mut Default::default())
                        .map_err(|_| unsupported(budget_reason))?;
                    match decided {
                        Some(false) => continue,
                        Some(true) => {
                            let premise = if prior_negations.is_empty() {
                                None
                            } else {
                                Some(crate::canonical::conjunction(prior_negations.clone(), id)?)
                            };
                            arms.push((DispatchTarget::Transition(arm.target), premise));
                            definitely_taken = true;
                            break;
                        }
                        None => {
                            if closed_only {
                                return Ok(Vec::new());
                            }
                            let mut clauses = Vec::with_capacity(prior_negations.len() + 1);
                            clauses.extend(prior_negations.iter().cloned());
                            clauses.push(cond.clone());
                            let premise = crate::canonical::conjunction(clauses, id)?;
                            arms.push((DispatchTarget::Transition(arm.target), Some(premise)));
                            prior_negations.push(negate_proposition_flat(cond, id)?);
                        }
                    }
                }
                if !definitely_taken {
                    let premise = if prior_negations.is_empty() {
                        None
                    } else {
                        Some(crate::canonical::conjunction(prior_negations, id)?)
                    };
                    arms.push((DispatchTarget::Transition(fallback.target), premise));
                }
                Ok(arms)
            }
            DispatchTail::StructuralChain(transitions) => self.collect_structural_dispatch_arms(
                id,
                local_scope,
                &transitions,
                closed_only,
                budget_reason,
            ),
        }
    }

    fn collect_structural_dispatch_arms(
        &mut self,
        id: MachineId,
        local_scope: &ClauseScope<'_>,
        transitions: &[&crate::source_state::statement::TableTransition],
        closed_only: bool,
        budget_reason: &'static str,
    ) -> Checked<Vec<(DispatchTarget, Option<semantic_vocabulary::Proposition>)>> {
        use crate::source_state::expression::{BinaryOperator, ExpressionNode};
        use crate::source_state::statement::TransitionGuardNode;
        use semantic_vocabulary::{Proposition, StructuralCaseSubject};

        let unsupported = |reason| refuse_at(id, Unserved::Contract(reason));
        let typed = self.typed;
        let subject_expr = transitions
            .iter()
            .find_map(
                |arm| match typed.statement_table.transition_patterns(arm.patterns) {
                    [p] if p.subject.is_valid() => Some(p.subject),
                    _ => None,
                },
            )
            .ok_or_else(|| {
                unsupported("predicate body is not an exhaustive Boolean or guarded dispatch")
            })?;
        for arm in transitions {
            if let [p] = typed.statement_table.transition_patterns(arm.patterns)
                && p.subject.is_valid()
                && !typed
                    .expression_table
                    .expressions_structurally_equal(p.subject, subject_expr)
            {
                return Err(unsupported(
                    "predicate body is not an exhaustive Boolean or guarded dispatch",
                ));
            }
        }
        let Some((root, path, value_type)) = self.projected(id, local_scope, subject_expr)? else {
            return Err(unsupported(
                "predicate body is not an exhaustive Boolean or guarded dispatch",
            ));
        };
        let Some(record) = self.opened(id, Some(value_type), Access::Read)? else {
            return Err(unsupported(
                "predicate body is not an exhaustive Boolean or guarded dispatch",
            ));
        };
        let dispatch_origin = crate::SourceOrigin::of(transitions[0].source_span);
        match self.data_type(id, record.record())?.shape {
            StorageShape::Sum(ref cases) if !cases.is_empty() => {
                struct DispatchCaseFailures {
                    case_count: usize,
                    head: Vec<u32>,
                    tail: Vec<u32>,
                    counts: Vec<usize>,
                    props: Vec<Proposition>,
                    next: Vec<u32>,
                }
                impl DispatchCaseFailures {
                    fn new(case_count: usize) -> Self {
                        Self {
                            case_count,
                            head: Vec::new(),
                            tail: Vec::new(),
                            counts: Vec::new(),
                            props: Vec::new(),
                            next: Vec::new(),
                        }
                    }
                    fn len(&self, case_index: usize) -> usize {
                        if self.counts.is_empty() {
                            0
                        } else {
                            self.counts[case_index]
                        }
                    }
                    fn push(&mut self, case_index: usize, prop: Proposition) {
                        if self.head.is_empty() {
                            self.head.resize(self.case_count, 0);
                            self.tail.resize(self.case_count, 0);
                            self.counts.resize(self.case_count, 0);
                        }
                        let node_id = (self.props.len() + 1) as u32;
                        self.props.push(prop);
                        self.next.push(0);
                        let prev_tail = self.tail[case_index];
                        if prev_tail == 0 {
                            self.head[case_index] = node_id;
                        } else {
                            self.next[(prev_tail - 1) as usize] = node_id;
                        }
                        self.tail[case_index] = node_id;
                        self.counts[case_index] += 1;
                    }
                    fn extend_into(&self, case_index: usize, destination: &mut Vec<Proposition>) {
                        if self.head.is_empty() {
                            return;
                        }
                        let mut cursor = self.head[case_index];
                        while cursor != 0 {
                            let slot = (cursor - 1) as usize;
                            destination.push(self.props[slot].clone());
                            cursor = self.next[slot];
                        }
                    }
                }
                let case_count = cases.len();
                let mut covered = vec![false; case_count];
                let mut case_failures = DispatchCaseFailures::new(case_count);
                let mut arms = Vec::with_capacity(transitions.len());

                for arm in transitions {
                    let arm_origin = crate::SourceOrigin::of(arm.source_span);
                    let named_case_from_pattern = |program: &mut Self| -> Checked<Option<usize>> {
                        match typed.statement_table.transition_patterns(arm.patterns) {
                            [p] if p.is_structural
                                || (p.pattern.head.is_valid()
                                    && !program.names_domain(&p.pattern)) =>
                            {
                                program
                                    .case_pattern(id, record, &p.pattern, arm_origin)
                                    .map(Some)
                            }
                            [p] if !p.is_structural && p.pattern.condition.is_valid() => {
                                if let ExpressionNode::Binary(bin) =
                                    typed.expression_table.expression(p.pattern.condition)
                                    && bin.operator == BinaryOperator::Equal
                                    && let Some(case_sym) = program
                                        .named_case(bin.right)
                                        .or_else(|| program.named_case(bin.left))
                                {
                                    let case = program.case_position(id, record, case_sym)?;
                                    if !program.source(id, record.record())?.cases[case]
                                        .1
                                        .is_empty()
                                    {
                                        return Err(crate::reject(
                                            id,
                                            arm_origin,
                                            "case pattern requires its payload fields",
                                        ));
                                    }
                                    return Ok(Some(case));
                                }
                                Ok(None)
                            }
                            _ => Ok(None),
                        }
                    };
                    if let Some(case) = named_case_from_pattern(self)? {
                        if covered[case] {
                            continue;
                        }
                        let membership = Proposition::StructuralCaseMembership {
                            subject: StructuralCaseSubject::new(root, path.clone()),
                            case: self.data_type(id, record.record())?.cases()[case].id,
                        };
                        let TransitionGuardNode::When(guard_expr) = arm.guard else {
                            return Err(unsupported(
                                "predicate body is not an exhaustive Boolean or guarded dispatch",
                            ));
                        };
                        let failure_count = case_failures.len(case);
                        let has_failures = failure_count > 0;
                        let saved = self.enclosing_requires.len();
                        if has_failures {
                            case_failures.extend_into(case, &mut self.enclosing_requires);
                        }
                        let full_cond = self.clause(id, local_scope, guard_expr);
                        if has_failures {
                            self.enclosing_requires.truncate(saved);
                        }
                        let full_cond = full_cond?;

                        let mut extra_parts = Vec::new();
                        match &full_cond {
                            Proposition::Conjunction(parts) => {
                                for part in parts {
                                    if *part != membership && *part != Proposition::Truth {
                                        extra_parts.push(part.clone());
                                    }
                                }
                            }
                            other if *other != membership && *other != Proposition::Truth => {
                                extra_parts.push(other.clone());
                            }
                            _ => {}
                        }
                        if !extra_parts.is_empty() {
                            let extra_prop =
                                crate::canonical::conjunction(extra_parts.clone(), id)?;
                            let decided =
                                proof_admission::closed_guard(&extra_prop, &mut Default::default())
                                    .map_err(|_| unsupported(budget_reason))?;
                            if decided == Some(false) {
                                continue;
                            }
                            if decided == Some(true) {
                                extra_parts.clear();
                            }
                        }
                        if closed_only {
                            return Ok(Vec::new());
                        }
                        let mut premise_parts =
                            Vec::with_capacity(1 + failure_count + extra_parts.len());
                        premise_parts.push(membership);
                        case_failures.extend_into(case, &mut premise_parts);
                        premise_parts.extend(extra_parts.iter().cloned());
                        let premise = crate::canonical::conjunction(premise_parts, id)?;
                        arms.push((DispatchTarget::Transition(arm.target), Some(premise)));
                        if extra_parts.is_empty() {
                            covered[case] = true;
                        } else {
                            let extra_prop = crate::canonical::conjunction(extra_parts, id)?;
                            case_failures.push(case, negate_proposition_flat(extra_prop, id)?);
                        }
                    } else if is_ordinary_fallback_arm(typed, arm)
                        || matches!(
                            typed.statement_table.transition_patterns(arm.patterns),
                            [] | [_] if matches!(arm.guard, TransitionGuardNode::When(_))
                        )
                    {
                        for (case, is_covered) in covered.iter_mut().enumerate() {
                            if *is_covered {
                                continue;
                            }
                            let membership = Proposition::StructuralCaseMembership {
                                subject: StructuralCaseSubject::new(root, path.clone()),
                                case: self.data_type(id, record.record())?.cases()[case].id,
                            };
                            let mut premise_parts = Vec::with_capacity(2 + case_failures.len(case));
                            premise_parts.push(membership);
                            case_failures.extend_into(case, &mut premise_parts);
                            if let TransitionGuardNode::When(guard_expr) = arm.guard {
                                let saved = self.enclosing_requires.len();
                                self.enclosing_requires
                                    .extend(premise_parts.iter().cloned());
                                let guard = self.clause(id, local_scope, guard_expr);
                                self.enclosing_requires.truncate(saved);
                                let guard = guard?;
                                let decided =
                                    proof_admission::closed_guard(&guard, &mut Default::default())
                                        .map_err(|_| unsupported(budget_reason))?;
                                match decided {
                                    Some(false) => continue,
                                    Some(true) => *is_covered = true,
                                    None => {
                                        if guard != Proposition::Truth {
                                            premise_parts.push(guard.clone());
                                            case_failures
                                                .push(case, negate_proposition_flat(guard, id)?);
                                        } else {
                                            *is_covered = true;
                                        }
                                    }
                                }
                            } else {
                                *is_covered = true;
                            }
                            if closed_only {
                                return Ok(Vec::new());
                            }
                            let premise = crate::canonical::conjunction(premise_parts, id)?;
                            arms.push((DispatchTarget::Transition(arm.target), Some(premise)));
                        }
                    } else {
                        return Err(unsupported(
                            "predicate body is not an exhaustive Boolean or guarded dispatch",
                        ));
                    }
                }
                if covered.contains(&false) {
                    return Err(crate::reject(
                        id,
                        dispatch_origin,
                        "predicate dispatch must be exhaustive",
                    ));
                }
                Ok(arms)
            }
            StorageShape::Record(_) => {
                let mut prior_negations: Vec<Proposition> = Vec::new();
                let mut arms = Vec::with_capacity(transitions.len());
                let mut exhaustive = false;

                for arm in transitions {
                    let arm_origin = crate::SourceOrigin::of(arm.source_span);
                    let unconditional = match typed
                        .statement_table
                        .transition_patterns(arm.patterns)
                    {
                        [p] if p.is_structural
                            || (p.pattern.head.is_valid() && !self.names_domain(&p.pattern)) =>
                        {
                            self.check_record_pattern(id, record, &p.pattern, arm_origin)?;
                            !arm.has_row_guard && !self.has_pattern_predicate(&p.pattern)
                        }
                        _ if is_ordinary_fallback_arm(typed, arm) => true,
                        [] | [_] if matches!(arm.guard, TransitionGuardNode::When(_)) => false,
                        _ => {
                            return Err(unsupported(
                                "predicate body is not an exhaustive Boolean or guarded dispatch",
                            ));
                        }
                    };
                    if unconditional {
                        let premise = if prior_negations.is_empty() {
                            None
                        } else {
                            Some(crate::canonical::conjunction(prior_negations, id)?)
                        };
                        arms.push((DispatchTarget::Transition(arm.target), premise));
                        exhaustive = true;
                        break;
                    }
                    let TransitionGuardNode::When(guard_expr) = arm.guard else {
                        return Err(unsupported(
                            "predicate body is not an exhaustive Boolean or guarded dispatch",
                        ));
                    };
                    let saved = self.enclosing_requires.len();
                    if !prior_negations.is_empty() {
                        self.enclosing_requires
                            .extend(prior_negations.iter().cloned());
                    }
                    let cond = self.clause(id, local_scope, guard_expr);
                    if !prior_negations.is_empty() {
                        self.enclosing_requires.truncate(saved);
                    }
                    let cond = cond?;
                    let decided = proof_admission::closed_guard(&cond, &mut Default::default())
                        .map_err(|_| unsupported(budget_reason))?;
                    match decided {
                        Some(false) => continue,
                        Some(true) => {
                            let premise = if prior_negations.is_empty() {
                                None
                            } else {
                                Some(crate::canonical::conjunction(prior_negations, id)?)
                            };
                            arms.push((DispatchTarget::Transition(arm.target), premise));
                            exhaustive = true;
                            break;
                        }
                        None => {
                            if closed_only {
                                return Ok(Vec::new());
                            }
                            let mut clauses = Vec::with_capacity(prior_negations.len() + 1);
                            clauses.extend(prior_negations.iter().cloned());
                            clauses.push(cond.clone());
                            let premise = crate::canonical::conjunction(clauses, id)?;
                            arms.push((DispatchTarget::Transition(arm.target), Some(premise)));
                            prior_negations.push(negate_proposition_flat(cond, id)?);
                        }
                    }
                }
                if !exhaustive {
                    return Err(crate::reject(
                        id,
                        dispatch_origin,
                        "predicate dispatch must be exhaustive",
                    ));
                }
                Ok(arms)
            }
            _ => Err(unsupported(
                "predicate body is not an exhaustive Boolean or guarded dispatch",
            )),
        }
    }
}

fn negate_proposition_flat(
    mut prop: semantic_vocabulary::Proposition,
    id: MachineId,
) -> Checked<semantic_vocabulary::Proposition> {
    use semantic_vocabulary::Proposition;
    let negation = crate::read::clauses::contracts::negated;
    let Proposition::Conjunction(parts) = &mut prop else {
        return Ok(negation(prop));
    };
    let parts = std::mem::take(parts);
    let mut flattened = Vec::with_capacity(parts.len());
    for part in parts {
        let mut neg = negation(part);
        if let Proposition::Disjunction(inner) = &mut neg {
            flattened.extend(std::mem::take(inner));
        } else {
            flattened.push(neg);
        }
    }
    crate::canonical::disjunction(flattened, id)
}

enum DispatchTarget {
    Expression(crate::source_state::expression::ExpressionHandle),
    Transition(crate::source_state::statement::TransitionTargetHandle),
}

enum DispatchTail<'a> {
    Expression(crate::source_state::expression::ExpressionHandle),
    SingleTransition(&'a crate::source_state::statement::TableTransition),
    BooleanPair {
        first: &'a crate::source_state::statement::TableTransition,
        first_value: bool,
        second: &'a crate::source_state::statement::TableTransition,
        second_value: bool,
        subject: crate::source_state::expression::ExpressionHandle,
    },
    GuardedChain {
        guarded: Vec<(
            &'a crate::source_state::statement::TableTransition,
            crate::source_state::expression::ExpressionHandle,
            Option<crate::source_state::expression::ExpressionHandle>,
        )>,
        fallback: &'a crate::source_state::statement::TableTransition,
    },
    StructuralChain(Vec<&'a crate::source_state::statement::TableTransition>),
}

fn boolean_pattern(
    typed: &crate::source_state::TypedTrees,
    arm: &crate::source_state::statement::TableTransition,
) -> Option<(crate::source_state::expression::ExpressionHandle, bool)> {
    use crate::source_state::expression::{BinaryOperator, ExpressionNode};
    use crate::source_state::statement::{TransitionExit, TransitionGuardNode};

    let [p] = typed.statement_table.transition_patterns(arm.patterns) else {
        return None;
    };
    if arm.exit != TransitionExit::Ordinary
        || arm.has_row_guard
        || arm.continuation.is_valid()
        || !arm.proof_selectors.is_empty()
        || p.is_structural
        || !p.pattern.fields.is_empty()
        || p.pattern.guard.is_valid()
        || !p.pattern.proof_selectors.is_empty()
        || p.pattern.head.is_valid()
        || !p.pattern.condition.is_valid()
        || p.pattern.application_type.is_valid()
    {
        return None;
    }
    let ExpressionNode::Binary(binary) = typed.expression_table.expression(p.pattern.condition)
    else {
        return None;
    };
    let TransitionGuardNode::When(guard) = arm.guard else {
        return None;
    };
    if binary.operator != BinaryOperator::Equal
        || !typed
            .expression_table
            .expressions_structurally_equal(binary.left, p.subject)
        || !typed
            .expression_table
            .expressions_structurally_equal(guard, p.pattern.condition)
    {
        return None;
    }
    match typed.expression_table.expression(binary.right) {
        ExpressionNode::Boolean(b) => Some((p.subject, *b)),
        _ => None,
    }
}

fn is_ordinary_fallback_arm(
    typed: &crate::source_state::TypedTrees,
    arm: &crate::source_state::statement::TableTransition,
) -> bool {
    use crate::source_state::statement::{TransitionExit, TransitionGuardNode};

    if arm.exit != TransitionExit::Ordinary
        || arm.has_row_guard
        || arm.continuation.is_valid()
        || !arm.proof_selectors.is_empty()
        || arm.guard != TransitionGuardNode::Always
        || !arm.target.is_valid()
    {
        return false;
    }
    match typed.statement_table.transition_patterns(arm.patterns) {
        [] => true,
        [p] => {
            !p.is_structural
                && p.pattern.fields.is_empty()
                && !p.pattern.guard.is_valid()
                && p.pattern.proof_selectors.is_empty()
                && !p.pattern.head.is_valid()
                && !p.pattern.condition.is_valid()
                && !p.pattern.application_type.is_valid()
        }
        _ => false,
    }
}

fn ordinary_when_arm(
    typed: &crate::source_state::TypedTrees,
    arm: &crate::source_state::statement::TableTransition,
) -> Option<(
    crate::source_state::expression::ExpressionHandle,
    Option<crate::source_state::expression::ExpressionHandle>,
)> {
    use crate::source_state::statement::{TransitionExit, TransitionGuardNode};

    if arm.exit != TransitionExit::Ordinary
        || arm.continuation.is_valid()
        || !arm.proof_selectors.is_empty()
        || !arm.target.is_valid()
    {
        return None;
    }
    let TransitionGuardNode::When(guard) = arm.guard else {
        return None;
    };
    match typed.statement_table.transition_patterns(arm.patterns) {
        [] => Some((guard, None)),
        [p] if !p.is_structural
            && p.pattern.fields.is_empty()
            && !p.pattern.guard.is_valid()
            && p.pattern.proof_selectors.is_empty()
            && !p.pattern.head.is_valid()
            && !p.pattern.application_type.is_valid() =>
        {
            if arm.has_row_guard {
                return Some((guard, None));
            }
            if p.pattern.condition.is_valid()
                && typed
                    .expression_table
                    .expressions_structurally_equal(guard, p.pattern.condition)
            {
                let extra = (p.pattern.condition != guard).then_some(p.pattern.condition);
                Some((guard, extra))
            } else {
                None
            }
        }
        _ => None,
    }
}

fn classify_dispatch_tail<'a>(
    typed: &crate::source_state::TypedTrees,
    statements: &'a [crate::source_state::statement::StatementNode],
) -> Option<(
    &'a [crate::source_state::statement::StatementNode],
    DispatchTail<'a>,
)> {
    use crate::source_state::statement::{StatementNode, TransitionExit};

    let split = statements
        .iter()
        .position(|statement| !matches!(statement, StatementNode::LocalData(_)))?;
    let (locals, tail) = statements.split_at(split);
    if let [StatementNode::Expression(expr)] = tail {
        return Some((locals, DispatchTail::Expression(*expr)));
    }
    if let [StatementNode::Transition(arm)] = tail
        && is_ordinary_fallback_arm(typed, arm)
    {
        return Some((locals, DispatchTail::SingleTransition(arm)));
    }
    if let [
        StatementNode::Transition(first),
        StatementNode::Transition(second),
    ] = tail
        && let Some(((subject, first_value), (s2, second_value))) =
            boolean_pattern(typed, first).zip(boolean_pattern(typed, second))
        && first_value != second_value
        && typed
            .expression_table
            .expressions_structurally_equal(subject, s2)
    {
        return Some((
            locals,
            DispatchTail::BooleanPair {
                first,
                first_value,
                second,
                second_value,
                subject,
            },
        ));
    }
    if let [rest @ .., StatementNode::Transition(fallback)] = tail
        && !rest.is_empty()
        && is_ordinary_fallback_arm(typed, fallback)
    {
        let mut guarded = Vec::with_capacity(rest.len());
        let mut all_when = true;
        for statement in rest {
            if let StatementNode::Transition(arm) = statement
                && let Some((guard, extra)) = ordinary_when_arm(typed, arm)
            {
                guarded.push((arm, guard, extra));
            } else {
                all_when = false;
                break;
            }
        }
        if all_when {
            return Some((locals, DispatchTail::GuardedChain { guarded, fallback }));
        }
    }
    if !tail.is_empty()
        && tail.iter().all(|statement| {
            matches!(
                statement,
                StatementNode::Transition(arm)
                    if arm.exit == TransitionExit::Ordinary
                        && !arm.continuation.is_valid()
                        && arm.proof_selectors.is_empty()
                        && arm.target.is_valid()
                        && typed.statement_table.transition_patterns(arm.patterns).len() <= 1
            )
        })
    {
        let transitions = tail
            .iter()
            .map(|statement| match statement {
                StatementNode::Transition(arm) => arm,
                _ => unreachable!("checked above"),
            })
            .collect();
        return Some((locals, DispatchTail::StructuralChain(transitions)));
    }
    None
}
