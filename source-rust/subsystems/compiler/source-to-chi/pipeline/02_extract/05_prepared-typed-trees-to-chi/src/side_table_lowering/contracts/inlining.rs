// Inlined contract machine calls, float-meaning and record identity propositions, and fixed-byte predicate lowering.

use super::*;

// Permits dropping an unguarded `crashes? <cause>` on a private generic wrapper
// only when every specialized static callback omits `<cause>` and the wrapper's
// own body contains no direct `crash <cause>` transition.
pub(super) fn can_narrow_generic_callback_crash(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    state: Option<&State>,
    cause: syntax_trees::item::CrashCause,
) -> bool {
    let mut found_callback = false;
    for &(_, ty_id) in &scope.type_param_bindings {
        let raw = ty_id.raw();
        if (raw & 0x4000_0000) == 0 {
            continue;
        }
        let Some(callback_machine) = static_callback(context, raw) else {
            return false;
        };
        found_callback = true;
        let callback_declares_cause = context
            .syntax
            .items
            .capability_contracts(callback_machine.contracts)
            .iter()
            .any(|contract| {
                matches!(
                    contract.kind,
                    CapabilityContractKind::Crashes { cause: c, .. } if c == cause
                )
            });
        if callback_declares_cause {
            return false;
        }
    }
    if !found_callback {
        return false;
    }
    // Only narrow when the specialized machine's own body does not directly `crash <cause>`.
    if let Some(state_node) = state {
        for &stmt_handle in context.syntax.items.statements(state_node.statements) {
            if let StatementNode::Transition(transition_handle) =
                context.syntax.statements.statement(stmt_handle)
                && matches!(
                    context.syntax.statements.transition(*transition_handle).exit,
                    TransitionExit::Crash(c) if c == cause
                )
            {
                return false;
            }
        }
    }
    true
}

fn record_inline_machine_requires(
    context: &SideTableContext<'_>,
    caller_scope: &ClauseScope<'_>,
    inlined_scope: &ClauseScope<'_>,
    machine: &Machine,
    state: &State,
    call_expression: ExpressionHandle,
    out: &mut Vec<terminal_check_tables::program::ClauseCall>,
) -> Checked<()> {
    let source =
        crate::SourceOrigin::of(context.syntax.expressions.source_span(call_expression)).span();
    for contract in context
        .syntax
        .items
        .capability_contracts(machine.contracts)
        .iter()
        .chain(context.syntax.items.capability_contracts(state.contracts))
    {
        if contract.kind != CapabilityContractKind::Requires {
            continue;
        }
        for fact in context.syntax.items.proof_facts(contract.facts) {
            let mut req_clauses = Vec::new();
            lower_proof_fact(context, inlined_scope, fact.clone(), &mut req_clauses)?;
            for requirement in req_clauses {
                out.push(terminal_check_tables::program::ClauseCall {
                    premises: caller_scope.premises.clone(),
                    requirement,
                    at_completion: caller_scope.at_completion,
                    source,
                });
            }
        }
    }
    Ok(())
}

fn resolved_inline_mathematical_definition<'a>(
    context: &'a SideTableContext<'a>,
    scope: &ClauseScope<'_>,
    call_expression: ExpressionHandle,
    call: &syntax_trees::expression::TableCallExpression,
) -> Option<&'a syntax_trees::item::MathematicalDefinition> {
    let is_math_def = |symbol: &symbol_resolved_trees::side_table::SymbolId| {
        context
            .resolved
            .mathematical_definitions
            .iter()
            .any(|(candidate, _)| candidate == symbol)
    };
    let math_symbol = context
        .dense_index
        .expression_slot(call_expression)
        .and_then(|slot| context.typed.call_target_for_expression(slot))
        .and_then(symbol_resolved_trees::side_table::SymbolId::new)
        .filter(is_math_def)
        .or_else(|| {
            context
                .resolved
                .expression_symbol(context.dense_index, call_expression)
                .filter(is_math_def)
        })
        .or_else(|| {
            call.callee
                .is_valid()
                .then(|| {
                    context
                        .resolved
                        .expression_symbol(context.dense_index, call.callee)
                })
                .flatten()
                .filter(is_math_def)
        })
        .or_else(|| {
            let name = if !call.target.as_str(context.syntax).is_empty() {
                call.target.as_str(context.syntax)
            } else if call.callee.is_valid()
                && let ExpressionNode::Name { members, .. } =
                    context.syntax.expressions.expression(call.callee)
                && let [ident] = context.syntax.expressions.identifier_path_members(*members)
            {
                ident.as_str(context.syntax)
            } else {
                return None;
            };
            scope
                .relation_bindings
                .iter()
                .rev()
                .find_map(|(bound_name, sym)| (bound_name.as_ref() == name).then_some(*sym))
        })?;
    let &(_, handle) = context
        .resolved
        .mathematical_definitions
        .iter()
        .find(|(candidate, _)| *candidate == math_symbol)?;
    Some(context.syntax.items.mathematical_definition(handle))
}

fn record_inline_definition_requires(
    context: &SideTableContext<'_>,
    caller_scope: &ClauseScope<'_>,
    inlined_scope: &ClauseScope<'_>,
    definition: &syntax_trees::item::MathematicalDefinition,
    call_expression: ExpressionHandle,
    out: &mut Vec<terminal_check_tables::program::ClauseCall>,
) -> Checked<()> {
    let source =
        crate::SourceOrigin::of(context.syntax.expressions.source_span(call_expression)).span();
    for contract in context
        .syntax
        .items
        .capability_contracts(definition.contracts)
    {
        if contract.kind != CapabilityContractKind::Requires {
            continue;
        }
        for fact in context.syntax.items.proof_facts(contract.facts) {
            let mut req_clauses = Vec::new();
            lower_proof_fact(context, inlined_scope, fact.clone(), &mut req_clauses)?;
            for requirement in req_clauses {
                out.push(terminal_check_tables::program::ClauseCall {
                    premises: caller_scope.premises.clone(),
                    requirement,
                    at_completion: caller_scope.at_completion,
                    source,
                });
            }
        }
    }
    Ok(())
}

pub(super) fn collect_clause_calls_in_fact(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    fact: &ProofFact,
    out: &mut Vec<terminal_check_tables::program::ClauseCall>,
) -> Checked<()> {
    let ProofFact::Expression(expr) = fact else {
        return Ok(());
    };
    collect_clause_calls_in_expr(context, scope, *expr, out)
}

fn collect_clause_calls_in_expr(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expression: ExpressionHandle,
    out: &mut Vec<terminal_check_tables::program::ClauseCall>,
) -> Checked<()> {
    match context.syntax.expressions.expression(expression).clone() {
        ExpressionNode::Binary(bin) => match bin.operator {
            BinaryOperator::And => {
                collect_clause_calls_in_expr(context, scope, bin.left, out)?;
                let left = lower_proposition(context, scope, bin.left)?;
                if !matches!(left, Proposition::Falsehood) {
                    let mut right_scope = if let Some(case_id) = active_case_from_proposition(&left)
                    {
                        scope.with_active_case(case_id)
                    } else {
                        scope.clone()
                    };
                    let mut left_premises = left;
                    push_flattened_proposition(&mut left_premises, &mut right_scope.premises);
                    collect_clause_calls_in_expr(context, &right_scope, bin.right, out)?;
                }
            }
            BinaryOperator::Or => {
                collect_clause_calls_in_expr(context, scope, bin.left, out)?;
                let left = lower_proposition(context, scope, bin.left)?;
                let mut right_scope = scope.clone();
                let mut negated_left = negate_proposition_for_premise(&left);
                push_flattened_proposition(&mut negated_left, &mut right_scope.premises);
                collect_clause_calls_in_expr(context, &right_scope, bin.right, out)?;
            }
            BinaryOperator::Divide => {
                collect_clause_calls_in_expr(context, scope, bin.left, out)?;
                collect_clause_calls_in_expr(context, scope, bin.right, out)?;
                if !scope.at_completion && is_integer_math_expr(context, scope, expression) {
                    let right_math = lower_rational_math_term(context, scope, bin.right)?;
                    let closed_nonzero = eval_closed_math_int(&right_math.numerator)
                        .is_some_and(|value| !value.is_zero());
                    if !closed_nonzero {
                        let zero = IntegerMathTerm::literal(IntegerValue::Unsigned(0));
                        let source = crate::SourceOrigin::of(
                            context.syntax.expressions.source_span(expression),
                        )
                        .span();
                        let requirement = lower_integer_math_comparison(
                            scope.machine_id,
                            BinaryOperator::NotEqual,
                            right_math.numerator,
                            zero,
                        )?;
                        out.push(terminal_check_tables::program::ClauseCall {
                            premises: scope.premises.clone(),
                            requirement,
                            at_completion: false,
                            source,
                        });
                    }
                }
            }
            _ => {
                collect_clause_calls_in_expr(context, scope, bin.left, out)?;
                collect_clause_calls_in_expr(context, scope, bin.right, out)?;
            }
        },
        ExpressionNode::Unary(unary) => {
            collect_clause_calls_in_expr(context, scope, unary.operand, out)?;
        }
        ExpressionNode::Cast(cast_handle) => {
            collect_clause_calls_in_expr(
                context,
                scope,
                context.syntax.expressions.cast(cast_handle).value,
                out,
            )?;
        }
        ExpressionNode::Call(call) => {
            let arguments = context
                .syntax
                .expressions
                .expression_handles(call.arguments)
                .to_vec();
            for argument in &arguments {
                collect_clause_calls_in_expr(context, scope, *argument, out)?;
            }
            if let Some(definition) =
                resolved_inline_mathematical_definition(context, scope, expression, &call)
            {
                let parameters: Vec<Arc<str>> = context
                    .syntax
                    .items
                    .mathematical_parameters(definition.parameters)
                    .iter()
                    .map(|&param_handle| {
                        Arc::from(
                            context
                                .syntax
                                .items
                                .mathematical_parameter(param_handle)
                                .name
                                .as_str(context.syntax),
                        )
                    })
                    .collect();
                if parameters.len() == arguments.len() {
                    let bindings = parameters
                        .into_iter()
                        .zip(arguments.iter().copied())
                        .collect();
                    if let Some(mut inlined_scope) = scope.push_arg_substitutions(bindings) {
                        bind_definition_constants(
                            context,
                            scope,
                            &mut inlined_scope,
                            definition.type_parameters,
                            &call,
                        )?;
                        bind_definition_type_params(
                            context,
                            scope,
                            &mut inlined_scope,
                            definition.type_parameters,
                            &call,
                        );
                        record_inline_definition_requires(
                            context,
                            scope,
                            &inlined_scope,
                            definition,
                            expression,
                            out,
                        )?;
                    }
                }
            } else if let Some(machine) = resolved_inline_machine(
                context,
                scope.conformance,
                scope.spec_type_args,
                expression,
                &call,
            ) && let [entry] = context.syntax.items.state_handles(machine.states)
            {
                let state = context.syntax.items.state(*entry);
                let parameters = inline_parameter_names(context, state);
                if parameters.len() == arguments.len() {
                    let bindings = parameters
                        .into_iter()
                        .zip(arguments.iter().copied())
                        .collect();
                    if let Some(inlined_scope) = scope.push_arg_substitutions(bindings) {
                        record_inline_machine_requires(
                            context,
                            scope,
                            &inlined_scope,
                            machine,
                            state,
                            expression,
                            out,
                        )?;
                    }
                }
            }
        }
        ExpressionNode::Member(member_handle) => {
            let member = context.syntax.expressions.member(member_handle);
            let mut member_chain = vec![member.member.as_str(context.syntax)];
            let mut root_expression = member.receiver;
            while let ExpressionNode::Member(inner_handle) =
                context.syntax.expressions.expression(root_expression)
            {
                let inner = context.syntax.expressions.member(*inner_handle);
                member_chain.push(inner.member.as_str(context.syntax));
                root_expression = inner.receiver;
            }
            member_chain.reverse();
            if resolve_inline_struct_field_chain(
                context,
                scope,
                root_expression,
                &member_chain,
                Some(out),
            )?
            .is_none()
            {
                collect_clause_calls_in_expr(context, scope, member.receiver, out)?;
            }
        }
        ExpressionNode::Match(match_expr) => {
            use syntax_trees::expression::MatchPattern;
            let captures = context.syntax.expressions.match_captures(match_expr);
            if captures.len() == 1 {
                let subject_expression = context
                    .syntax
                    .expressions
                    .match_subject(captures[0])
                    .subject;
                collect_clause_calls_in_expr(context, scope, subject_expression, out)?;
                if let Ok(subject) =
                    lower_contract_match_subject(context, scope, subject_expression)
                {
                    let mut prior_conditions = Vec::new();
                    for arm in context.syntax.expressions.match_arms(match_expr.arms) {
                        let patterns = context.syntax.expressions.match_patterns(arm.patterns);
                        if patterns.len() > 1 {
                            continue;
                        }
                        let mut arm_scope = scope.clone();
                        let mut arm_unreachable = false;
                        for prior in &prior_conditions {
                            let mut negated = negate_proposition_for_premise(prior);
                            if matches!(negated, Proposition::Falsehood) {
                                arm_unreachable = true;
                            }
                            push_flattened_proposition(&mut negated, &mut arm_scope.premises);
                        }
                        match patterns.first() {
                            Some(MatchPattern::Value(val_expr)) => {
                                collect_clause_calls_in_expr(context, &arm_scope, *val_expr, out)?;
                                if let Ok(matched) = lower_contract_match_pattern(
                                    context, &arm_scope, &subject, *val_expr,
                                ) {
                                    prior_conditions.push(matched.clone());
                                    if matches!(matched, Proposition::Falsehood) {
                                        arm_unreachable = true;
                                    }
                                    push_flattened_proposition(
                                        &mut matched.clone(),
                                        &mut arm_scope.premises,
                                    );
                                }
                            }
                            Some(MatchPattern::Wildcard) | None => {}
                            Some(MatchPattern::Destructure(_)) => continue,
                        }
                        if arm_unreachable {
                            continue;
                        }
                        if arm.guard.is_valid() {
                            collect_clause_calls_in_expr(context, &arm_scope, arm.guard, out)?;
                            if let Ok(mut guard) = lower_proposition(context, &arm_scope, arm.guard)
                            {
                                if matches!(guard, Proposition::Falsehood) {
                                    continue;
                                }
                                push_flattened_proposition(&mut guard, &mut arm_scope.premises);
                            }
                        }
                        collect_clause_calls_in_expr(context, &arm_scope, arm.value, out)?;
                    }
                }
            }
        }
        ExpressionNode::Block(_)
        | ExpressionNode::SavedSubject(_)
        | ExpressionNode::ArrayLiteral(_)
        | ExpressionNode::Atomic(_)
        | ExpressionNode::Boolean(_)
        | ExpressionNode::Float(_)
        | ExpressionNode::UndeterminedNaN(_)
        | ExpressionNode::Indexed(_)
        | ExpressionNode::Integer(_)
        | ExpressionNode::Membership(_)
        | ExpressionNode::Borrow(_)
        | ExpressionNode::Name { .. }
        | ExpressionNode::Range(_)
        | ExpressionNode::RequirementBinding(_)
        | ExpressionNode::StructLiteral(_)
        | ExpressionNode::String(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::ZeroValue(_) => {}
    }
    Ok(())
}

fn resolve_inline_struct_field_chain<'a>(
    context: &'a SideTableContext<'a>,
    scope: &ClauseScope<'a>,
    receiver_expression: ExpressionHandle,
    member_names: &[&str],
    mut clause_calls_out: Option<&mut Vec<terminal_check_tables::program::ClauseCall>>,
) -> Checked<Option<(ClauseScope<'a>, ExpressionHandle)>> {
    let mut current_scope = scope.clone();
    let mut current_expression = receiver_expression;
    for &field_name in member_names {
        let Some(call) = context
            .syntax
            .expressions
            .call_if_present(current_expression)
        else {
            return Ok(None);
        };
        let Some(InlineBody {
            parameters: params,
            expression: body_expr,
            generics,
        }) = resolve_inline_callable_body(context, &current_scope, current_expression, call)
        else {
            return Ok(None);
        };
        let ExpressionNode::StructLiteral(struct_lit_handle) =
            context.syntax.expressions.expression(body_expr)
        else {
            return Ok(None);
        };
        let struct_lit = context
            .syntax
            .expressions
            .struct_literal(*struct_lit_handle);
        let field_expression = context
            .syntax
            .expressions
            .struct_fields(struct_lit.fields)
            .iter()
            .find_map(|field| {
                (field.name.as_str(context.syntax) == field_name).then_some(field.value)
            });
        let Some(field_expression) = field_expression else {
            return Ok(None);
        };
        let arguments = context
            .syntax
            .expressions
            .expression_handles(call.arguments);
        if params.len() != arguments.len() {
            return Ok(None);
        }
        let bindings: Vec<(Arc<str>, ExpressionHandle)> =
            params.into_iter().zip(arguments.iter().copied()).collect();
        let Some(mut inlined_scope) = current_scope.push_arg_substitutions(bindings) else {
            return Ok(None);
        };
        bind_definition_constants(context, &current_scope, &mut inlined_scope, generics, call)?;
        bind_definition_type_params(context, &current_scope, &mut inlined_scope, generics, call);
        if let Some(out) = clause_calls_out.as_deref_mut() {
            if let Some(definition) = resolved_inline_mathematical_definition(
                context,
                &current_scope,
                current_expression,
                call,
            ) {
                record_inline_definition_requires(
                    context,
                    &current_scope,
                    &inlined_scope,
                    definition,
                    current_expression,
                    out,
                )?;
            } else if let Some(machine) = resolved_inline_machine(
                context,
                current_scope.conformance,
                current_scope.spec_type_args,
                current_expression,
                call,
            ) && let [entry] = context.syntax.items.state_handles(machine.states)
            {
                let state = context.syntax.items.state(*entry);
                record_inline_machine_requires(
                    context,
                    &current_scope,
                    &inlined_scope,
                    machine,
                    state,
                    current_expression,
                    out,
                )?;
            }
        }
        current_scope = inlined_scope;
        current_expression = field_expression;
    }
    Ok(Some((current_scope, current_expression)))
}

pub(super) fn try_lower_inline_call_struct_member(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    receiver_expression: ExpressionHandle,
    member_name: &str,
    expected_scalar: Option<ScalarType>,
) -> Checked<Option<(ScalarTerm, ScalarType)>> {
    let mut member_chain = vec![member_name];
    let mut root_expression = receiver_expression;
    while let ExpressionNode::Member(inner_handle) =
        context.syntax.expressions.expression(root_expression)
    {
        let inner = context.syntax.expressions.member(*inner_handle);
        member_chain.push(inner.member.as_str(context.syntax));
        root_expression = inner.receiver;
    }
    member_chain.reverse();
    let Some((inlined_scope, field_expr)) =
        resolve_inline_struct_field_chain(context, scope, root_expression, &member_chain, None)?
    else {
        return Ok(None);
    };
    lower_scalar_term(context, &inlined_scope, field_expr, expected_scalar).map(Some)
}

pub(in super::super) fn resolved_inline_machine<'a>(
    context: &'a SideTableContext<'a>,
    conformance: Option<syntax_trees::item::ItemHandle>,
    spec_type_arguments: &[u32],
    call_expression: ExpressionHandle,
    call: &syntax_trees::expression::TableCallExpression,
) -> Option<&'a Machine> {
    // Typing selects an overload after name resolution. Inline the same
    // declaration as the executable call, including its exact operand widths.
    if let Some(slot) = context.dense_index.expression_slot(call_expression)
        && let Some(symbol) = context.typed.call_target_for_expression(slot)
        && let Some(item) = context.item_for_symbol(symbol)
        && let Item::Machine(machine) = context.syntax.items.item(item)
    {
        // An abstract operand (such as the result of a generic machine)
        // only selects a concrete overload after specialization.
        let arguments = context
            .syntax
            .expressions
            .expression_handles(call.arguments);
        if !spec_type_arguments.is_empty()
            && let Some(selected) = symbol_resolved_trees::side_table::SymbolId::new(symbol)
            && let Some(overload) = context.resolved.machine_overload(selected)
            && arguments.iter().any(|&argument| {
                context
                    .effective_expression_type(None, argument)
                    .is_some_and(|ty| {
                        context.typed.type_pool.kind(ty)
                            == Some(typed_trees::side_table::TypeKind::GenericParam)
                    })
            })
        {
            let mut matches = context
                .resolved
                .machine_overloads
                .iter()
                .filter(|entry| entry.group == overload.group)
                .filter_map(|entry| {
                    let item = context.item_for_symbol(entry.machine_symbol.raw())?;
                    let Item::Machine(candidate) = context.syntax.items.item(item) else {
                        return None;
                    };
                    let state = context.syntax.items.state(
                        *context
                            .syntax
                            .items
                            .state_handles(candidate.states)
                            .first()?,
                    );
                    let parameters = context.syntax.items.state_parameters(state.parameters);
                    (parameters.len() == arguments.len()
                        && parameters
                            .iter()
                            .zip(arguments)
                            .all(|(&parameter, &argument)| {
                                let formal = context.syntax.items.state_parameter(parameter);
                                let Some(actual) =
                                    context.effective_expression_type(None, argument)
                                else {
                                    return false;
                                };
                                context.type_reference_type(formal.type_reference)
                                    == Some(substitute_generic_param_type(
                                        context,
                                        actual,
                                        spec_type_arguments,
                                    ))
                            }))
                    .then_some(candidate)
                });
            let unique = matches.next()?;
            return matches.next().is_none().then_some(unique);
        }
        return Some(machine);
    }
    if let Some(sym) = context
        .effective_expression_symbol(None, call_expression)
        .or_else(|| {
            call.callee
                .is_valid()
                .then(|| context.effective_expression_symbol(None, call.callee))
                .flatten()
        })
        && let Some(item_handle) = context.item_for_symbol(sym.raw())
        && let Item::Machine(machine) = context.syntax.items.item(item_handle)
    {
        return Some(machine);
    }
    let symbol = context.effective_expression_symbol(None, call_expression)?;
    if let Some((owner, signature_index)) = context.resolved.trait_method(symbol) {
        let item = conformance
            .filter(|&item| context.conformance_satisfies_trait(item, owner))
            .or_else(|| {
                // Only the target-consistent Build binding can supply an external body.
                let binding = context.prepared.provider_binding(owner.raw(), None)?;
                if binding.kind
                    != prepared_source::side_table::ProviderBindingKind::BoundaryRequirement
                {
                    return None;
                }
                context.item_for_symbol(binding.provider_symbol_id)
            })?;
        if !context.conformance_satisfies_trait(item, owner) {
            return None;
        }
        return conformance_method(
            context,
            item,
            typed_trees::side_table::TraitMethodId {
                trait_symbol: owner.raw(),
                signature_index,
            },
        );
    }
    let source = context.machine_source_for_symbol(symbol.raw())?;
    if matches!(
        source,
        crate::side_table_lowering::context::MachineSource::MathematicalEquation { .. }
    ) {
        return None;
    }
    context.machine_decl(source)
}

pub(super) fn try_eval_const_int_expr(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expression_handle: ExpressionHandle,
) -> Option<i128> {
    match context.syntax.expressions.expression(expression_handle) {
        ExpressionNode::Integer(lit) => {
            let mag = lit.magnitude_u128()?;
            if lit.is_negative() {
                i128::try_from(mag).ok().map(|signed_value| -signed_value)
            } else {
                i128::try_from(mag).ok()
            }
        }
        ExpressionNode::Name { members, .. } => {
            let idents = context.syntax.expressions.identifier_path_members(*members);
            if idents.len() == 1 {
                let name = idents[0].as_str(context.syntax);
                if let Some((substituted, caller_scope)) = scope.resolve_arg_substitution(name) {
                    return try_eval_const_int_expr(context, &caller_scope, substituted);
                }
            }
            let symbol = context.effective_expression_symbol(None, expression_handle)?;
            match context.prepared.symbol_const_value(symbol.raw())? {
                prepared_source::side_table::PreparedConstValue::Uint(value) => {
                    Some(i128::from(value))
                }
                prepared_source::side_table::PreparedConstValue::Int(value) => Some(value.into()),
                _ => None,
            }
        }
        ExpressionNode::Binary(bin) => {
            let left_value = try_eval_const_int_expr(context, scope, bin.left)?;
            let right_value = try_eval_const_int_expr(context, scope, bin.right)?;
            match bin.operator {
                BinaryOperator::Add => left_value.checked_add(right_value),
                BinaryOperator::Subtract => left_value.checked_sub(right_value),
                BinaryOperator::Multiply => left_value.checked_mul(right_value),
                BinaryOperator::Divide if right_value != 0 => left_value.checked_div(right_value),
                BinaryOperator::Modulo if right_value != 0 => left_value.checked_rem(right_value),
                _ => None,
            }
        }
        _ => None,
    }
}

pub(super) fn try_eval_const_bool_expr(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expression_handle: ExpressionHandle,
) -> Option<bool> {
    match context.syntax.expressions.expression(expression_handle) {
        ExpressionNode::Boolean(value) => Some(*value),
        ExpressionNode::Name { members, .. } => {
            let idents = context.syntax.expressions.identifier_path_members(*members);
            if idents.len() == 1
                && let Some((substituted, caller_scope)) =
                    scope.resolve_arg_substitution(idents[0].as_str(context.syntax))
            {
                return try_eval_const_bool_expr(context, &caller_scope, substituted);
            }
            None
        }
        ExpressionNode::Binary(bin) => match bin.operator {
            BinaryOperator::Equal
            | BinaryOperator::NotEqual
            | BinaryOperator::Less
            | BinaryOperator::LessOrEqual
            | BinaryOperator::Greater
            | BinaryOperator::GreaterOrEqual => {
                let left_value = try_eval_const_int_expr(context, scope, bin.left)?;
                let right_value = try_eval_const_int_expr(context, scope, bin.right)?;
                Some(match bin.operator {
                    BinaryOperator::Equal => left_value == right_value,
                    BinaryOperator::NotEqual => left_value != right_value,
                    BinaryOperator::Less => left_value < right_value,
                    BinaryOperator::LessOrEqual => left_value <= right_value,
                    BinaryOperator::Greater => left_value > right_value,
                    BinaryOperator::GreaterOrEqual => left_value >= right_value,
                    _ => unreachable!(),
                })
            }
            BinaryOperator::And => Some(
                try_eval_const_bool_expr(context, scope, bin.left)?
                    && try_eval_const_bool_expr(context, scope, bin.right)?,
            ),
            BinaryOperator::Or => Some(
                try_eval_const_bool_expr(context, scope, bin.left)?
                    || try_eval_const_bool_expr(context, scope, bin.right)?,
            ),
            _ => None,
        },
        ExpressionNode::Unary(unary) if unary.operator == UnaryOperator::LogicalNot => {
            try_eval_const_bool_expr(context, scope, unary.operand).map(|value| !value)
        }
        _ => None,
    }
}

pub(super) fn lower_inlined_machine_proposition(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    machine: &Machine,
    call_arguments: &[ExpressionHandle],
    call: &syntax_trees::expression::TableCallExpression,
) -> Checked<Option<Proposition>> {
    lower_inlined_result(
        context,
        scope,
        machine,
        call_arguments,
        Some(call),
        |inner, result| lower_proposition(context, inner, result).map(Some),
    )
}

// Project a contract through every possible result of a pure helper. A
// missing projection leaves the complete call unsupported.
pub(super) fn lower_inlined_result(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    machine: &Machine,
    call_arguments: &[ExpressionHandle],
    call: Option<&syntax_trees::expression::TableCallExpression>,
    project: impl Fn(&ClauseScope<'_>, ExpressionHandle) -> Checked<Option<Proposition>>,
) -> Checked<Option<Proposition>> {
    let state_handles = context.syntax.items.state_handles(machine.states);
    if state_handles.len() != 1 {
        return Ok(None);
    }
    let state = context.syntax.items.state(state_handles[0]);
    let formal_parameters = context.syntax.items.state_parameters(state.parameters);
    if formal_parameters.len() != call_arguments.len() {
        return Ok(None);
    }
    let bindings: Vec<(Arc<str>, ExpressionHandle)> = formal_parameters
        .iter()
        .zip(call_arguments.iter().copied())
        .map(|(&param_handle, arg_expr)| {
            (
                Arc::from(
                    context
                        .syntax
                        .items
                        .state_parameter(param_handle)
                        .name
                        .as_str(context.syntax),
                ),
                arg_expr,
            )
        })
        .collect();
    let Some(mut inlined_scope) = scope.push_arg_substitutions(bindings) else {
        return Ok(None);
    };
    if let Some(call) = call {
        bind_inlined_machine_type_params(context, scope, &mut inlined_scope, machine, call);
    }
    project_state_result(context, inlined_scope, state, project)
}

fn bind_inlined_machine_type_params(
    context: &SideTableContext<'_>,
    caller_scope: &ClauseScope<'_>,
    inlined_scope: &mut ClauseScope<'_>,
    machine: &Machine,
    call: &syntax_trees::expression::TableCallExpression,
) {
    let type_parameters = context
        .syntax
        .items
        .type_parameters(machine.type_parameters);
    if type_parameters.is_empty() {
        return;
    }
    let static_arguments: &[syntax_trees::expression::StaticMachineArgument] =
        if !call.machine_arguments.is_empty() {
            &call.machine_arguments
        } else if call.callee.is_valid()
            && let ExpressionNode::Name {
                application: Some(app),
                ..
            } = context.syntax.expressions.expression(call.callee)
        {
            &app.arguments
        } else {
            &[]
        };
    for (parameter, argument) in type_parameters.iter().zip(static_arguments.iter()) {
        if !matches!(parameter.kind, syntax_trees::item::TypeParameterKind::Type) {
            continue;
        }
        let Some(param_symbol) = context
            .resolved
            .parameter_symbol(parameter.name.source_span())
        else {
            continue;
        };
        let resolved_type = if argument.type_reference.is_valid() {
            context
                .resolved
                .type_symbol(context.dense_index, argument.type_reference)
                .and_then(|sym| {
                    caller_scope
                        .type_param_bindings
                        .iter()
                        .find(|(parameter_symbol, _)| *parameter_symbol == sym)
                        .map(|&(_, ty)| ty)
                })
                .or_else(|| {
                    context
                        .type_reference_type(argument.type_reference)
                        .map(|raw| {
                            substitute_generic_param_type(context, raw, caller_scope.spec_type_args)
                        })
                })
        } else if argument.path.len() == 1 {
            context
                .resolved
                .static_argument_symbol(context.dense_index, argument)
                .and_then(|sym| {
                    caller_scope
                        .type_param_bindings
                        .iter()
                        .find(|(parameter_symbol, _)| *parameter_symbol == sym)
                        .map(|&(_, ty)| ty)
                })
        } else {
            None
        };
        if let Some(ty) = resolved_type {
            inlined_scope.type_param_bindings.push((param_symbol, ty));
        }
    }
}

pub(super) fn project_state_result(
    context: &SideTableContext<'_>,
    mut inlined_scope: ClauseScope<'_>,
    state: &State,
    project: impl Fn(&ClauseScope<'_>, ExpressionHandle) -> Checked<Option<Proposition>>,
) -> Checked<Option<Proposition>> {
    let machine_id = inlined_scope.machine_id;
    let statements = context.syntax.items.statements(state.statements);
    if statements.is_empty() {
        return Ok(None);
    }
    // Bind pure leading `let name = expr;` statements sequentially as substitutions.
    for &stmt_handle in &statements[..statements.len() - 1] {
        let StatementNode::LocalData(local_handle) =
            context.syntax.statements.statement(stmt_handle)
        else {
            return Ok(None);
        };
        let local = context.syntax.statements.local_data(*local_handle);
        if !local.initial_value.is_valid() {
            return Ok(None);
        }
        let local_name = local.name.as_str(context.syntax).to_owned();
        let Some(next_scope) =
            inlined_scope.push_local_substitution(local_name, local.initial_value)
        else {
            return Ok(None);
        };
        inlined_scope = next_scope;
    }
    let last_stmt = statements[statements.len() - 1];
    match context.syntax.statements.statement(last_stmt) {
        StatementNode::Expression(expr) => project(&inlined_scope, *expr),
        StatementNode::Transition(transition_handle)
            if {
                let transition = context.syntax.statements.transition(*transition_handle);
                matches!(transition.guard, TransitionGuardNode::Always)
                    && transition.exit == TransitionExit::Ordinary
            } =>
        {
            let transition = context.syntax.statements.transition(*transition_handle);
            match context
                .syntax
                .statements
                .transition_target(transition.target)
            {
                TransitionTargetNode::Value(expr) | TransitionTargetNode::Named(expr) => {
                    project(&inlined_scope, *expr)
                }
                TransitionTargetNode::Terminal => Ok(None),
            }
        }
        StatementNode::Dispatch(dispatch_handle) => {
            let dispatch = context.syntax.statements.dispatch(*dispatch_handle);
            let subjects = context
                .syntax
                .statements
                .expression_handles(dispatch.subjects);
            if subjects.len() != 1 || dispatch.arms.len() != 2 {
                return Ok(None);
            }
            let subject_expression = subjects[0];
            let mut true_target: Option<ExpressionHandle> = None;
            let mut false_target: Option<ExpressionHandle> = None;
            for arm in dispatch.arms.iter() {
                if !matches!(arm.guard, TransitionGuardNode::Always) || arm.patterns.len() != 1 {
                    return Ok(None);
                }
                let target_expression =
                    match context.syntax.statements.transition_target(arm.target) {
                        TransitionTargetNode::Value(expr) | TransitionTargetNode::Named(expr) => {
                            *expr
                        }
                        TransitionTargetNode::Terminal => return Ok(None),
                    };
                match &arm.patterns[0].pattern {
                    syntax_trees::expression::MatchPattern::Value(pat_expr) => {
                        let ExpressionNode::Boolean(flag) =
                            context.syntax.expressions.expression(*pat_expr)
                        else {
                            return Ok(None);
                        };
                        if *flag {
                            true_target = Some(target_expression);
                        } else {
                            false_target = Some(target_expression);
                        }
                    }
                    syntax_trees::expression::MatchPattern::Wildcard => {
                        if true_target.is_none() {
                            true_target = Some(target_expression);
                        } else if false_target.is_none() {
                            false_target = Some(target_expression);
                        }
                    }
                    syntax_trees::expression::MatchPattern::Destructure(_) => return Ok(None),
                }
            }
            let (Some(on_true), Some(on_false)) = (true_target, false_target) else {
                return Ok(None);
            };
            if let Some(const_guard) =
                try_eval_const_bool_expr(context, &inlined_scope, subject_expression)
            {
                let chosen = if const_guard { on_true } else { on_false };
                return project(&inlined_scope, chosen);
            }
            let Ok(guard_prop) = lower_proposition(context, &inlined_scope, subject_expression)
            else {
                return Ok(None);
            };
            let Some(true_prop) = project(&inlined_scope, on_true)? else {
                return Ok(None);
            };
            let Some(false_prop) = project(&inlined_scope, on_false)? else {
                return Ok(None);
            };
            let combined = match (true_prop, false_prop) {
                (true_branch, Proposition::Falsehood) => {
                    let mut parts = Vec::new();
                    push_flattened_conjunction(guard_prop, &mut parts);
                    push_flattened_conjunction(true_branch, &mut parts);
                    crate::canonical::conjunction(parts, machine_id)?
                }
                (Proposition::Truth, false_branch) => {
                    let mut parts = Vec::new();
                    push_flattened_disjunction(guard_prop, &mut parts);
                    push_flattened_disjunction(false_branch, &mut parts);
                    crate::canonical::disjunction(parts, machine_id)?
                }
                (true_branch, false_branch) => {
                    let positive_implication = Proposition::Implication {
                        premise: Box::new(guard_prop.clone()),
                        conclusion: Box::new(true_branch),
                    };
                    let neg = Proposition::Implication {
                        premise: Box::new(negate_proposition(guard_prop)),
                        conclusion: Box::new(false_branch),
                    };
                    crate::canonical::conjunction(vec![positive_implication, neg], machine_id)?
                }
            };
            Ok(Some(combined))
        }
        StatementNode::Assembly(_)
        | StatementNode::RootBinding(_)
        | StatementNode::AssemblyFact(_)
        | StatementNode::Assignment(_)
        | StatementNode::Call(_)
        | StatementNode::ProofOutputBindingStatement(_)
        | StatementNode::LocalData(_)
        | StatementNode::Transition(_)
        | StatementNode::AuthoredAssembly(_) => Ok(None),
    }
}

pub(super) struct InlineBody {
    pub(super) parameters: Vec<Arc<str>>,
    pub(super) expression: ExpressionHandle,
    pub(super) generics: arena::HandleSpan<syntax_trees::item::TypeParameter>,
}

pub(super) fn resolve_inline_callable_body(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    call_expression: ExpressionHandle,
    call: &syntax_trees::expression::TableCallExpression,
) -> Option<InlineBody> {
    // Only transparent mathematical definitions unfold their equation body in
    // contracts and proofs; braced machines stay opaque behind their published
    // contracts (`wiki/spec/proofs/mathematical_bindings.md`).
    let definition =
        resolved_inline_mathematical_definition(context, scope, call_expression, call)?;
    let MathematicalDefinitionBody::Definition(body) = definition.body else {
        return None;
    };
    if !body.is_valid() {
        return None;
    }
    let parameters = context
        .syntax
        .items
        .mathematical_parameters(definition.parameters)
        .iter()
        .map(|&parameter| {
            Arc::from(
                context
                    .syntax
                    .items
                    .mathematical_parameter(parameter)
                    .name
                    .as_str(context.syntax),
            )
        })
        .collect();
    Some(InlineBody {
        parameters,
        expression: body,
        generics: definition.type_parameters,
    })
}

pub(super) fn inline_parameter_names(
    context: &SideTableContext<'_>,
    state: &State,
) -> Vec<Arc<str>> {
    context
        .syntax
        .items
        .state_parameters(state.parameters)
        .iter()
        .map(|&param_handle| {
            Arc::from(
                context
                    .syntax
                    .items
                    .state_parameter(param_handle)
                    .name
                    .as_str(context.syntax),
            )
        })
        .collect()
}

pub(super) fn inline_state_expression(
    context: &SideTableContext<'_>,
    state: &State,
    scalar_scope: Option<&ClauseScope<'_>>,
) -> Option<ExpressionHandle> {
    let statements = context.syntax.items.statements(state.statements);
    if statements.len() != 1 {
        return None;
    }
    let body_expression = match context.syntax.statements.statement(statements[0]) {
        StatementNode::Expression(expr) => *expr,
        StatementNode::Transition(transition_handle)
            if {
                let transition = context.syntax.statements.transition(*transition_handle);
                matches!(transition.guard, TransitionGuardNode::Always)
                    && transition.exit == TransitionExit::Ordinary
            } =>
        {
            let transition = context.syntax.statements.transition(*transition_handle);
            match context
                .syntax
                .statements
                .transition_target(transition.target)
            {
                TransitionTargetNode::Value(expr) => *expr,
                _ => return None,
            }
        }
        StatementNode::Dispatch(dispatch_handle) => {
            let dispatch = context.syntax.statements.dispatch(*dispatch_handle);
            let arm = if let [arm] = dispatch.arms.as_ref()
                && matches!(arm.guard, TransitionGuardNode::Always)
                && arm.patterns.iter().all(|pattern| {
                    matches!(
                        pattern.pattern,
                        syntax_trees::expression::MatchPattern::Wildcard
                    )
                }) {
                arm
            } else {
                let [subject] = context
                    .syntax
                    .statements
                    .expression_handles(dispatch.subjects)
                else {
                    return None;
                };
                let selected = try_eval_const_bool_expr(context, scalar_scope?, *subject)?;
                let index = super::super::bodies::constant_boolean_arm(
                    context.syntax,
                    &dispatch.arms,
                    selected,
                )?;
                &dispatch.arms[index]
            };
            match context.syntax.statements.transition_target(arm.target) {
                TransitionTargetNode::Value(expr) => *expr,
                _ => return None,
            }
        }
        _ => return None,
    };
    Some(body_expression)
}

pub(in super::super) fn carrier_name_for_type_reference(
    context: &SideTableContext<'_>,
    mut type_reference: syntax_trees::types::TypeReferenceHandle,
) -> Option<String> {
    while type_reference.is_valid() {
        match context
            .syntax
            .type_references
            .type_reference(type_reference)
        {
            syntax_trees::types::TypeReferenceNode::Reference { referee, .. } => {
                type_reference = *referee;
            }
            syntax_trees::types::TypeReferenceNode::Constrained { base_type, .. } => {
                type_reference = *base_type;
            }
            syntax_trees::types::TypeReferenceNode::Named(ident) => {
                let raw = ident.as_str(context.syntax);
                return Some(raw.to_owned());
            }
            syntax_trees::types::TypeReferenceNode::Generic {
                base_name,
                arguments,
                ..
            } if arguments.is_empty() => {
                return Some(base_name.as_str(context.syntax).to_owned());
            }
            _ => return None,
        }
    }
    None
}

pub(super) fn inlined_argument_semantic_domain(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expression_handle: ExpressionHandle,
) -> Option<symbol_resolved_trees::side_table::SymbolId> {
    match context.syntax.expressions.expression(expression_handle) {
        ExpressionNode::Cast(cast_handle) => {
            let cast = context.syntax.expressions.cast(*cast_handle);
            if !cast.semantic_domain.is_empty()
                && matches!(
                    cast.form,
                    language_core::cast_form::CastForm::Entry(entry)
                        if entry.kind == language_core::cast_form::CastEntryKind::Add
                )
            {
                return context.semantic_domain_for_expression(expression_handle);
            }
            None
        }
        ExpressionNode::Name { members, .. } => {
            let idents = context.syntax.expressions.identifier_path_members(*members);
            if idents.len() == 1 {
                let name = idents[0].as_str(context.syntax);
                if let Some((substituted, caller_scope)) = scope.resolve_arg_substitution(name) {
                    return inlined_argument_semantic_domain(context, &caller_scope, substituted);
                }
                if let Some(formal_index) = scope.lookup_formal(name) {
                    return scope.formals[formal_index].domain;
                }
            } else if idents.len() == 2
                && idents[0].as_str(context.syntax) == "self"
                && let Some(data_def) = scope.self_data_definition
            {
                let field_name = idents[1].as_str(context.syntax);
                for member in context.syntax.items.data_members(data_def.members) {
                    if let syntax_trees::item::DataMember::Field(field) = member
                        && field.name.as_str(context.syntax) == field_name
                    {
                        return context.semantic_domain_for_type_reference(field.type_reference);
                    }
                }
            }
            None
        }
        _ => None,
    }
}

pub(super) fn check_inlined_machine_argument_domains(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    machine: &Machine,
    arguments: &[ExpressionHandle],
) -> Checked<()> {
    let state_handles = context.syntax.items.state_handles(machine.states);
    let Some(&entry_state) = state_handles.first() else {
        return Ok(());
    };
    let state = context.syntax.items.state(entry_state);
    let parameters = context.syntax.items.state_parameters(state.parameters);
    for (&param_handle, &arg_expr) in parameters.iter().zip(arguments.iter()) {
        let parameter = context.syntax.items.state_parameter(param_handle);
        let Some(expected_domain) =
            context.semantic_domain_for_type_reference(parameter.type_reference)
        else {
            continue;
        };
        let actual_domain = inlined_argument_semantic_domain(context, scope, arg_expr);
        let Some(detail) = context.parameter_domain_mismatch(
            parameter.type_reference,
            expected_domain,
            actual_domain,
        ) else {
            continue;
        };
        return Err(crate::reject(
            scope.machine_id,
            crate::SourceOrigin::of(context.syntax.expressions.source_span(arg_expr)),
            detail,
        ));
    }
    Ok(())
}

pub(super) fn bind_definition_constants(
    context: &SideTableContext<'_>,
    caller: &ClauseScope<'_>,
    callee: &mut ClauseScope<'_>,
    generics: arena::HandleSpan<syntax_trees::item::TypeParameter>,
    call: &syntax_trees::expression::TableCallExpression,
) -> Checked<()> {
    let parameters = context.syntax.items.type_parameters(generics);
    let arguments = if call.machine_arguments.is_empty()
        && call.callee.is_valid()
        && let ExpressionNode::Name {
            application: Some(application),
            ..
        } = context.syntax.expressions.expression(call.callee)
    {
        &application.arguments
    } else {
        &call.machine_arguments
    };
    let invalid = || {
        Unserved::Expression("invalid mathematical definition const argument")
            .at_machine(caller.machine_id)
    };
    for (index, parameter) in parameters.iter().enumerate() {
        let TypeParameterKind::Const { type_reference } = parameter.kind else {
            continue;
        };
        if let Some(ty) = context.type_reference_type(type_reference)
            && let Some(row) = context.typed.type_pool.row(ty)
            && row.kind == typed_trees::side_table::TypeKind::Data
            && context.resolved.intrinsic(row.data_first)
                == Some(symbol_resolved_trees::side_table::IntrinsicDeclaration::Secrecy)
        {
            // Secrecy modality parameters (`const S: Secrecy`) are compile-time
            // type classifications that are erased in contract propositions.
            continue;
        }
        let argument = arguments.get(index).ok_or_else(invalid)?;
        let integer = context
            .type_reference_type(type_reference)
            .and_then(|ty| context.integer_type(ty))
            .ok_or_else(invalid)?;
        let scalar = ScalarType::Integer(integer);
        // Evaluate all arguments in the caller, even when the alias reuses a binder name.
        let term = if let Some(literal) = &argument.const_literal {
            ScalarTerm::integer_literal(integer, literal.value_bignum().ok_or_else(invalid)?)
                .map_err(|_| invalid())?
        } else if argument.type_reference.is_valid()
            && let syntax_trees::types::TypeReferenceNode::ConstExpression(expression) = context
                .syntax
                .type_references
                .type_reference(argument.type_reference)
        {
            let (term, actual) = lower_scalar_term(context, caller, *expression, Some(scalar))?;
            // A contract may also name runtime observations. Only closed
            // integer expressions may supply a static parameter. Keep the
            // authored term so its formation obligations survive inlining.
            if actual != scalar || !term.integer_big().is_some_and(|(ty, _)| ty == integer) {
                return Err(invalid());
            }
            term
        } else if let [name] = argument.path.as_ref() {
            caller
                .const_bindings
                .iter()
                .find(|(binding, _, _)| binding.as_ref() == name.as_str(context.syntax))
                .filter(|(_, _, ty)| *ty == scalar)
                .map(|(_, term, _)| term.clone())
                .ok_or_else(invalid)?
        } else {
            return Err(invalid());
        };
        let name = parameter.name.as_str(context.syntax);
        // Keep shadowed constants available when evaluating caller arguments.
        callee.const_bindings.push((Arc::from(name), term, scalar));
        callee.const_bindings.rotate_right(1);
    }
    Ok(())
}

pub(super) fn bind_definition_type_params(
    context: &SideTableContext<'_>,
    caller: &ClauseScope<'_>,
    callee: &mut ClauseScope<'_>,
    generics: arena::HandleSpan<syntax_trees::item::TypeParameter>,
    call: &syntax_trees::expression::TableCallExpression,
) {
    let parameters = context.syntax.items.type_parameters(generics);
    if parameters.is_empty() {
        return;
    }
    let arguments = if call.machine_arguments.is_empty()
        && call.callee.is_valid()
        && let ExpressionNode::Name {
            application: Some(application),
            ..
        } = context.syntax.expressions.expression(call.callee)
    {
        &application.arguments
    } else {
        &call.machine_arguments
    };
    for (index, parameter) in parameters.iter().enumerate() {
        if !matches!(parameter.kind, TypeParameterKind::Type) {
            continue;
        }
        let Some(param_symbol) = context
            .resolved
            .parameter_symbol(parameter.name.source_span())
        else {
            continue;
        };
        let Some(argument) = arguments.get(index) else {
            continue;
        };
        let resolved_type = if argument.type_reference.is_valid() {
            if let Some(sym) = context
                .resolved
                .type_symbol(context.dense_index, argument.type_reference)
                && let Some(&(_, bound)) = caller
                    .type_param_bindings
                    .iter()
                    .find(|(parameter_symbol, _)| *parameter_symbol == sym)
            {
                Some(bound)
            } else {
                context
                    .type_reference_type(argument.type_reference)
                    .map(|raw| substitute_generic_param_type(context, raw, caller.spec_type_args))
            }
        } else if argument.path.len() == 1 {
            context
                .resolved
                .static_argument_symbol(context.dense_index, argument)
                .and_then(|sym| {
                    caller
                        .type_param_bindings
                        .iter()
                        .find(|(parameter_symbol, _)| *parameter_symbol == sym)
                        .map(|&(_, ty)| ty)
                })
        } else {
            None
        };
        if let Some(ty) = resolved_type {
            callee.type_param_bindings.push((param_symbol, ty));
            callee.type_param_bindings.rotate_right(1);
        }
    }
}

pub(super) fn try_inline_proposition_call(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    call_expression: ExpressionHandle,
    call: &syntax_trees::expression::TableCallExpression,
) -> Checked<Option<Proposition>> {
    if let Some(InlineBody {
        parameters: params,
        expression: body_expr,
        generics,
    }) = resolve_inline_callable_body(context, scope, call_expression, call)
    {
        let arguments = context
            .syntax
            .expressions
            .expression_handles(call.arguments);
        if params.len() == arguments.len() {
            let bindings: Vec<(Arc<str>, ExpressionHandle)> =
                params.into_iter().zip(arguments.iter().copied()).collect();
            if let Some(mut inlined_scope) = scope.push_arg_substitutions(bindings) {
                bind_definition_constants(context, scope, &mut inlined_scope, generics, call)?;
                bind_definition_type_params(context, scope, &mut inlined_scope, generics, call);
                return lower_proposition(context, &inlined_scope, body_expr).map(Some);
            }
        }
    }
    if let Some(machine) = resolved_inline_machine(
        context,
        scope.conformance,
        scope.spec_type_args,
        call_expression,
        call,
    ) {
        let arguments = context
            .syntax
            .expressions
            .expression_handles(call.arguments);
        check_inlined_machine_argument_domains(context, scope, machine, arguments)?;
        // Braced machines are opaque in proofs and contracts; callers use their
        // published contract rather than unfolding the implementation body.
        return Ok(None);
    }
    if !call.receiver.is_valid() && call.target.as_str(context.syntax) == "no_wrap" {
        let arguments = context
            .syntax
            .expressions
            .expression_handles(call.arguments);
        if arguments.len() == 2 {
            let (base_term, base_type) = lower_scalar_term(context, scope, arguments[0], None)?;
            let (len_term, length_type) = lower_scalar_term(context, scope, arguments[1], None)?;
            if let (ScalarType::Integer(base_int), ScalarType::Integer(_)) =
                (base_type, length_type)
                && let (Some(base_math), Some(len_math)) = (
                    IntegerMathTerm::embed(base_term),
                    IntegerMathTerm::embed(len_term),
                )
            {
                let address_bits = u32::from(base_int.bits().unwrap_or(64));
                let bound = IntegerMathLiteral::from_integer_value(IntegerValue::Unsigned(
                    1u128 << address_bits,
                ));
                return Ok(Some(Proposition::IntegerMathLessOrEqual(
                    IntegerMathTerm::Add(Box::new(base_math), Box::new(len_math)),
                    IntegerMathTerm::IntegerLiteral(bound),
                )));
            }
        }
    }
    Ok(None)
}

pub(super) fn try_inline_scalar_call(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    call_expr: ExpressionHandle,
    call: &syntax_trees::expression::TableCallExpression,
    expected_scalar: Option<ScalarType>,
) -> Checked<Option<(ScalarTerm, ScalarType)>> {
    let args = context
        .syntax
        .expressions
        .expression_handles(call.arguments);
    if let Some(InlineBody {
        parameters: params,
        expression,
        generics,
    }) = resolve_inline_callable_body(context, scope, call_expr, call)
    {
        if params.len() != args.len() {
            return Ok(None);
        }
        let bindings = params.into_iter().zip(args.iter().copied()).collect();
        let Some(mut inlined_scope) = scope.push_arg_substitutions(bindings) else {
            return Ok(None);
        };
        bind_definition_constants(context, scope, &mut inlined_scope, generics, call)?;
        bind_definition_type_params(context, scope, &mut inlined_scope, generics, call);
        return lower_scalar_term(context, &inlined_scope, expression, expected_scalar).map(Some);
    }
    if let Some(machine) = resolved_inline_machine(
        context,
        scope.conformance,
        scope.spec_type_args,
        call_expr,
        call,
    ) {
        let [entry] = context.syntax.items.state_handles(machine.states) else {
            return Ok(None);
        };
        let state = context.syntax.items.state(*entry);
        let params = inline_parameter_names(context, state);
        if params.len() == args.len() {
            let bindings = params.into_iter().zip(args.iter().copied()).collect();
            if let Some(mut inlined_scope) = scope.push_arg_substitutions(bindings) {
                bind_inlined_machine_type_params(context, scope, &mut inlined_scope, machine, call);
                check_inlined_machine_argument_domains(context, scope, machine, args)?;
                // Admission precedes branch selection. Each route is a conjunction,
                // so at least one fact on every possible route must be disproved.
                for contract in context
                    .syntax
                    .items
                    .capability_contracts(machine.contracts)
                    .iter()
                    .chain(context.syntax.items.capability_contracts(state.contracts))
                {
                    if let CapabilityContractKind::Crashes { modality, .. } = contract.kind {
                        let facts = context.syntax.items.proof_facts(contract.facts);
                        if modality == language_core::OperationalModality::Must
                            || !facts.iter().any(|fact| {
                                matches!(fact, ProofFact::Expression(guard)
                            if try_eval_const_bool_expr(context, &inlined_scope, *guard) == Some(false))
                            })
                        {
                            return Err(crate::reject(
                                scope.machine_id,
                                crate::SourceOrigin::of(
                                    context.syntax.expressions.source_span(call_expr),
                                ),
                                format!(
                                    "call `{}` has no observation-free, reach-free, crash-free value denotation",
                                    machine.name.as_str(context.syntax)
                                ),
                            ));
                        }
                    }
                }
            }
        }
        // Braced machines stay opaque behind their published contract.
        return Ok(None);
    }
    Ok(None)
}

pub(super) fn scalar_term_from_prepared_const(
    const_val: prepared_source::side_table::PreparedConstValue,
    expected_scalar: Option<ScalarType>,
) -> Option<(ScalarTerm, ScalarType)> {
    match const_val {
        prepared_source::side_table::PreparedConstValue::Bool(value) => Some((
            ScalarTerm::Boolean(value),
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        )),
        prepared_source::side_table::PreparedConstValue::Uint(value) => {
            let integer_type = match expected_scalar {
                Some(ScalarType::Integer(ty)) => ty,
                _ => IntegerType::new(IntegerSign::Unsigned, 64).ok()?,
            };
            let term =
                ScalarTerm::integer_literal(integer_type, bignum::BigInt::from(value)).ok()?;
            Some((term, ScalarType::Integer(integer_type)))
        }
        prepared_source::side_table::PreparedConstValue::Int(value) => {
            let integer_type = match expected_scalar {
                Some(ScalarType::Integer(ty)) => ty,
                _ => IntegerType::new(IntegerSign::Signed, 64).ok()?,
            };
            let term =
                ScalarTerm::integer_literal(integer_type, bignum::BigInt::from(value)).ok()?;
            Some((term, ScalarType::Integer(integer_type)))
        }
        prepared_source::side_table::PreparedConstValue::FloatBits(bits) => {
            let format = match expected_scalar {
                Some(ScalarType::IeeeFloat(fmt)) => fmt,
                _ => IeeeFloatFormat::Binary64,
            };
            let ieee = match format {
                IeeeFloatFormat::Binary32 => {
                    IeeeFloatValue::Binary32((f64::from_bits(bits) as f32).to_bits())
                }
                IeeeFloatFormat::Binary64 => IeeeFloatValue::Binary64(bits),
            };
            Some((
                ScalarTerm::IeeeFloatLiteral(ieee),
                ScalarType::IeeeFloat(format),
            ))
        }
        _ => None,
    }
}

pub(super) fn builtin_integer_bound_term(
    type_name: &str,
    bound_name: &str,
    expected_scalar: Option<ScalarType>,
) -> Option<(ScalarTerm, ScalarType)> {
    let (sign, bits, raw_val): (IntegerSign, u16, i128) = match (type_name, bound_name) {
        ("u8", "MIN") => (IntegerSign::Unsigned, 8, 0),
        ("u8", "MAX") => (IntegerSign::Unsigned, 8, u8::MAX as i128),
        ("u16", "MIN") => (IntegerSign::Unsigned, 16, 0),
        ("u16", "MAX") => (IntegerSign::Unsigned, 16, u16::MAX as i128),
        ("u32", "MIN") => (IntegerSign::Unsigned, 32, 0),
        ("u32", "MAX") => (IntegerSign::Unsigned, 32, u32::MAX as i128),
        ("u64", "MIN") => (IntegerSign::Unsigned, 64, 0),
        ("u64", "MAX") => (IntegerSign::Unsigned, 64, u64::MAX as i128),
        ("i8", "MIN") => (IntegerSign::Signed, 8, i8::MIN as i128),
        ("i8", "MAX") => (IntegerSign::Signed, 8, i8::MAX as i128),
        ("i16", "MIN") => (IntegerSign::Signed, 16, i16::MIN as i128),
        ("i16", "MAX") => (IntegerSign::Signed, 16, i16::MAX as i128),
        ("i32", "MIN") => (IntegerSign::Signed, 32, i32::MIN as i128),
        ("i32", "MAX") => (IntegerSign::Signed, 32, i32::MAX as i128),
        ("i64", "MIN") => (IntegerSign::Signed, 64, i64::MIN as i128),
        ("i64", "MAX") => (IntegerSign::Signed, 64, i64::MAX as i128),
        _ => return None,
    };
    let integer_type = match expected_scalar {
        Some(ScalarType::Integer(ty)) => ty,
        _ => IntegerType::new(sign, bits).ok()?,
    };
    let term = ScalarTerm::integer_literal(integer_type, bignum::BigInt::from(raw_val)).ok()?;
    Some((term, ScalarType::Integer(integer_type)))
}

/// Keep the scalar source of each projection so substituting a call's
/// arguments also substitutes the captured inputs of its IEEE equation.
pub(super) fn float_projection(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expression: ExpressionHandle,
) -> Checked<Option<(ScalarTerm, IeeeFloatFormat)>> {
    let Some(call) = context.syntax.expressions.call_if_present(expression) else {
        return Ok(None);
    };
    let [argument] = context
        .syntax
        .expressions
        .expression_handles(call.arguments)
    else {
        return Ok(None);
    };
    let Some(format) = (match intrinsic_expression(context, expression) {
        Some(IntrinsicDeclaration::FloatProjection32) => Some(IeeeFloatFormat::Binary32),
        Some(IntrinsicDeclaration::FloatProjection64) => Some(IeeeFloatFormat::Binary64),
        _ => None,
    }) else {
        return Ok(None);
    };
    let expected = ScalarType::IeeeFloat(format);
    let (term, actual) = lower_scalar_term(context, scope, *argument, Some(expected))?;
    if actual != expected {
        return Err(
            Unserved::Expression("float projection has the wrong carrier")
                .at_machine(scope.machine_id),
        );
    }
    Ok(Some((term, format)))
}

fn float_format_argument(
    context: &SideTableContext<'_>,
    expression: ExpressionHandle,
) -> Option<IeeeFloatFormat> {
    use language_core::core_vocabulary::{CoreVocabulary, CoreVocabularyCatalog};

    let symbol = context.effective_expression_symbol(None, expression)?;
    let item = context.item_for_symbol(symbol.raw())?;
    let syntax_trees::item::Item::Const(declaration) = context.syntax.items.item(item) else {
        return None;
    };
    let file = context
        .sources?
        .bundled_core_file(declaration.name.source_span().source_id)?;
    let name = format!(
        "{}::{}",
        declaration.scope.as_str(context.syntax),
        declaration.name.as_str(context.syntax)
    );
    match CoreVocabularyCatalog::classify_bundled(file, &name)? {
        CoreVocabulary::FloatBinary32 => Some(IeeeFloatFormat::Binary32),
        CoreVocabulary::FloatBinary64 => Some(IeeeFloatFormat::Binary64),
        _ => None,
    }
}

pub(super) fn float_meaning_row(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expression: ExpressionHandle,
    rows: &mut Vec<semantic_vocabulary::FloatMeaningClauseValue>,
    depth: usize,
) -> Checked<Option<semantic_vocabulary::FloatMeaningSlot>> {
    use numerics::float_projection::FloatProjectionOperation;
    use numerics::float_semantics::{FloatSemanticOperation, FloatSemanticValueKind};
    use semantic_vocabulary::{
        FloatMeaningClauseOperand as Operand, FloatMeaningClauseValue as Value, FloatMeaningSlot,
    };

    let invalid =
        || Unserved::Expression("invalid float meaning equation").at_machine(scope.machine_id);
    if depth >= 64 {
        return Err(invalid());
    }
    let row = if let Some((source, format)) = float_projection(context, scope, expression)? {
        let operation = match format {
            IeeeFloatFormat::Binary32 => FloatProjectionOperation::Meaning32,
            IeeeFloatFormat::Binary64 => FloatProjectionOperation::Meaning64,
        };
        Value::Projection {
            source,
            contract: operation.contract_identity(),
        }
    } else {
        let Some(call) = context.syntax.expressions.call_if_present(expression) else {
            return Ok(None);
        };
        if !matches!(
            intrinsic_expression(context, expression),
            Some(IntrinsicDeclaration::FloatSemantics | IntrinsicDeclaration::FloatComparison)
        ) {
            return Ok(None);
        }
        let arguments = context
            .syntax
            .expressions
            .expression_handles(call.arguments);
        // The catalog counts meaning operands separately from the explicit
        // format. Preserve that format in the equation checked by Stage 06.
        let mut format = arguments
            .first()
            .and_then(|&first| float_format_argument(context, first));
        let mut operands = Vec::with_capacity(arguments.len());
        let arguments = if let Some(declared) = format {
            operands.push(Operand::Format(declared));
            &arguments[1..]
        } else {
            arguments
        };
        let Some(operation) = FloatSemanticOperation::for_float_operands(
            call.target.as_str(context.syntax),
            arguments.len(),
            FloatSemanticValueKind::Meaning,
        ) else {
            return Ok(None);
        };
        if (operation.parameters().first() == Some(&FloatSemanticValueKind::Format))
            != format.is_some()
        {
            return Err(invalid());
        }
        for &argument in arguments {
            let slot = float_meaning_row(context, scope, argument, rows, depth + 1)?
                .ok_or_else(invalid)?;
            // With an explicit format (including convert), the result need
            // not have the input's precision. Otherwise the equation validator
            // checks every operand against the first inferred precision.
            if format.is_none() {
                format = rows[slot.0 as usize].format();
            }
            operands.push(Operand::Meaning(slot));
        }
        Value::Application {
            contract: operation.contract_identity(),
            format: format.ok_or_else(invalid)?,
            operands,
        }
    };
    let index = rows
        .iter()
        .position(|known| *known == row)
        .unwrap_or_else(|| {
            rows.push(row);
            rows.len() - 1
        });
    Ok(Some(FloatMeaningSlot(
        u32::try_from(index).map_err(|_| invalid())?,
    )))
}

pub(super) fn float_identity(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    left: ExpressionHandle,
    right: ExpressionHandle,
) -> Checked<Option<Proposition>> {
    let mut rows = Vec::new();
    let Some(left) = float_meaning_row(context, scope, left, &mut rows, 0)? else {
        return Ok(None);
    };
    let Some(right) = float_meaning_row(context, scope, right, &mut rows, 0)? else {
        return Ok(None);
    };
    let equation = semantic_vocabulary::ClauseIdentity::float_meaning(
        rows,
        left.min(right).0,
        left.max(right).0,
    );
    equation.validate_float_meaning().map_err(|_| {
        Unserved::Expression("invalid float meaning identity").at_machine(scope.machine_id)
    })?;
    Ok(Some(Proposition::DeclarationIdentity(equation)))
}

// A transparent mathematical definition can forward its arguments unchanged
// to Identity. Keep the caller's concrete type and argument expressions.
fn forwards_identity(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expression: ExpressionHandle,
    call: &syntax_trees::expression::TableCallExpression,
) -> bool {
    let Some(symbol) = context
        .resolved
        .expression_symbol(context.dense_index, expression)
    else {
        return false;
    };
    if !context
        .resolved
        .mathematical_definitions
        .iter()
        .any(|(definition, _)| *definition == symbol)
    {
        return false;
    }
    let Some(InlineBody {
        parameters,
        expression: body,
        ..
    }) = resolve_inline_callable_body(context, scope, expression, call)
    else {
        return false;
    };
    let expressions = &context.syntax.expressions;
    let ExpressionNode::Call(inner) = expressions.expression(body) else {
        return false;
    };
    let arguments = expressions.expression_handles(inner.arguments);
    if !is_identity(context, body, inner) || parameters.len() != 2 || arguments.len() != 2 {
        return false;
    }
    parameters.iter().zip(arguments).all(|(parameter,&argument)| {
        let ExpressionNode::Name {members,application:None,..}=expressions.expression(argument) else {
            return false;
        };
        matches!(expressions.identifier_path_members(*members), [name] if name.as_str(context.syntax) == parameter.as_ref())
    })
}

pub(super) fn try_lower_identity_call(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expression: ExpressionHandle,
    call: &syntax_trees::expression::TableCallExpression,
) -> Checked<Option<Proposition>> {
    let direct = is_identity(context, expression, call);
    if !direct && !forwards_identity(context, scope, expression, call) {
        return Ok(None);
    }
    let arguments = context
        .syntax
        .expressions
        .expression_handles(call.arguments);
    if arguments.len() != 2 {
        return Ok(None);
    }
    let static_arguments: &[syntax_trees::expression::StaticMachineArgument] =
        if !call.machine_arguments.is_empty() {
            &call.machine_arguments
        } else if let ExpressionNode::Name {
            application: Some(app),
            ..
        } = context.syntax.expressions.expression(call.callee)
        {
            &app.arguments
        } else {
            &[]
        };
    if !direct
        && (static_arguments.len() != 1
            || context
                .effective_expression_symbol(None, arguments[1])
                .and_then(|symbol| context.resolved.variant_owner(symbol))
                .is_none())
    {
        return Ok(None);
    }
    if let Some(first_type_arg) = static_arguments.first() {
        let intrinsic = context
            .resolved
            .static_argument_symbol(context.dense_index, first_type_arg)
            .and_then(|symbol| context.resolved.intrinsic(symbol.raw()));
        if matches!(
            intrinsic,
            Some(IntrinsicDeclaration::IntervalSet | IntrinsicDeclaration::Quantity)
        ) {
            return Ok(None);
        }
        if matches!(
            intrinsic,
            Some(IntrinsicDeclaration::FloatMeaning | IntrinsicDeclaration::FloatClass)
        ) {
            if intrinsic == Some(IntrinsicDeclaration::FloatMeaning)
                && let Some(identity) = float_identity(context, scope, arguments[0], arguments[1])?
            {
                return Ok(Some(identity));
            }
            if scope.is_boundary_ensures
                || scope.is_state_signature
                || ((scope.result_value.is_some() || scope.result_place.is_some())
                    && (is_float_meaning_term(context, arguments[0])
                        || is_float_meaning_term(context, arguments[1])))
            {
                return Ok(Some(Proposition::Truth));
            }
            return Ok(None);
        }
        if matches!(
            intrinsic,
            Some(IntrinsicDeclaration::MathematicalInteger | IntrinsicDeclaration::Natural)
        ) {
            let left_math = lower_integer_math_term(context, scope, arguments[0])?;
            let right_math = lower_integer_math_term(context, scope, arguments[1])?;
            return lower_integer_math_comparison(
                scope.machine_id,
                BinaryOperator::Equal,
                left_math,
                right_math,
            )
            .map(Some);
        }
        if static_arguments.len() == 1
            && let Some(symbol) = context.effective_expression_symbol(None, arguments[1])
            && let Some(case) = context.resolved.variant_owner(symbol)
            && resolve_record_identity_owner(context, scope, first_type_arg) == Some(case.0.raw())
        {
            if let Some(identity) = constructor_result::project_call(
                context,
                scope,
                arguments[0],
                case,
                Some(arguments[1]),
            )? {
                return Ok(Some(identity));
            }
            if let Some(identity) = constructor_result::place_identity(
                context,
                scope,
                arguments[0],
                case,
                arguments[1],
            )? {
                return Ok(Some(identity));
            }
        }
        // A primitive float argument may have no static type slot. Generic
        // substitutions and direct arguments must use the same bit identity.
        let scalar = match intrinsic {
            Some(IntrinsicDeclaration::Binary32) => {
                Some(ScalarType::IeeeFloat(IeeeFloatFormat::Binary32))
            }
            Some(IntrinsicDeclaration::Binary64) => {
                Some(ScalarType::IeeeFloat(IeeeFloatFormat::Binary64))
            }
            _ if first_type_arg.type_reference.is_valid() => context
                .type_reference_type(first_type_arg.type_reference)
                .and_then(|raw_type| {
                    let concrete =
                        substitute_generic_param_type(context, raw_type, scope.spec_type_args);
                    scalar_type_from_type_id(context, concrete)
                }),
            _ => None,
        };
        if let Some(expected) = scalar {
            if matches!(expected, ScalarType::IeeeFloat(_))
                && (static_arguments.len() != 1 || !content::foundation_identity(context, call))
            {
                return Ok(None);
            }
            let (left, left_type) =
                lower_scalar_term(context, scope, arguments[0], Some(expected))?;
            let (right, right_type) =
                lower_scalar_term(context, scope, arguments[1], Some(expected))?;
            if left_type != expected || right_type != expected {
                return Err(
                    Unserved::Contract("scalar identity requires matching carriers")
                        .at_machine(scope.machine_id),
                );
            }
            return crate::canonical::equal(left, right, scope.machine_id).map(Some);
        }
        if static_arguments.len() == 1
            && let Some(expected_owner) =
                resolve_record_identity_owner(context, scope, first_type_arg)
            && let Some(proposition) = try_lower_record_identity(
                context,
                scope,
                expected_owner,
                arguments[0],
                arguments[1],
            )?
        {
            return Ok(Some(proposition));
        }
    }
    if is_integer_math_expr(context, scope, arguments[0])
        || is_integer_math_expr(context, scope, arguments[1])
    {
        let left_math = lower_integer_math_term(context, scope, arguments[0])?;
        let right_math = lower_integer_math_term(context, scope, arguments[1])?;
        return lower_integer_math_comparison(
            scope.machine_id,
            BinaryOperator::Equal,
            left_math,
            right_math,
        )
        .map(Some);
    }
    Ok(None)
}

pub(super) fn resolve_structural_place_with_version(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expression_handle: ExpressionHandle,
) -> Option<(
    ContentPlaceVersion,
    PlaceId,
    Vec<CanonicalStructuralPathSegment>,
    StructuralTypeId,
)> {
    if let ExpressionNode::Call(call) = context.syntax.expressions.expression(expression_handle)
        && intrinsic_expression(context, expression_handle) == Some(IntrinsicDeclaration::Old)
    {
        let arguments = context
            .syntax
            .expressions
            .expression_handles(call.arguments);
        if arguments.len() == 1 {
            let old_scope = scope.with_place_version(ContentPlaceVersion::Entry);
            return resolve_structural_place_with_version(context, &old_scope, arguments[0]);
        }
        return None;
    }
    let (root, path, record_id) = resolve_structural_place(context, scope, expression_handle)?;
    Some((scope.place_version, root, path, record_id))
}

pub(super) fn collect_record_identity_propositions(
    context: &SideTableContext<'_>,
    machine_id: MachineId,
    left_version: ContentPlaceVersion,
    left_root: PlaceId,
    left_path: &[CanonicalStructuralPathSegment],
    right_version: ContentPlaceVersion,
    right_root: PlaceId,
    right_path: &[CanonicalStructuralPathSegment],
    record_id: StructuralTypeId,
    depth: usize,
    propositions: &mut Vec<Proposition>,
) -> Checked<bool> {
    if depth >= 32 {
        return Ok(false);
    }
    let Some(record) = context.records.get(record_id) else {
        return Ok(false);
    };
    if !record.erased.is_empty() {
        return Ok(false);
    }
    let StorageShape::Record(fields) = &record.shape else {
        return Ok(false);
    };
    for field in fields.iter() {
        let mut next_left_path = left_path.to_vec();
        next_left_path.push(CanonicalStructuralPathSegment::Field(field.id));
        let mut next_right_path = right_path.to_vec();
        next_right_path.push(CanonicalStructuralPathSegment::Field(field.id));
        match field.value_type {
            ValueType::Scalar(
                scalar_type @ (ScalarType::Integer(_)
                | ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE)
                | ScalarType::IeeeFloat(_)),
                _,
            ) => {
                let left_term =
                    scalar_field_term(left_version, left_root, next_left_path, scalar_type);
                let right_term =
                    scalar_field_term(right_version, right_root, next_right_path, scalar_type);
                propositions.push(crate::canonical::equal(left_term, right_term, machine_id)?);
            }
            ValueType::Record(nested_record_id, _, _) => {
                if !collect_record_identity_propositions(
                    context,
                    machine_id,
                    left_version,
                    left_root,
                    &next_left_path,
                    right_version,
                    right_root,
                    &next_right_path,
                    nested_record_id,
                    depth + 1,
                    propositions,
                )? {
                    return Ok(false);
                }
            }
            ValueType::Scalar(
                ScalarType::UnsizedBoolean | ScalarType::Callable(_) | ScalarType::BooleanBits(_),
                _,
            ) => {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

pub(super) fn resolve_record_identity_owner(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    type_arg: &syntax_trees::expression::StaticMachineArgument,
) -> Option<u32> {
    if type_arg.type_reference.is_valid()
        && let Some(raw_type) = context.type_reference_type(type_arg.type_reference)
    {
        let concrete = substitute_generic_param_type(context, raw_type, scope.spec_type_args);
        let type_row = context.typed.type_pool.row(concrete)?;
        if matches!(type_row.kind, TypeKind::Data | TypeKind::GenericInstance) {
            return Some(type_row.data_first);
        }
        if type_row.kind == TypeKind::GenericParam
            && let Some((_, _, record_id)) = scope.self_structural
            && let Some(owner) = context
                .record_metadata_for(record_id)
                .and_then(|metadata| metadata.owner)
        {
            return Some(owner);
        }
        return None;
    }
    let symbol = context
        .resolved
        .static_argument_symbol(context.dense_index, type_arg)?;
    if let Some(&(_, bound_type)) = scope
        .type_param_bindings
        .iter()
        .find(|(parameter, _)| *parameter == symbol)
    {
        let concrete = substitute_generic_param_type(context, bound_type, scope.spec_type_args);
        let type_row = context.typed.type_pool.row(concrete)?;
        return matches!(type_row.kind, TypeKind::Data | TypeKind::GenericInstance)
            .then_some(type_row.data_first);
    }
    if context.item_for_symbol(symbol.raw()).is_none()
        && let Some((_, _, record_id)) = scope.self_structural
        && let Some(owner) = context
            .record_metadata_for(record_id)
            .and_then(|metadata| metadata.owner)
    {
        return Some(owner);
    }
    Some(symbol.raw())
}

pub(super) fn try_lower_record_identity(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    expected_owner: u32,
    left_expression: ExpressionHandle,
    right_expression: ExpressionHandle,
) -> Checked<Option<Proposition>> {
    let Some((left_version, left_root, left_path, left_record_id)) =
        resolve_structural_place_with_version(context, scope, left_expression)
    else {
        return Ok(None);
    };
    let Some((right_version, right_root, right_path, right_record_id)) =
        resolve_structural_place_with_version(context, scope, right_expression)
    else {
        if context
            .record_metadata_for(left_record_id)
            .and_then(|metadata| metadata.owner)
            == Some(expected_owner)
        {
            return constructor_result::record_literal(
                context,
                scope,
                (left_version, left_root, left_path, left_record_id),
                right_expression,
            );
        }
        return Ok(None);
    };
    if left_record_id != right_record_id {
        return Ok(None);
    }
    let actual_owner = context
        .record_metadata_for(left_record_id)
        .and_then(|metadata| metadata.owner);
    if actual_owner != Some(expected_owner) {
        return Ok(None);
    }
    let mut propositions = Vec::new();
    if !collect_record_identity_propositions(
        context,
        scope.machine_id,
        left_version,
        left_root,
        &left_path,
        right_version,
        right_root,
        &right_path,
        left_record_id,
        0,
        &mut propositions,
    )? {
        return Ok(None);
    }
    if propositions.is_empty() {
        return Ok(Some(Proposition::Truth));
    }
    crate::canonical::conjunction(propositions, scope.machine_id).map(Some)
}

pub(super) fn try_lower_byte_predicate_call(
    context: &SideTableContext<'_>,
    scope: &ClauseScope<'_>,
    call: &syntax_trees::expression::TableCallExpression,
    predicate: ByteSequencePredicate,
) -> Checked<Option<Proposition>> {
    let arguments = context
        .syntax
        .expressions
        .expression_handles(call.arguments);
    if arguments.len() != 1 {
        return Err(
            Unserved::Expression("byte predicate requires exactly one argument")
                .at_machine(scope.machine_id),
        );
    }
    let argument = arguments[0];
    if let ExpressionNode::Borrow(borrow) = context.syntax.expressions.expression(argument) {
        if borrow.access != language_core::ReferenceAccess::Shared {
            return Err(
                Unserved::Expression("logical byte observation requires a shared borrow")
                    .at_machine(scope.machine_id),
            );
        }
        if let ExpressionNode::Indexed(indexed) =
            context.syntax.expressions.expression(borrow.target)
            && let ExpressionNode::Range(range) =
                context.syntax.expressions.expression(indexed.index)
            && (range.start.is_valid() || range.end.is_valid())
        {
            return Err(Unserved::Expression(
                "logical byte observation requires a shared exact whole view",
            )
            .at_machine(scope.machine_id));
        }
    }
    let Some((root_place, path, record_id)) = resolve_structural_place(context, scope, argument)
    else {
        return Err(
            Unserved::Expression("byte predicate of something that is not storage")
                .at_machine(scope.machine_id),
        );
    };
    let Some(record) = context.records.get(record_id) else {
        return Err(
            Unserved::Expression("byte predicate of unknown record type")
                .at_machine(scope.machine_id),
        );
    };
    match record.shape {
        StorageShape::ByteSequence(_) => crate::canonical::equal(
            ScalarTerm::byte_sequence_predicate(predicate, root_place, path),
            ScalarTerm::Boolean(true),
            scope.machine_id,
        )
        .map(Some),
        StorageShape::FixedArray {
            element,
            length: ArrayExtent::Literal(length),
            ..
        } => {
            let u8_ty = IntegerType::new(IntegerSign::Unsigned, 8).expect("u8");
            let is_u8 = matches!(
                context.records.get(element).map(|row| &row.shape),
                Some(StorageShape::PrimitiveScalar {
                    scalar_type: ScalarType::Integer(int_ty),
                    ..
                }) if *int_ty == u8_ty
            );
            if !is_u8 {
                return Err(Unserved::Expression(
                    "byte predicate requires a byte view or fixed u8 array",
                )
                .at_machine(scope.machine_id));
            }
            lower_fixed_byte_predicate(scope.machine_id, root_place, path, length, predicate)
                .map(Some)
        }
        _ => Err(
            Unserved::Expression("byte predicate requires a byte view or fixed u8 array")
                .at_machine(scope.machine_id),
        ),
    }
}

pub(super) fn lower_fixed_byte_predicate(
    machine_id: MachineId,
    root: PlaceId,
    path: Vec<CanonicalStructuralPathSegment>,
    length: u64,
    predicate: ByteSequencePredicate,
) -> Checked<Proposition> {
    let u8_ty = IntegerType::new(IntegerSign::Unsigned, 8).expect("u8");
    let byte_at = |position: u64| {
        let mut full = Vec::with_capacity(path.len() + 1);
        full.extend_from_slice(&path);
        full.push(CanonicalStructuralPathSegment::FixedIndex(position));
        ScalarTerm::IntegerField {
            version: ContentPlaceVersion::Current,
            root,
            path: full,
            scalar_type: u8_ty,
        }
    };
    let lit = |value: u8| ScalarTerm::Integer {
        scalar_type: u8_ty,
        value: IntegerValue::Unsigned(u128::from(value)),
    };
    let within = |position: u64, low: u8, high: u8| -> Checked<Proposition> {
        if position >= length {
            return Ok(Proposition::Falsehood);
        }
        if low == u8::MIN && high == u8::MAX {
            return Ok(Proposition::Truth);
        }
        let byte_term = byte_at(position);
        if low == high {
            return crate::canonical::equal(byte_term, lit(low), machine_id);
        }
        if low == u8::MIN {
            return Ok(Proposition::LessOrEqual(byte_term, lit(high)));
        }
        if high == u8::MAX {
            return Ok(Proposition::LessOrEqual(lit(low), byte_term));
        }
        crate::canonical::conjunction(
            vec![
                Proposition::LessOrEqual(lit(low), byte_term.clone()),
                Proposition::LessOrEqual(byte_term, lit(high)),
            ],
            machine_id,
        )
    };
    let all = |mut conjuncts: Vec<Proposition>| -> Checked<Proposition> {
        if conjuncts.contains(&Proposition::Falsehood) {
            return Ok(Proposition::Falsehood);
        }
        conjuncts.retain(|conjunct| *conjunct != Proposition::Truth);
        match conjuncts.len() {
            0 => Ok(Proposition::Truth),
            1 if !matches!(conjuncts[0], Proposition::Conjunction(_)) => {
                Ok(conjuncts.pop().expect("single conjunct"))
            }
            _ => crate::canonical::conjunction(conjuncts, machine_id),
        }
    };
    let any = |mut disjuncts: Vec<Proposition>| -> Checked<Proposition> {
        if disjuncts.contains(&Proposition::Truth) {
            return Ok(Proposition::Truth);
        }
        disjuncts.retain(|disjunct| *disjunct != Proposition::Falsehood);
        match disjuncts.len() {
            0 => Ok(Proposition::Falsehood),
            1 => Ok(disjuncts.pop().expect("single disjunct")),
            _ => {
                crate::canonical::clauses(disjuncts, crate::canonical::Repeated::Merge, machine_id)
                    .map(Proposition::Disjunction)
            }
        }
    };
    let implies = |premise: Proposition, conclusion: Proposition| -> Proposition {
        if premise == Proposition::Falsehood || conclusion == Proposition::Truth {
            return Proposition::Truth;
        }
        Proposition::Implication {
            premise: Box::new(premise),
            conclusion: Box::new(conclusion),
        }
    };
    let byte_range = |low: u8, high: u8| -> Checked<Proposition> {
        match length {
            0 => Ok(Proposition::Truth),
            1 => within(0, low, high),
            _ => {
                let mut bounds = Vec::with_capacity(length as usize);
                for byte_position in 0..length {
                    bounds.push(within(byte_position, low, high)?);
                }
                crate::canonical::conjunction(bounds, machine_id)
            }
        }
    };
    match predicate {
        ByteSequencePredicate::AsciiOnly => byte_range(0x00, 0x7F),
        ByteSequencePredicate::NoNul => byte_range(0x01, 0xFF),
        ByteSequencePredicate::NonEmpty => Ok(if length > 0 {
            Proposition::Truth
        } else {
            Proposition::Falsehood
        }),
        ByteSequencePredicate::ValidUtf8 => {
            if length == 0 {
                return Ok(Proposition::Truth);
            }
            // Encode RFC 3629 UTF-8 validity per byte position: forward rules constrain
            // the 1-3 continuation bytes following each lead byte, and the `claimed`
            // backward rule rejects stray continuation bytes with no valid lead byte.
            let continuation = |byte_position: u64| within(byte_position, 0x80, 0xBF);
            let continuations = |start: u64, count: u64| -> Checked<Proposition> {
                if count == 0 {
                    return Ok(Proposition::Truth);
                }
                if start.saturating_add(count) > length {
                    return Ok(Proposition::Falsehood);
                }
                let mut bytes = Vec::with_capacity(count as usize);
                for byte_position in start..start + count {
                    bytes.push(continuation(byte_position)?);
                }
                all(bytes)
            };
            let mut positions = Vec::new();
            let push_rule = |rules: &mut Vec<Proposition>, rule: Proposition| {
                if rule != Proposition::Truth {
                    rules.push(rule);
                }
            };
            for byte_position in 0..length {
                // ASCII is already a complete code point. Keep that case
                // directly provable from a byte bound. A preceding lead
                // still checks every continuation in its own forward rule.
                let mut rules = Vec::new();
                let legal = any(vec![
                    continuation(byte_position)?,
                    within(byte_position, 0xC2, 0xF4)?,
                ])?;
                push_rule(&mut rules, legal);
                push_rule(
                    &mut rules,
                    implies(
                        within(byte_position, 0xC2, 0xDF)?,
                        continuations(byte_position + 1, 1)?,
                    ),
                );
                push_rule(
                    &mut rules,
                    implies(
                        within(byte_position, 0xE0, 0xE0)?,
                        all(vec![
                            within(byte_position + 1, 0xA0, 0xBF)?,
                            continuation(byte_position + 2)?,
                        ])?,
                    ),
                );
                push_rule(
                    &mut rules,
                    implies(
                        any(vec![
                            within(byte_position, 0xE1, 0xEC)?,
                            within(byte_position, 0xEE, 0xEF)?,
                        ])?,
                        continuations(byte_position + 1, 2)?,
                    ),
                );
                push_rule(
                    &mut rules,
                    implies(
                        within(byte_position, 0xED, 0xED)?,
                        all(vec![
                            within(byte_position + 1, 0x80, 0x9F)?,
                            continuation(byte_position + 2)?,
                        ])?,
                    ),
                );
                push_rule(
                    &mut rules,
                    implies(
                        within(byte_position, 0xF0, 0xF0)?,
                        all(vec![
                            within(byte_position + 1, 0x90, 0xBF)?,
                            continuations(byte_position + 2, 2)?,
                        ])?,
                    ),
                );
                push_rule(
                    &mut rules,
                    implies(
                        within(byte_position, 0xF1, 0xF3)?,
                        continuations(byte_position + 1, 3)?,
                    ),
                );
                push_rule(
                    &mut rules,
                    implies(
                        within(byte_position, 0xF4, 0xF4)?,
                        all(vec![
                            within(byte_position + 1, 0x80, 0x8F)?,
                            continuations(byte_position + 2, 2)?,
                        ])?,
                    ),
                );
                let claimed = match byte_position {
                    0 => Proposition::Falsehood,
                    1 => within(0, 0xC2, 0xF4)?,
                    _ => {
                        let mut candidates =
                            Vec::with_capacity(if byte_position >= 3 { 3 } else { 2 });
                        candidates.push(within(byte_position - 1, 0xC2, 0xF4)?);
                        candidates.push(all(vec![
                            within(byte_position - 2, 0xE0, 0xF4)?,
                            continuation(byte_position - 1)?,
                        ])?);
                        if byte_position >= 3 {
                            candidates.push(all(vec![
                                within(byte_position - 3, 0xF0, 0xF4)?,
                                continuations(byte_position - 2, 2)?,
                            ])?);
                        }
                        any(candidates)?
                    }
                };
                push_rule(&mut rules, implies(continuation(byte_position)?, claimed));
                positions.push(any(vec![within(byte_position, 0, 0x7F)?, all(rules)?])?);
            }
            all(positions)
        }
    }
}
