use super::*;

/// Calls can supply elements of a previously unfinished aggregate. Reopen
/// only declarations still missing a value, preserving evaluated helpers,
/// folded subexpressions and the ordinary cycle and arithmetic checks.
pub fn complete_dependent_constants(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    prepared: &mut PreparedSideTable,
) {
    let mut index = DeclarationIndex::default();
    for &item in &syntax.roots.items {
        if let Item::Const(constant) = syntax.items.item(item)
            && let Some(symbol) = resolved.item_symbol(dense_index, item)
        {
            index.consts.push(ConstDeclRecord {
                symbol_id: symbol.raw(),
                item,
                initializer: constant.value(),
            });
            if prepared.symbol_const_id(symbol.raw()).is_none() {
                prepared.set_const_eval_state(symbol.raw(), ConstEvalState::Unvisited);
            }
        } else if matches!(syntax.items.item(item), Item::Trait(_))
            && let Some(symbol) = resolved.item_symbol(dense_index, item)
        {
            index.trait_items.push((symbol.raw(), item));
        }
    }
    index.consts.sort_unstable_by_key(|record| record.symbol_id);
    index
        .trait_items
        .sort_unstable_by_key(|&(symbol_id, _)| symbol_id);
    evaluate_all_constants(syntax, dense_index, resolved, typed, &index, prepared);
}

pub(super) fn evaluate_all_constants(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    index: &DeclarationIndex,
    prepared: &mut PreparedSideTable,
) {
    let inputs = IndexedPreparationInputs {
        syntax,
        dense_index,
        resolved,
        typed,
        index,
    };
    // A shared symbol must select the same initializer as a dependency
    // lookup. Unique declarations already carry the selected record.
    for declarations in index
        .consts
        .chunk_by(|left, right| left.symbol_id == right.symbol_id)
    {
        let record = declarations[0];
        match prepared.const_eval_state(record.symbol_id) {
            ConstEvalState::Evaluated => continue,
            ConstEvalState::Unvisited if declarations.len() == 1 => {
                evaluate_initializer(inputs, prepared, record);
            }
            ConstEvalState::InProgress | ConstEvalState::Unvisited => {
                evaluate_const_symbol(
                    syntax,
                    dense_index,
                    resolved,
                    typed,
                    index,
                    prepared,
                    record.symbol_id,
                );
            }
        }
    }
}

pub(super) fn evaluate_const_symbol(
    syntax: &SyntaxTrees,
    dense_index: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    index: &DeclarationIndex,
    prepared: &mut PreparedSideTable,
    symbol_id: u32,
) -> Option<ConstValueId> {
    if symbol_id == NONE_SENTINEL {
        return None;
    }
    match prepared.const_eval_state(symbol_id) {
        ConstEvalState::Evaluated => return prepared.symbol_const_id(symbol_id),
        ConstEvalState::InProgress => {
            let record = index.const_by_symbol(symbol_id)?;
            let (span_start, span_end) = expression_span_bounds(syntax, record.initializer);
            prepared.record_detailed_refusal(PrepareRefusal {
                kind: PrepareRefusalKind::ConstCycle,
                span_start,
                span_end,
                related_symbol_id: symbol_id,
                specialization: None,
            }, "constant initializers form a dependency cycle: none of them can be evaluated first".to_owned());
            return None;
        }
        ConstEvalState::Unvisited => {}
    }

    let record = index.const_by_symbol(symbol_id)?;
    evaluate_initializer(
        IndexedPreparationInputs {
            syntax,
            dense_index,
            resolved,
            typed,
            index,
        },
        prepared,
        record,
    )
}

fn evaluate_initializer(
    inputs: IndexedPreparationInputs<'_>,
    prepared: &mut PreparedSideTable,
    record: ConstDeclRecord,
) -> Option<ConstValueId> {
    let symbol_id = record.symbol_id;
    prepared.set_const_eval_state(symbol_id, ConstEvalState::InProgress);
    let value_id = evaluate_const_expression(inputs, prepared, record.initializer, true, symbol_id);
    prepared.set_const_eval_state(symbol_id, ConstEvalState::Evaluated);
    if let Some(value_id) = value_id {
        prepared.record_symbol_const(symbol_id, value_id);
    }
    value_id
}

enum ExtentResult {
    Value(ExpressionHandle),
    UnboundProvider,
}

/// Only a closed chain of nullary, unconditional returns can be folded here.
/// Keep each callee in the normal worklist for body and provider checking.
fn extent_result(
    inputs: IndexedPreparationInputs<'_>,
    providers: &[ExplicitProviderBinding],
    mut expression: ExpressionHandle,
    stack: &mut Vec<ExpressionHandle>,
) -> Option<ExtentResult> {
    let IndexedPreparationInputs {
        syntax,
        dense_index: dense,
        resolved,
        typed,
        index,
    } = inputs;
    stack.clear();
    loop {
        let Some(call) = syntax.expressions.call_if_present(expression) else {
            return Some(ExtentResult::Value(expression));
        };
        if !call.arguments.is_empty()
            || !call.machine_arguments.is_empty()
            || !call.target_is_static
            || !call.callee.is_valid()
            || !call.evidence_arguments.is_empty()
            || !call.lifetime_arguments.is_empty()
            || stack.contains(&expression)
        {
            return None;
        }
        stack.push(expression);
        let ExpressionNode::Name {
            members,
            application: None,
        } = syntax.expressions.expression(call.callee)
        else {
            return None;
        };
        let machine = match syntax.expressions.identifier_path_members(*members) {
            [_] => {
                let symbol = resolved
                    .expression_symbol(dense, call.callee)
                    .or_else(|| resolved.expression_symbol(dense, expression))?;
                index.machine_syntax(syntax, index.machine_by_symbol(symbol.raw())?)?
            }
            [owner, method] => {
                let mut traits = index.catalog().trait_items.iter().copied().filter_map(
                    |(requirement, handle)| {
                        let Item::Trait(definition) = syntax.items.item(handle) else {
                            return None;
                        };
                        (definition.is_boundary
                            && definition.name.as_str(syntax) == owner.as_str(syntax))
                        .then_some((requirement, definition))
                    },
                );
                let (requirement, definition) = traits.next()?;
                if traits.next().is_some() || !definition.type_parameters.is_empty() {
                    return None;
                }
                let mut selected = providers
                    .iter()
                    .filter(|row| row.requirement_symbol_id == requirement);
                let Some(provider) = selected.next().map(|row| row.provider_symbol_id) else {
                    return Some(ExtentResult::UnboundProvider);
                };
                if selected.any(|row| row.provider_symbol_id != provider) {
                    return Some(ExtentResult::UnboundProvider);
                }
                let implementation = index.roots_for_symbol(syntax, provider).next()?;
                let Item::Conformance(conformance) = syntax.items.item(implementation) else {
                    return None;
                };
                if conformance.trait_name.as_str(syntax) != owner.as_str(syntax)
                    || !conformance.type_parameters.is_empty()
                {
                    return None;
                }
                let mut methods = syntax
                    .items
                    .conformance_members(conformance.members)
                    .iter()
                    .filter_map(|member| {
                        let ConformanceMember::Machine(machine) = member else {
                            return None;
                        };
                        (machine.name.as_str(syntax) == method.as_str(syntax)).then_some(machine)
                    });
                let selected = methods.next()?;
                if methods.next().is_some() {
                    return None;
                }
                selected
            }
            _ => return None,
        };
        let [entry] = syntax.items.state_handles(machine.states) else {
            return None;
        };
        let state = syntax.items.state(*entry);
        if machine.bodyless
            || machine.boundary
            || machine.blocks
            || machine.suspends
            || !machine.invokes.is_empty()
            || !machine.service_reaches.is_empty()
            || !machine.contracts.is_empty()
            || !state.contracts.is_empty()
            || !machine.type_parameters.is_empty()
            || !state.parameters.is_empty()
            || !state.return_type.is_valid()
            || dense
                .type_reference_slot(state.return_type)
                .and_then(|slot| typed.type_reference_type(slot))
                != Some(TypeId::U64)
        {
            return None;
        }
        let [statement] = syntax.items.statements(state.statements) else {
            return None;
        };
        expression = match syntax.statements.statement(*statement) {
            StatementNode::Expression(value) => *value,
            StatementNode::Transition(transition_handle)
                if {
                    let transition = syntax.statements.transition(*transition_handle);
                    matches!(transition.guard, TransitionGuardNode::Always)
                        && transition.patterns.is_empty()
                        && !transition.continuation.is_valid()
                } =>
            {
                let transition = syntax.statements.transition(*transition_handle);
                match syntax.statements.transition_target(transition.target) {
                    syntax_trees::statement::TransitionTargetNode::Value(value) => *value,
                    syntax_trees::statement::TransitionTargetNode::Named(_)
                    | syntax_trees::statement::TransitionTargetNode::Terminal => return None,
                }
            }
            StatementNode::Assembly(_)
            | StatementNode::RootBinding(_)
            | StatementNode::AssemblyFact(_)
            | StatementNode::Assignment(_)
            | StatementNode::Call(_)
            | StatementNode::ProofOutputBindingStatement(_)
            | StatementNode::LocalData(_)
            | StatementNode::Transition(_)
            | StatementNode::Dispatch(_)
            | StatementNode::AuthoredAssembly(_) => return None,
        };
    }
}

pub(super) fn prepare_called_extents(
    syntax: &SyntaxTrees,
    dense: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    index: &DeclarationIndex,
    providers: &[ExplicitProviderBinding],
    prepared: &mut PreparedSideTable,
) {
    let mut stack = Vec::new();
    let inputs = IndexedPreparationInputs {
        syntax,
        dense_index: dense,
        resolved,
        typed,
        index,
    };
    for &expression in &index.fixed_array_extent_calls {
        let Some(slot) = dense.expression_slot(expression) else {
            continue;
        };
        let result = match extent_result(inputs, providers, expression, &mut stack) {
            Some(ExtentResult::Value(result)) => result,
            Some(ExtentResult::UnboundProvider) => {
                prepared.unbound_extent_slots.push(slot);
                continue;
            }
            None => continue,
        };
        if let Some(value) = evaluate_const_expression(inputs, prepared, result, false, 0)
            && matches!(
                prepared.const_value(value),
                Some(PreparedConstValue::Uint(_))
            )
        {
            prepared.record_expression_const(slot, value);
        }
    }
}

#[inline]
pub(super) fn expression_span_bounds(
    syntax: &SyntaxTrees,
    expression: ExpressionHandle,
) -> (u64, u64) {
    let source_span = syntax.expressions.source_span(expression);
    (source_span.span.start as u64, source_span.span.end as u64)
}

#[inline]
pub(super) fn resolved_expression_symbol_by_slot(
    resolved: &ResolvedSideTable,
    slot: u32,
) -> Option<u32> {
    resolved
        .expr_syms
        .as_slice()
        .get(slot as usize)
        .copied()
        .filter(|&raw| raw != NONE_SENTINEL)
}

pub(super) fn evaluate_const_expression(
    inputs: IndexedPreparationInputs<'_>,
    prepared: &mut PreparedSideTable,
    expression: ExpressionHandle,
    require_const: bool,
    owner_symbol_id: u32,
) -> Option<ConstValueId> {
    evaluate_const_expression_in_env(
        inputs,
        prepared,
        expression,
        ConstEvalContext {
            require_const,
            owner_symbol_id,
            spec_const_env: &[],
        },
    )
}

pub(super) fn evaluate_const_expression_in_env(
    inputs: IndexedPreparationInputs<'_>,
    prepared: &mut PreparedSideTable,
    expression: ExpressionHandle,
    context: ConstEvalContext<'_>,
) -> Option<ConstValueId> {
    if !expression.is_valid() {
        return None;
    }
    let expression_slot = inputs.dense_index.expression_slot(expression)?;
    if context.spec_const_env.is_empty() {
        let existing = prepared.expression_const_id(expression_slot);
        if existing.is_some() {
            return existing;
        }
    }
    evaluate_const_expression_inner(inputs, prepared, expression, expression_slot, context)
}

pub(super) fn evaluate_const_expression_inner(
    inputs: IndexedPreparationInputs<'_>,
    prepared: &mut PreparedSideTable,
    expression: ExpressionHandle,
    expression_slot: u32,
    context: ConstEvalContext<'_>,
) -> Option<ConstValueId> {
    let IndexedPreparationInputs {
        syntax,
        dense_index,
        resolved,
        typed,
        index,
    } = inputs;
    let ConstEvalContext {
        require_const,
        owner_symbol_id,
        spec_const_env,
    } = context;
    let folded_value: Option<PreparedConstValue> = match syntax.expressions.expression(expression) {
        ExpressionNode::Boolean(value) => Some(PreparedConstValue::Bool(*value)),
        ExpressionNode::Integer(literal) => {
            let expr_type = typed.expression_type(expression_slot);
            let is_signed = expr_type.is_some_and(|type_id| {
                unwrap_carrier_type_row(type_id, typed)
                    .is_some_and(|row| row.kind == TypeKind::Int && row.data_first == 1)
            });
            let bit_width = expr_type.and_then(|type_id| integer_carrier_bit_width(type_id, typed));
            if is_signed || literal.is_negative() {
                if let Some(signed_value) = literal.value_i64() {
                    Some(PreparedConstValue::Int(signed_value))
                } else if let Some(encoded) = wide_integer_literal(literal, true, bit_width) {
                    let value_id = prepared.push_payload(encoded);
                    if spec_const_env.is_empty() {
                        prepared.record_expression_const(expression_slot, value_id);
                    }
                    prepared.metrics.const_folded_count =
                        prepared.metrics.const_folded_count.saturating_add(1);
                    return Some(value_id);
                } else {
                    if require_const {
                        let (span_start, span_end) = expression_span_bounds(syntax, expression);
                        prepared.record_refusal(PrepareRefusal {
                            kind: PrepareRefusalKind::ConstOverflow,
                            span_start,
                            span_end,
                            related_symbol_id: owner_symbol_id,
                            specialization: None,
                        });
                    }
                    None
                }
            } else if let Some(unsigned_value) = literal.value_u64() {
                Some(PreparedConstValue::Uint(unsigned_value))
            } else if let Some(encoded) = wide_integer_literal(literal, false, bit_width) {
                let value_id = prepared.push_payload(encoded);
                if spec_const_env.is_empty() {
                    prepared.record_expression_const(expression_slot, value_id);
                }
                prepared.metrics.const_folded_count =
                    prepared.metrics.const_folded_count.saturating_add(1);
                return Some(value_id);
            } else {
                if require_const {
                    let (span_start, span_end) = expression_span_bounds(syntax, expression);
                    prepared.record_refusal(PrepareRefusal {
                        kind: PrepareRefusalKind::ConstOverflow,
                        span_start,
                        span_end,
                        related_symbol_id: owner_symbol_id,
                        specialization: None,
                    });
                }
                None
            }
        }
        ExpressionNode::Float(spelling) => {
            let literal = spelling.literal(syntax)?;
            let format = literal.landing().or_else(|| {
                let ty = typed.expression_type(expression_slot)?;
                let row = typed.type_pool.row(ty)?;
                if row.kind == TypeKind::Float {
                    match row.data_first {
                        32 => Some(numeric_literals::FloatFormat::F32),
                        64 => Some(numeric_literals::FloatFormat::F64),
                        _ => None,
                    }
                } else {
                    None
                }
            })?;
            Some(PreparedConstValue::FloatBits(
                literal.with_landing(format).landed_f64().to_bits(),
            ))
        }
        ExpressionNode::UndeterminedNaN(format) => {
            let value_id =
                prepared.push_evaluated_constant(EvaluatedConstant::UndeterminedNaN(*format));
            prepared.record_expression_const(expression_slot, value_id);
            prepared.metrics.const_folded_count =
                prepared.metrics.const_folded_count.saturating_add(1);
            return Some(value_id);
        }
        ExpressionNode::String(source_bytes) => {
            let value_id =
                prepared.push_payload(PreparedPayload::Bytes(source_bytes.as_ref().into()));
            prepared.record_expression_const(expression_slot, value_id);
            prepared.metrics.const_folded_count =
                prepared.metrics.const_folded_count.saturating_add(1);
            return Some(value_id);
        }
        ExpressionNode::ZeroValue(type_ref) => {
            let target_type = dense_index
                .type_reference_slot(*type_ref)
                .and_then(|slot| typed.type_reference_type(slot))
                .or_else(|| typed.expression_type(expression_slot));
            target_type.and_then(|type_id| zero_value_const(type_id, typed))
        }
        ExpressionNode::Block(block) => {
            if block.statements.is_empty() && block.tail.is_valid() {
                let tail_id =
                    evaluate_const_expression_in_env(inputs, prepared, block.tail, context)?;
                if spec_const_env.is_empty() {
                    prepared.record_expression_const(expression_slot, tail_id);
                }
                return Some(tail_id);
            }
            if require_const {
                let (span_start, span_end) = expression_span_bounds(syntax, expression);
                prepared.record_refusal(PrepareRefusal {
                    kind: PrepareRefusalKind::NonConstExpression,
                    span_start,
                    span_end,
                    related_symbol_id: owner_symbol_id,
                    specialization: None,
                });
            }
            return None;
        }
        ExpressionNode::ArrayLiteral(elements) => {
            let element_handles = syntax.expressions.expression_handles(*elements);
            let mut evaluated_elements = Vec::with_capacity(element_handles.len());
            for &element_expr in element_handles {
                let element_id =
                    evaluate_const_expression_in_env(inputs, prepared, element_expr, context)?;
                evaluated_elements.push(prepared.const_value(element_id)?);
            }
            let value_id = prepared.push_payload(PreparedPayload::Array(evaluated_elements.into()));
            if spec_const_env.is_empty() {
                prepared.record_expression_const(expression_slot, value_id);
            }
            prepared.metrics.const_folded_count =
                prepared.metrics.const_folded_count.saturating_add(1);
            return Some(value_id);
        }
        ExpressionNode::StructLiteral(literal_handle) => {
            let literal = syntax.expressions.struct_literal(*literal_handle);
            let fields = syntax.expressions.struct_fields(literal.fields);
            let mut evaluated_fields = Vec::with_capacity(fields.len());
            for field in fields {
                let field_id =
                    evaluate_const_expression_in_env(inputs, prepared, field.value, context)?;
                evaluated_fields.push((
                    Box::from(field.name.as_str(syntax)),
                    prepared.const_value(field_id)?,
                ));
            }
            let value_id = prepared.push_payload(PreparedPayload::Record {
                owner: resolved
                    .expression_symbol(dense_index, expression)
                    .map(|symbol| symbols::SymbolHandle::from_parts(symbol.raw(), 1)),
                application: typed
                    .expression_type(expression_slot)
                    .filter(|ty| typed.type_pool.kind(*ty) == Some(TypeKind::GenericInstance)),
                name: Box::from(literal.constructor_name.as_str(syntax)),
                fields: evaluated_fields.into(),
            });
            if spec_const_env.is_empty() {
                prepared.record_expression_const(expression_slot, value_id);
            }
            prepared.metrics.const_folded_count =
                prepared.metrics.const_folded_count.saturating_add(1);
            return Some(value_id);
        }
        ExpressionNode::Indexed(indexed) => {
            let index_id =
                evaluate_const_expression_in_env(inputs, prepared, indexed.index, context)?;
            let index_val = match prepared.const_value(index_id)? {
                PreparedConstValue::Uint(value) => usize::try_from(value).ok(),
                PreparedConstValue::Int(value) => usize::try_from(value).ok(),
                PreparedConstValue::Bool(_)
                | PreparedConstValue::FloatBits(_)
                | PreparedConstValue::NullaryCase { .. }
                | PreparedConstValue::EvaluatedRef { .. } => None,
            };
            let Some(element_index) = index_val else {
                if require_const {
                    let (span_start, span_end) = expression_span_bounds(syntax, expression);
                    record_const_refusal_if_required(
                        require_const,
                        PrepareRefusalKind::ConstOverflow,
                        span_start,
                        span_end,
                        owner_symbol_id,
                        prepared,
                    );
                }
                return None;
            };
            let resolved_collection = if indexed.collection.is_valid() {
                match syntax.expressions.expression(indexed.collection) {
                    ExpressionNode::ArrayLiteral(elements) => Some(*elements),
                    ExpressionNode::Name { .. } => resolved
                        .expression_symbol(dense_index, indexed.collection)
                        .and_then(|symbol| index.const_by_symbol(symbol.raw()))
                        .and_then(|const_decl| {
                            match syntax.expressions.expression(const_decl.initializer) {
                                ExpressionNode::ArrayLiteral(elements) => Some(*elements),
                                ExpressionNode::Match(_)
                                | ExpressionNode::Block(_)
                                | ExpressionNode::SavedSubject(_)
                                | ExpressionNode::Atomic(_)
                                | ExpressionNode::Binary(_)
                                | ExpressionNode::Boolean(_)
                                | ExpressionNode::Cast(_)
                                | ExpressionNode::Call(_)
                                | ExpressionNode::Float(_)
                                | ExpressionNode::UndeterminedNaN(_)
                                | ExpressionNode::Indexed(_)
                                | ExpressionNode::Integer(_)
                                | ExpressionNode::Membership(_)
                                | ExpressionNode::Member(_)
                                | ExpressionNode::Borrow(_)
                                | ExpressionNode::Name { .. }
                                | ExpressionNode::Range(_)
                                | ExpressionNode::RequirementBinding(_)
                                | ExpressionNode::StructLiteral(_)
                                | ExpressionNode::String(_)
                                | ExpressionNode::Unary(_)
                                | ExpressionNode::TypeExpression(_)
                                | ExpressionNode::ZeroValue(_) => None,
                            }
                        }),
                    ExpressionNode::Match(_)
                    | ExpressionNode::Block(_)
                    | ExpressionNode::SavedSubject(_)
                    | ExpressionNode::Atomic(_)
                    | ExpressionNode::Binary(_)
                    | ExpressionNode::Boolean(_)
                    | ExpressionNode::Cast(_)
                    | ExpressionNode::Call(_)
                    | ExpressionNode::Float(_)
                    | ExpressionNode::UndeterminedNaN(_)
                    | ExpressionNode::Indexed(_)
                    | ExpressionNode::Integer(_)
                    | ExpressionNode::Membership(_)
                    | ExpressionNode::Member(_)
                    | ExpressionNode::Borrow(_)
                    | ExpressionNode::Range(_)
                    | ExpressionNode::RequirementBinding(_)
                    | ExpressionNode::StructLiteral(_)
                    | ExpressionNode::String(_)
                    | ExpressionNode::Unary(_)
                    | ExpressionNode::TypeExpression(_)
                    | ExpressionNode::ZeroValue(_) => None,
                }
            } else {
                None
            };
            if let Some(elements) = resolved_collection {
                let handles = syntax.expressions.expression_handles(elements);
                let Some(&element_expr) = handles.get(element_index) else {
                    if require_const {
                        let (span_start, span_end) = expression_span_bounds(syntax, expression);
                        record_const_refusal_if_required(
                            require_const,
                            PrepareRefusalKind::ConstOverflow,
                            span_start,
                            span_end,
                            owner_symbol_id,
                            prepared,
                        );
                    }
                    return None;
                };
                let element_id =
                    evaluate_const_expression_in_env(inputs, prepared, element_expr, context)?;
                if spec_const_env.is_empty() {
                    prepared.record_expression_const(expression_slot, element_id);
                }
                prepared.metrics.projection_folded_count =
                    prepared.metrics.projection_folded_count.saturating_add(1);
                return Some(element_id);
            }
            if !spec_const_env.is_empty()
                && indexed.collection.is_valid()
                && let Some(collection_id) = evaluate_const_expression_in_env(
                    inputs,
                    prepared,
                    indexed.collection,
                    ConstEvalContext {
                        require_const: false,
                        ..context
                    },
                )
                && let Some(element_value) =
                    prepared.const_array_element(collection_id, element_index)
            {
                let element_id = prepared.push_const_value(element_value);
                prepared.metrics.projection_folded_count =
                    prepared.metrics.projection_folded_count.saturating_add(1);
                return Some(element_id);
            }
            if require_const {
                let (span_start, span_end) = expression_span_bounds(syntax, expression);
                prepared.record_refusal(PrepareRefusal {
                    kind: PrepareRefusalKind::NonConstExpression,
                    span_start,
                    span_end,
                    related_symbol_id: owner_symbol_id,
                    specialization: None,
                });
            }
            return None;
        }
        ExpressionNode::Member(member_handle) => {
            let member = syntax.expressions.member(*member_handle);
            let resolved_struct = if member.receiver.is_valid() {
                match syntax.expressions.expression(member.receiver) {
                    ExpressionNode::StructLiteral(literal_handle) => {
                        Some(syntax.expressions.struct_literal(*literal_handle).fields)
                    }
                    ExpressionNode::Name { .. } => resolved
                        .expression_symbol(dense_index, member.receiver)
                        .and_then(|symbol| index.const_by_symbol(symbol.raw()))
                        .and_then(|const_decl| {
                            match syntax.expressions.expression(const_decl.initializer) {
                                ExpressionNode::StructLiteral(literal_handle) => {
                                    Some(syntax.expressions.struct_literal(*literal_handle).fields)
                                }
                                ExpressionNode::Match(_)
                                | ExpressionNode::Block(_)
                                | ExpressionNode::SavedSubject(_)
                                | ExpressionNode::ArrayLiteral(_)
                                | ExpressionNode::Atomic(_)
                                | ExpressionNode::Binary(_)
                                | ExpressionNode::Boolean(_)
                                | ExpressionNode::Cast(_)
                                | ExpressionNode::Call(_)
                                | ExpressionNode::Float(_)
                                | ExpressionNode::UndeterminedNaN(_)
                                | ExpressionNode::Indexed(_)
                                | ExpressionNode::Integer(_)
                                | ExpressionNode::Membership(_)
                                | ExpressionNode::Member(_)
                                | ExpressionNode::Borrow(_)
                                | ExpressionNode::Name { .. }
                                | ExpressionNode::Range(_)
                                | ExpressionNode::RequirementBinding(_)
                                | ExpressionNode::String(_)
                                | ExpressionNode::Unary(_)
                                | ExpressionNode::TypeExpression(_)
                                | ExpressionNode::ZeroValue(_) => None,
                            }
                        }),
                    ExpressionNode::Match(_)
                    | ExpressionNode::Block(_)
                    | ExpressionNode::SavedSubject(_)
                    | ExpressionNode::ArrayLiteral(_)
                    | ExpressionNode::Atomic(_)
                    | ExpressionNode::Binary(_)
                    | ExpressionNode::Boolean(_)
                    | ExpressionNode::Cast(_)
                    | ExpressionNode::Call(_)
                    | ExpressionNode::Float(_)
                    | ExpressionNode::UndeterminedNaN(_)
                    | ExpressionNode::Indexed(_)
                    | ExpressionNode::Integer(_)
                    | ExpressionNode::Membership(_)
                    | ExpressionNode::Member(_)
                    | ExpressionNode::Borrow(_)
                    | ExpressionNode::Range(_)
                    | ExpressionNode::RequirementBinding(_)
                    | ExpressionNode::String(_)
                    | ExpressionNode::Unary(_)
                    | ExpressionNode::TypeExpression(_)
                    | ExpressionNode::ZeroValue(_) => None,
                }
            } else {
                None
            };
            if let Some(literal_fields) = resolved_struct {
                let fields = syntax.expressions.struct_fields(literal_fields);
                let target_field = if let Some(position) = member.position {
                    fields.get(position as usize)
                } else {
                    let target_name = member.member.as_str(syntax);
                    fields
                        .iter()
                        .find(|field| field.name.as_str(syntax) == target_name)
                };
                if let Some(field) = target_field {
                    let field_id =
                        evaluate_const_expression_in_env(inputs, prepared, field.value, context)?;
                    if spec_const_env.is_empty() {
                        prepared.record_expression_const(expression_slot, field_id);
                    }
                    prepared.metrics.projection_folded_count =
                        prepared.metrics.projection_folded_count.saturating_add(1);
                    return Some(field_id);
                }
            }
            if !spec_const_env.is_empty()
                && member.receiver.is_valid()
                && let Some(receiver_id) = evaluate_const_expression_in_env(
                    inputs,
                    prepared,
                    member.receiver,
                    ConstEvalContext {
                        require_const: false,
                        ..context
                    },
                )
                && let Some(field_value) =
                    prepared.const_record_field(receiver_id, member.member.as_str(syntax))
            {
                let field_id = prepared.push_const_value(field_value);
                prepared.metrics.projection_folded_count =
                    prepared.metrics.projection_folded_count.saturating_add(1);
                return Some(field_id);
            }
            if require_const {
                let (span_start, span_end) = expression_span_bounds(syntax, expression);
                prepared.record_refusal(PrepareRefusal {
                    kind: PrepareRefusalKind::NonConstExpression,
                    span_start,
                    span_end,
                    related_symbol_id: owner_symbol_id,
                    specialization: None,
                });
            }
            return None;
        }
        ExpressionNode::Name { .. } => {
            let symbol = SymbolId::new(resolved_expression_symbol_by_slot(
                resolved,
                expression_slot,
            )?)?;
            if let Some(&(_, value)) = spec_const_env
                .iter()
                .find(|(parameter, _)| *parameter == symbol)
            {
                return Some(value);
            }
            let target_symbol = symbol.raw();
            if index.const_by_symbol(target_symbol).is_some() {
                let value_id = evaluate_const_symbol(
                    syntax,
                    dense_index,
                    resolved,
                    typed,
                    index,
                    prepared,
                    target_symbol,
                )?;
                if spec_const_env.is_empty() {
                    prepared.record_expression_const(expression_slot, value_id);
                }
                return Some(value_id);
            } else if require_const || resolved.variant_owner(symbol).is_some() {
                Some(PreparedConstValue::NullaryCase {
                    symbol_id: target_symbol,
                })
            } else {
                None
            }
        }
        ExpressionNode::Unary(unary) => {
            let operand_id =
                evaluate_const_expression_in_env(inputs, prepared, unary.operand, context)?;
            let operand_value = prepared.const_value(operand_id)?;
            match (unary.operator, operand_value) {
                (UnaryOperator::LogicalNot, PreparedConstValue::Bool(flag)) => {
                    Some(PreparedConstValue::Bool(!flag))
                }
                (UnaryOperator::BitwiseNot, PreparedConstValue::Uint(value)) => {
                    Some(PreparedConstValue::Uint(!value))
                }
                (UnaryOperator::BitwiseNot, PreparedConstValue::Int(value)) => {
                    Some(PreparedConstValue::Int(!value))
                }
                _ => None,
            }
        }
        ExpressionNode::Binary(binary) => {
            let mut fractional = false;
            let mut fractional_expr = None;
            if let Some(format @ (TypeId::F32 | TypeId::F64)) =
                typed.expression_type(expression_slot)
                && let Some(value) = anonymous_float_value(syntax, expression)
            {
                let rounded = if format == TypeId::F32 {
                    f64::from(value.to_f32())
                } else {
                    value.to_f64()
                };
                Some(PreparedConstValue::FloatBits(rounded.to_bits()))
            } else if !require_const
                && binary.policy == ArithmeticDomain::Exact
                && let Some((numerator, denominator)) = evaluate_exact_rational_const(
                    syntax,
                    expression,
                    &mut fractional,
                    &mut fractional_expr,
                )
            {
                if let Some((kind, detail)) = integer_landing_refusal(
                    typed,
                    expression_slot,
                    numerator,
                    denominator,
                    fractional,
                ) {
                    let (span_start, span_end) =
                        expression_span_bounds(syntax, fractional_expr.unwrap_or(expression));
                    prepared.record_detailed_refusal(
                        PrepareRefusal {
                            kind,
                            span_start,
                            span_end,
                            related_symbol_id: owner_symbol_id,
                            specialization: None,
                        },
                        detail,
                    );
                    return None;
                }
                if denominator != 1 {
                    return None;
                }
                if let Ok(unsigned_value) = u64::try_from(numerator) {
                    Some(PreparedConstValue::Uint(unsigned_value))
                } else if let Ok(signed_value) = i64::try_from(numerator) {
                    Some(PreparedConstValue::Int(signed_value))
                } else {
                    None
                }
            } else {
                let left_id =
                    evaluate_const_expression_in_env(inputs, prepared, binary.left, context)?;
                let right_id =
                    evaluate_const_expression_in_env(inputs, prepared, binary.right, context)?;
                let left_value = prepared.const_value(left_id)?;
                let right_value = prepared.const_value(right_id)?;
                if is_deferred_layout_query_const(prepared, left_value)
                    || is_deferred_layout_query_const(prepared, right_value)
                {
                    let value_id =
                        prepared.push_payload(PreparedPayload::DeferredLayout { expression_slot });
                    prepared.record_expression_const(expression_slot, value_id);
                    prepared.metrics.const_folded_count =
                        prepared.metrics.const_folded_count.saturating_add(1);
                    return Some(value_id);
                }
                let result_bit_width = typed
                    .expression_type(expression_slot)
                    .and_then(|type_id| integer_carrier_bit_width(type_id, typed));
                let untyped_division = binary.operator == BinaryOperator::Divide
                    && is_untyped_numeric_const_expr(syntax, binary.left)
                    && is_untyped_numeric_const_expr(syntax, binary.right);
                let (span_start, span_end) = if require_const {
                    expression_span_bounds(syntax, expression)
                } else {
                    (0, 0)
                };
                evaluate_binary_const(
                    BinaryConstOperation {
                        operator: binary.operator,
                        policy: binary.policy,
                        negation: binary.negation,
                        bit_width: result_bit_width,
                        untyped_division,
                    },
                    left_value,
                    right_value,
                    ConstDiagnosticSite {
                        span_start,
                        span_end,
                        owner_symbol_id,
                        require_const,
                    },
                    prepared,
                )
            }
        }
        ExpressionNode::Cast(cast_handle) => {
            let cast = syntax.expressions.cast(*cast_handle);
            let inner_id = evaluate_const_expression_in_env(inputs, prepared, cast.value, context)?;
            let inner_value = prepared.const_value(inner_id)?;
            if is_deferred_layout_query_const(prepared, inner_value) {
                prepared.record_expression_const(expression_slot, inner_id);
                return Some(inner_id);
            }
            let target_type = dense_index
                .type_reference_slot(cast.target_type)
                .and_then(|slot| typed.type_reference_type(slot));
            let (span_start, span_end) = if require_const {
                expression_span_bounds(syntax, expression)
            } else {
                (0, 0)
            };
            evaluate_cast_const(
                inner_value,
                target_type,
                typed,
                ConstDiagnosticSite {
                    span_start,
                    span_end,
                    owner_symbol_id,
                    require_const,
                },
                prepared,
            )
        }
        ExpressionNode::Call(call) => {
            if let Some(CallRouteKind::DataLayout(query)) = resolved
                .call_route_for_slot(expression_slot)
                .map(|route| route.kind)
                && call.arguments.is_empty()
            {
                let Some(operand) = layout_type_operand(syntax, call) else {
                    let (span_start, span_end) = expression_span_bounds(syntax, expression);
                    prepared.record_refusal(PrepareRefusal {
                        kind: PrepareRefusalKind::StaticArityMismatch,
                        span_start,
                        span_end,
                        related_symbol_id: owner_symbol_id,
                        specialization: None,
                    });
                    return None;
                };
                let geometry = layout_queries::geometry(
                    syntax,
                    dense_index,
                    expression_slot,
                    typed,
                    index,
                    prepared,
                    operand,
                );
                let value_id = if let Some(layout) = geometry {
                    let bytes = match query {
                        DataLayoutQueryKind::Size => layout.byte_size,
                        DataLayoutQueryKind::Alignment => layout.byte_alignment,
                    };
                    prepared.push_const_value(PreparedConstValue::Uint(bytes))
                } else {
                    prepared.push_payload(PreparedPayload::DeferredLayout { expression_slot })
                };
                prepared.record_expression_const(expression_slot, value_id);
                prepared.metrics.const_folded_count =
                    prepared.metrics.const_folded_count.saturating_add(1);
                return Some(value_id);
            }
            if !require_const {
                return None;
            }
            // Pure compile-time machine calls in top-level `const` initializers
            // (e.g. `const PLUGIN_ENTRY: LayoutStorage<...> = make_plugin_entry()`) are
            // evaluated by the compile-time Psi evaluator rather than Stage 04 scalar folding;
            // unresolved, boundary, or effectful calls remain strictly refused fail-closed.
            let callee_sym = typed
                .call_target_for_expression(expression_slot)
                .or_else(|| resolved_expression_symbol_by_slot(resolved, expression_slot))
                .or_else(|| {
                    call.callee
                        .is_valid()
                        .then(|| resolved.expression_symbol(dense_index, call.callee))
                        .flatten()
                        .map(|sym| sym.raw())
                });
            let is_pure_declared_machine = callee_sym
                .and_then(|sym| index.machine_by_symbol(sym))
                .is_some_and(|record| {
                    !record.is_bodyless
                        && match record.body_source {
                            MachineBodySource::RootItem(handle) => {
                                matches!(
                                    syntax.items.item(handle),
                                    Item::Machine(machine)
                                        if machine.service_reaches.is_empty()
                                            && machine.invokes.is_empty()
                                )
                            }
                            MachineBodySource::ConformanceMember { .. }
                            | MachineBodySource::TraitDefault { .. } => false,
                        }
                });
            if is_pure_declared_machine {
                return None;
            }
            let (span_start, span_end) = expression_span_bounds(syntax, expression);
            prepared.record_refusal(PrepareRefusal {
                kind: PrepareRefusalKind::NonConstExpression,
                span_start,
                span_end,
                related_symbol_id: owner_symbol_id,
                specialization: None,
            });
            None
        }
        ExpressionNode::RequirementBinding(binding) => {
            if binding.machine.is_valid()
                && resolved
                    .expression_symbol(dense_index, binding.machine)
                    .is_some()
            {
                return None;
            }
            if require_const {
                let (span_start, span_end) = expression_span_bounds(syntax, expression);
                prepared.record_refusal(PrepareRefusal {
                    kind: PrepareRefusalKind::NonConstExpression,
                    span_start,
                    span_end,
                    related_symbol_id: owner_symbol_id,
                    specialization: None,
                });
            }
            None
        }
        ExpressionNode::Match(_)
        | ExpressionNode::SavedSubject(_)
        | ExpressionNode::Atomic(_)
        | ExpressionNode::Membership(_)
        | ExpressionNode::Borrow(_)
        | ExpressionNode::Range(_)
        | ExpressionNode::TypeExpression(_) => {
            if require_const {
                let (span_start, span_end) = expression_span_bounds(syntax, expression);
                prepared.record_refusal(PrepareRefusal {
                    kind: PrepareRefusalKind::NonConstExpression,
                    span_start,
                    span_end,
                    related_symbol_id: owner_symbol_id,
                    specialization: None,
                });
            }
            None
        }
    };

    let value = folded_value?;
    let value_id = prepared.push_const_value(value);
    if spec_const_env.is_empty() {
        prepared.record_expression_const(expression_slot, value_id);
    }
    prepared.metrics.const_folded_count = prepared.metrics.const_folded_count.saturating_add(1);
    Some(value_id)
}

pub(super) const LOCAL_CONST_TAG: u32 = 0x8000_0000;

pub(super) struct OverlayBodyConstEvalScope<'a> {
    pub(super) expression_type: Option<TypeId>,
    pub(super) expression_symbol: Option<u32>,
    pub(super) spec_base: u32,
    pub(super) spec_count: u32,
    pub(super) folded_consts: &'a [u32],
    pub(super) owner_symbol_id: u32,
    pub(super) spec_const_env: &'a [(SymbolId, u32)],
    pub(super) local_const_base: usize,
}

pub(super) enum OverlayFoldOutcome {
    None,
    Folded {
        raw_id: u32,
        const_folded_delta: u32,
        projection_folded_delta: u32,
    },
    NeedsSerial,
}

pub(super) struct BodyConstEvalScope<'a> {
    pub(super) expression_type: Option<TypeId>,
    pub(super) expression_symbol: Option<u32>,
    pub(super) spec_base: u32,
    pub(super) spec_count: u32,
    pub(super) folded_consts: &'a [u32],
    pub(super) owner_symbol_id: u32,
    pub(super) spec_const_env: &'a [(SymbolId, ConstValueId)],
}

struct CommonBodyFoldScope<'a> {
    expression_type: Option<TypeId>,
    expression_symbol: Option<u32>,
    spec_base: u32,
    spec_count: u32,
    folded_consts: &'a [u32],
    owner_symbol_id: u32,
}

enum BodyFoldStep {
    None,
    Folded {
        raw_id: u32,
        const_folded_delta: u32,
        projection_folded_delta: u32,
    },
    NeedsSerial,
}

#[inline]
fn body_child_raw_const_id(
    dense_index: &DenseSyntaxIndex,
    spec_base: u32,
    spec_count: u32,
    folded_consts: &[u32],
    child: ExpressionHandle,
) -> Option<u32> {
    if !child.is_valid() {
        return None;
    }
    let slot = dense_index.expression_slot(child)?;
    let local = slot.checked_sub(spec_base)?;
    if local >= spec_count {
        return None;
    }
    let raw = *folded_consts.get(local as usize)?;
    (raw != NONE_SENTINEL).then_some(raw)
}

#[inline]
fn resolve_overlay_const_value(
    prepared: &PreparedSideTable,
    local_consts: &[PreparedConstValue],
    local_const_base: usize,
    raw_id: u32,
) -> Option<PreparedConstValue> {
    if raw_id == NONE_SENTINEL {
        return None;
    }
    if (raw_id & LOCAL_CONST_TAG) != 0 {
        let offset = (raw_id & !LOCAL_CONST_TAG) as usize;
        local_consts.get(local_const_base + offset).copied()
    } else {
        prepared.const_value(ConstValueId::new(raw_id)?)
    }
}

/// Monomorphic storage adapter shared by the read-only parallel overlay and the
/// mutating serial body constant folder. `OverlayConstFoldStore::prepared_mut`
/// is statically `None`, so LLVM folds serial-only branches directly to
/// `BodyFoldStep::NeedsSerial` with zero dynamic dispatch.
trait ConstFoldStore {
    fn prepared(&self) -> &PreparedSideTable;
    fn prepared_mut(&mut self) -> Option<&mut PreparedSideTable>;
    fn prepared_mut_and_env(
        &mut self,
    ) -> Option<(&mut PreparedSideTable, &[(SymbolId, ConstValueId)])>;
    fn spec_const_env_is_empty(&self) -> bool;
    fn lookup_spec_const(&self, symbol: SymbolId) -> Option<u32>;
    fn resolve_value(&self, raw_id: u32) -> Option<PreparedConstValue>;
    fn as_prepared_const_id(&self, raw_id: u32) -> Option<ConstValueId>;
    fn push_value(
        &mut self,
        value: PreparedConstValue,
        const_folded_delta: u32,
        projection_folded_delta: u32,
    ) -> BodyFoldStep;
    fn record_passthrough_projection(&mut self, raw_id: u32) -> BodyFoldStep;
}

struct OverlayConstFoldStore<'a> {
    prepared: &'a PreparedSideTable,
    spec_const_env: &'a [(SymbolId, u32)],
    local_consts: &'a mut Vec<PreparedConstValue>,
    local_const_base: usize,
}

impl ConstFoldStore for OverlayConstFoldStore<'_> {
    #[inline(always)]
    fn prepared(&self) -> &PreparedSideTable {
        self.prepared
    }

    #[inline(always)]
    fn prepared_mut(&mut self) -> Option<&mut PreparedSideTable> {
        None
    }

    #[inline(always)]
    fn prepared_mut_and_env(
        &mut self,
    ) -> Option<(&mut PreparedSideTable, &[(SymbolId, ConstValueId)])> {
        None
    }

    #[inline(always)]
    fn spec_const_env_is_empty(&self) -> bool {
        self.spec_const_env.is_empty()
    }

    #[inline]
    fn lookup_spec_const(&self, symbol: SymbolId) -> Option<u32> {
        self.spec_const_env
            .iter()
            .find(|(parameter, _)| *parameter == symbol)
            .map(|&(_, raw_id)| raw_id)
    }

    #[inline]
    fn resolve_value(&self, raw_id: u32) -> Option<PreparedConstValue> {
        resolve_overlay_const_value(
            self.prepared,
            self.local_consts,
            self.local_const_base,
            raw_id,
        )
    }

    #[inline(always)]
    fn as_prepared_const_id(&self, raw_id: u32) -> Option<ConstValueId> {
        ((raw_id & LOCAL_CONST_TAG) == 0)
            .then(|| ConstValueId::new(raw_id))
            .flatten()
    }

    #[inline]
    fn push_value(
        &mut self,
        value: PreparedConstValue,
        const_folded_delta: u32,
        projection_folded_delta: u32,
    ) -> BodyFoldStep {
        let local_offset = (self.local_consts.len() - self.local_const_base) as u32;
        if local_offset >= LOCAL_CONST_TAG {
            return BodyFoldStep::NeedsSerial;
        }
        self.local_consts.push(value);
        BodyFoldStep::Folded {
            raw_id: LOCAL_CONST_TAG | local_offset,
            const_folded_delta,
            projection_folded_delta,
        }
    }

    #[inline(always)]
    fn record_passthrough_projection(&mut self, raw_id: u32) -> BodyFoldStep {
        BodyFoldStep::Folded {
            raw_id,
            const_folded_delta: 0,
            projection_folded_delta: 1,
        }
    }
}

struct DirectConstFoldStore<'a> {
    prepared: &'a mut PreparedSideTable,
    spec_const_env: &'a [(SymbolId, ConstValueId)],
}

impl ConstFoldStore for DirectConstFoldStore<'_> {
    #[inline(always)]
    fn prepared(&self) -> &PreparedSideTable {
        self.prepared
    }

    #[inline(always)]
    fn prepared_mut(&mut self) -> Option<&mut PreparedSideTable> {
        Some(self.prepared)
    }

    #[inline(always)]
    fn prepared_mut_and_env(
        &mut self,
    ) -> Option<(&mut PreparedSideTable, &[(SymbolId, ConstValueId)])> {
        Some((self.prepared, self.spec_const_env))
    }

    #[inline(always)]
    fn spec_const_env_is_empty(&self) -> bool {
        self.spec_const_env.is_empty()
    }

    #[inline]
    fn lookup_spec_const(&self, symbol: SymbolId) -> Option<u32> {
        self.spec_const_env
            .iter()
            .find(|(parameter, _)| *parameter == symbol)
            .map(|&(_, value)| value.raw())
    }

    #[inline(always)]
    fn resolve_value(&self, raw_id: u32) -> Option<PreparedConstValue> {
        self.prepared.const_value(ConstValueId::new(raw_id)?)
    }

    #[inline(always)]
    fn as_prepared_const_id(&self, raw_id: u32) -> Option<ConstValueId> {
        ConstValueId::new(raw_id)
    }

    #[inline]
    fn push_value(
        &mut self,
        value: PreparedConstValue,
        const_folded_delta: u32,
        projection_folded_delta: u32,
    ) -> BodyFoldStep {
        let value_id = self.prepared.push_const_value(value);
        if const_folded_delta != 0 {
            self.prepared.metrics.const_folded_count = self
                .prepared
                .metrics
                .const_folded_count
                .saturating_add(const_folded_delta);
        }
        if projection_folded_delta != 0 {
            self.prepared.metrics.projection_folded_count = self
                .prepared
                .metrics
                .projection_folded_count
                .saturating_add(projection_folded_delta);
        }
        BodyFoldStep::Folded {
            raw_id: value_id.raw(),
            const_folded_delta,
            projection_folded_delta,
        }
    }

    #[inline]
    fn record_passthrough_projection(&mut self, raw_id: u32) -> BodyFoldStep {
        self.prepared.metrics.projection_folded_count = self
            .prepared
            .metrics
            .projection_folded_count
            .saturating_add(1);
        BodyFoldStep::Folded {
            raw_id,
            const_folded_delta: 0,
            projection_folded_delta: 1,
        }
    }
}

/// Unified monomorphic bottom-up constant folder for expressions inside a
/// specialized machine body, shared by both parallel overlay workers and the
/// mutating serial pass.
fn fold_body_expression_const_in<S: ConstFoldStore>(
    inputs: IndexedPreparationInputs<'_>,
    store: &mut S,
    expression: ExpressionHandle,
    expression_slot: u32,
    expression_node: &ExpressionNode,
    scope: CommonBodyFoldScope<'_>,
) -> BodyFoldStep {
    let CommonBodyFoldScope {
        expression_type,
        expression_symbol,
        spec_base,
        spec_count,
        folded_consts,
        owner_symbol_id,
    } = scope;
    let IndexedPreparationInputs {
        syntax,
        dense_index,
        resolved,
        typed,
        index,
    } = inputs;

    let folded_value: Option<PreparedConstValue> = match expression_node {
        ExpressionNode::Match(_)
        | ExpressionNode::SavedSubject(_)
        | ExpressionNode::Atomic(_)
        | ExpressionNode::Membership(_)
        | ExpressionNode::Borrow(_)
        | ExpressionNode::Range(_)
        | ExpressionNode::RequirementBinding(_)
        | ExpressionNode::TypeExpression(_)
        | ExpressionNode::String(_)
        | ExpressionNode::ArrayLiteral(_)
        | ExpressionNode::StructLiteral(_) => return BodyFoldStep::None,

        ExpressionNode::Boolean(value) => Some(PreparedConstValue::Bool(*value)),

        ExpressionNode::Integer(literal) => {
            let is_signed = expression_type.is_some_and(|type_id| {
                unwrap_carrier_type_row(type_id, typed)
                    .is_some_and(|row| row.kind == TypeKind::Int && row.data_first == 1)
            });
            let bit_width =
                expression_type.and_then(|type_id| integer_carrier_bit_width(type_id, typed));
            let (signed, fast_value) = if is_signed || literal.is_negative() {
                (true, literal.value_i64().map(PreparedConstValue::Int))
            } else {
                (false, literal.value_u64().map(PreparedConstValue::Uint))
            };
            if let Some(value) = fast_value {
                Some(value)
            } else if let Some(encoded) = wide_integer_literal(literal, signed, bit_width) {
                let Some(prepared) = store.prepared_mut() else {
                    return BodyFoldStep::NeedsSerial;
                };
                let value_id = prepared.push_payload(encoded);
                prepared.metrics.const_folded_count =
                    prepared.metrics.const_folded_count.saturating_add(1);
                return BodyFoldStep::Folded {
                    raw_id: value_id.raw(),
                    const_folded_delta: 1,
                    projection_folded_delta: 0,
                };
            } else {
                None
            }
        }

        ExpressionNode::Float(spelling) => {
            let Some(literal) = spelling.literal(syntax) else {
                return BodyFoldStep::None;
            };
            let format = literal.landing().or_else(|| {
                let ty = expression_type?;
                let row = typed.type_pool.row(ty)?;
                if row.kind == TypeKind::Float {
                    match row.data_first {
                        32 => Some(numeric_literals::FloatFormat::F32),
                        64 => Some(numeric_literals::FloatFormat::F64),
                        _ => None,
                    }
                } else {
                    None
                }
            });
            let Some(format) = format else {
                return BodyFoldStep::None;
            };
            Some(PreparedConstValue::FloatBits(
                literal.with_landing(format).landed_f64().to_bits(),
            ))
        }

        ExpressionNode::UndeterminedNaN(format) => {
            let Some(prepared) = store.prepared_mut() else {
                return BodyFoldStep::NeedsSerial;
            };
            let value_id =
                prepared.push_evaluated_constant(EvaluatedConstant::UndeterminedNaN(*format));
            prepared.metrics.const_folded_count =
                prepared.metrics.const_folded_count.saturating_add(1);
            return BodyFoldStep::Folded {
                raw_id: value_id.raw(),
                const_folded_delta: 1,
                projection_folded_delta: 0,
            };
        }

        ExpressionNode::ZeroValue(type_ref) => {
            let target_type = dense_index
                .type_reference_slot(*type_ref)
                .and_then(|slot| typed.type_reference_type(slot))
                .or(expression_type);
            target_type.and_then(|type_id| zero_value_const(type_id, typed))
        }

        ExpressionNode::Block(block) => {
            if block.statements.is_empty()
                && block.tail.is_valid()
                && let Some(raw_id) = body_child_raw_const_id(
                    dense_index,
                    spec_base,
                    spec_count,
                    folded_consts,
                    block.tail,
                )
            {
                return BodyFoldStep::Folded {
                    raw_id,
                    const_folded_delta: 0,
                    projection_folded_delta: 0,
                };
            }
            return BodyFoldStep::None;
        }

        ExpressionNode::Name { .. } => {
            let Some(target_symbol) = expression_symbol else {
                return BodyFoldStep::None;
            };
            let Some(symbol) = SymbolId::new(target_symbol) else {
                return BodyFoldStep::None;
            };
            if !store.spec_const_env_is_empty()
                && let Some(raw_id) = store.lookup_spec_const(symbol)
            {
                return BodyFoldStep::Folded {
                    raw_id,
                    const_folded_delta: 0,
                    projection_folded_delta: 0,
                };
            }
            if index.const_by_symbol(target_symbol).is_some() {
                if let Some(prepared) = store.prepared_mut() {
                    return match evaluate_const_symbol(
                        syntax,
                        dense_index,
                        resolved,
                        typed,
                        index,
                        prepared,
                        target_symbol,
                    ) {
                        Some(const_id) => BodyFoldStep::Folded {
                            raw_id: const_id.raw(),
                            const_folded_delta: 0,
                            projection_folded_delta: 0,
                        },
                        None => BodyFoldStep::None,
                    };
                }
                if store.prepared().const_eval_state(target_symbol) == ConstEvalState::Evaluated {
                    return match store.prepared().symbol_const_id(target_symbol) {
                        Some(const_id) => BodyFoldStep::Folded {
                            raw_id: const_id.raw(),
                            const_folded_delta: 0,
                            projection_folded_delta: 0,
                        },
                        None => BodyFoldStep::None,
                    };
                }
                return BodyFoldStep::NeedsSerial;
            }
            // Only real nullary sum variants fold to `NullaryCase` inside bodies;
            // skip the binary search for primitive/reference/callable local variables.
            let could_be_variant = match expression_type.and_then(|ty| typed.type_pool.kind(ty)) {
                None | Some(TypeKind::Data | TypeKind::GenericInstance) => true,
                Some(
                    TypeKind::Unit
                    | TypeKind::Bool
                    | TypeKind::Never
                    | TypeKind::Str
                    | TypeKind::Int
                    | TypeKind::Float
                    | TypeKind::UntypedInt
                    | TypeKind::UntypedFloat
                    | TypeKind::GenericParam
                    | TypeKind::Reference
                    | TypeKind::Slice
                    | TypeKind::Array
                    | TypeKind::Tuple
                    | TypeKind::Machine
                    | TypeKind::MathematicalSort
                    | TypeKind::MathematicalInteger
                    | TypeKind::PolicyInteger
                    | TypeKind::ConstInteger,
                ) => false,
            };
            if could_be_variant && resolved.variant_owner(symbol).is_some() {
                Some(PreparedConstValue::NullaryCase {
                    symbol_id: target_symbol,
                })
            } else {
                return BodyFoldStep::None;
            }
        }

        ExpressionNode::Unary(unary) => {
            let Some(operand_raw) = body_child_raw_const_id(
                dense_index,
                spec_base,
                spec_count,
                folded_consts,
                unary.operand,
            ) else {
                return BodyFoldStep::None;
            };
            let Some(operand_value) = store.resolve_value(operand_raw) else {
                return BodyFoldStep::None;
            };
            match unary.operator {
                UnaryOperator::LogicalNot => match operand_value {
                    PreparedConstValue::Bool(flag) => Some(PreparedConstValue::Bool(!flag)),
                    PreparedConstValue::Uint(_)
                    | PreparedConstValue::Int(_)
                    | PreparedConstValue::FloatBits(_)
                    | PreparedConstValue::NullaryCase { .. }
                    | PreparedConstValue::EvaluatedRef { .. } => return BodyFoldStep::None,
                },
                UnaryOperator::BitwiseNot => match operand_value {
                    PreparedConstValue::Uint(value) => Some(PreparedConstValue::Uint(!value)),
                    PreparedConstValue::Int(value) => Some(PreparedConstValue::Int(!value)),
                    PreparedConstValue::Bool(_)
                    | PreparedConstValue::FloatBits(_)
                    | PreparedConstValue::NullaryCase { .. }
                    | PreparedConstValue::EvaluatedRef { .. } => return BodyFoldStep::None,
                },
                UnaryOperator::Dereference => return BodyFoldStep::None,
            }
        }

        ExpressionNode::Cast(cast_handle) => {
            let cast = syntax.expressions.cast(*cast_handle);
            let Some(inner_raw) = body_child_raw_const_id(
                dense_index,
                spec_base,
                spec_count,
                folded_consts,
                cast.value,
            ) else {
                return BodyFoldStep::None;
            };
            let Some(inner_value) = store.resolve_value(inner_raw) else {
                return BodyFoldStep::None;
            };
            if is_deferred_layout_query_const(store.prepared(), inner_value) {
                return BodyFoldStep::Folded {
                    raw_id: inner_raw,
                    const_folded_delta: 0,
                    projection_folded_delta: 0,
                };
            }
            let target_type = dense_index
                .type_reference_slot(cast.target_type)
                .and_then(|slot| typed.type_reference_type(slot));
            let diagnostic_site = ConstDiagnosticSite {
                span_start: 0,
                span_end: 0,
                owner_symbol_id,
                require_const: false,
            };
            if let Some(prepared) = store.prepared_mut() {
                evaluate_cast_const(inner_value, target_type, typed, diagnostic_site, prepared)
            } else {
                let mut sink = NoopConstRefusalSink;
                evaluate_cast_const(inner_value, target_type, typed, diagnostic_site, &mut sink)
            }
        }

        ExpressionNode::Binary(binary) => {
            let is_exact_arithmetic = binary.policy == ArithmeticDomain::Exact
                && matches!(
                    binary.operator,
                    BinaryOperator::Add
                        | BinaryOperator::Subtract
                        | BinaryOperator::Multiply
                        | BinaryOperator::Divide
                );
            if is_exact_arithmetic
                && let Some(format @ (TypeId::F32 | TypeId::F64)) = expression_type
                && let Some(value) = anonymous_float_value(syntax, expression)
            {
                let rounded = if format == TypeId::F32 {
                    f64::from(value.to_f32())
                } else {
                    value.to_f64()
                };
                Some(PreparedConstValue::FloatBits(rounded.to_bits()))
            } else if is_exact_arithmetic
                && matches!(
                    syntax.expressions.expression(binary.left),
                    ExpressionNode::Integer(_)
                        | ExpressionNode::Binary(_)
                        | ExpressionNode::Block(_)
                )
                && matches!(
                    syntax.expressions.expression(binary.right),
                    ExpressionNode::Integer(_)
                        | ExpressionNode::Binary(_)
                        | ExpressionNode::Block(_)
                )
                && let Some((numerator, denominator, fractional, fractional_expr)) = {
                    let mut fractional = false;
                    let mut fractional_expr = None;
                    evaluate_exact_rational_const(
                        syntax,
                        expression,
                        &mut fractional,
                        &mut fractional_expr,
                    )
                    .map(|(numerator, denominator)| {
                        (numerator, denominator, fractional, fractional_expr)
                    })
                }
            {
                if let Some((kind, detail)) = integer_landing_refusal(
                    typed,
                    expression_slot,
                    numerator,
                    denominator,
                    fractional,
                ) {
                    let Some(prepared) = store.prepared_mut() else {
                        return BodyFoldStep::NeedsSerial;
                    };
                    let (span_start, span_end) =
                        expression_span_bounds(syntax, fractional_expr.unwrap_or(expression));
                    prepared.record_detailed_refusal(
                        PrepareRefusal {
                            kind,
                            span_start,
                            span_end,
                            related_symbol_id: owner_symbol_id,
                            specialization: None,
                        },
                        detail,
                    );
                    return BodyFoldStep::None;
                }
                if denominator != 1 {
                    return BodyFoldStep::None;
                }
                if let Ok(unsigned_value) = u64::try_from(numerator) {
                    Some(PreparedConstValue::Uint(unsigned_value))
                } else if let Ok(signed_value) = i64::try_from(numerator) {
                    Some(PreparedConstValue::Int(signed_value))
                } else {
                    return BodyFoldStep::None;
                }
            } else {
                let Some(left_raw) = body_child_raw_const_id(
                    dense_index,
                    spec_base,
                    spec_count,
                    folded_consts,
                    binary.left,
                ) else {
                    return BodyFoldStep::None;
                };
                let Some(right_raw) = body_child_raw_const_id(
                    dense_index,
                    spec_base,
                    spec_count,
                    folded_consts,
                    binary.right,
                ) else {
                    return BodyFoldStep::None;
                };
                let Some(left_value) = store.resolve_value(left_raw) else {
                    return BodyFoldStep::None;
                };
                let Some(right_value) = store.resolve_value(right_raw) else {
                    return BodyFoldStep::None;
                };
                if is_deferred_layout_query_const(store.prepared(), left_value)
                    || is_deferred_layout_query_const(store.prepared(), right_value)
                {
                    let Some(prepared) = store.prepared_mut() else {
                        return BodyFoldStep::NeedsSerial;
                    };
                    let value_id =
                        prepared.push_payload(PreparedPayload::DeferredLayout { expression_slot });
                    prepared.record_expression_const(expression_slot, value_id);
                    prepared.metrics.const_folded_count =
                        prepared.metrics.const_folded_count.saturating_add(1);
                    return BodyFoldStep::Folded {
                        raw_id: value_id.raw(),
                        const_folded_delta: 1,
                        projection_folded_delta: 0,
                    };
                }
                let result_bit_width =
                    expression_type.and_then(|type_id| integer_carrier_bit_width(type_id, typed));
                let untyped_division = binary.operator == BinaryOperator::Divide
                    && is_untyped_numeric_const_expr(syntax, binary.left)
                    && is_untyped_numeric_const_expr(syntax, binary.right);
                let operation = BinaryConstOperation {
                    operator: binary.operator,
                    policy: binary.policy,
                    negation: binary.negation,
                    bit_width: result_bit_width,
                    untyped_division,
                };
                let diagnostic_site = ConstDiagnosticSite {
                    span_start: 0,
                    span_end: 0,
                    owner_symbol_id,
                    require_const: false,
                };
                if let Some(prepared) = store.prepared_mut() {
                    evaluate_binary_const(
                        operation,
                        left_value,
                        right_value,
                        diagnostic_site,
                        prepared,
                    )
                } else {
                    let mut sink = NoopConstRefusalSink;
                    evaluate_binary_const(
                        operation,
                        left_value,
                        right_value,
                        diagnostic_site,
                        &mut sink,
                    )
                }
            }
        }

        ExpressionNode::Indexed(indexed) => {
            let Some(index_raw) = body_child_raw_const_id(
                dense_index,
                spec_base,
                spec_count,
                folded_consts,
                indexed.index,
            ) else {
                return BodyFoldStep::None;
            };
            let Some(index_val) = store.resolve_value(index_raw) else {
                return BodyFoldStep::None;
            };
            let element_index = match index_val {
                PreparedConstValue::Uint(value) => match usize::try_from(value) {
                    Ok(index) => index,
                    Err(_) => return BodyFoldStep::None,
                },
                PreparedConstValue::Int(value) => match usize::try_from(value) {
                    Ok(index) => index,
                    Err(_) => return BodyFoldStep::None,
                },
                PreparedConstValue::Bool(_)
                | PreparedConstValue::FloatBits(_)
                | PreparedConstValue::NullaryCase { .. }
                | PreparedConstValue::EvaluatedRef { .. } => return BodyFoldStep::None,
            };
            if indexed.collection.is_valid() {
                let resolved_collection = match syntax.expressions.expression(indexed.collection) {
                    ExpressionNode::ArrayLiteral(elements) => Some((*elements, true)),
                    ExpressionNode::Name { .. } => resolved
                        .expression_symbol(dense_index, indexed.collection)
                        .and_then(|symbol| index.const_by_symbol(symbol.raw()))
                        .and_then(|const_decl| {
                            match syntax.expressions.expression(const_decl.initializer) {
                                ExpressionNode::ArrayLiteral(elements) => Some((*elements, false)),
                                ExpressionNode::Match(_)
                                | ExpressionNode::Block(_)
                                | ExpressionNode::SavedSubject(_)
                                | ExpressionNode::Atomic(_)
                                | ExpressionNode::Binary(_)
                                | ExpressionNode::Boolean(_)
                                | ExpressionNode::Cast(_)
                                | ExpressionNode::Call(_)
                                | ExpressionNode::Float(_)
                                | ExpressionNode::UndeterminedNaN(_)
                                | ExpressionNode::Indexed(_)
                                | ExpressionNode::Integer(_)
                                | ExpressionNode::Membership(_)
                                | ExpressionNode::Member(_)
                                | ExpressionNode::Borrow(_)
                                | ExpressionNode::Name { .. }
                                | ExpressionNode::Range(_)
                                | ExpressionNode::RequirementBinding(_)
                                | ExpressionNode::StructLiteral(_)
                                | ExpressionNode::String(_)
                                | ExpressionNode::Unary(_)
                                | ExpressionNode::TypeExpression(_)
                                | ExpressionNode::ZeroValue(_) => None,
                            }
                        }),
                    ExpressionNode::Match(_)
                    | ExpressionNode::Block(_)
                    | ExpressionNode::SavedSubject(_)
                    | ExpressionNode::Atomic(_)
                    | ExpressionNode::Binary(_)
                    | ExpressionNode::Boolean(_)
                    | ExpressionNode::Cast(_)
                    | ExpressionNode::Call(_)
                    | ExpressionNode::Float(_)
                    | ExpressionNode::UndeterminedNaN(_)
                    | ExpressionNode::Indexed(_)
                    | ExpressionNode::Integer(_)
                    | ExpressionNode::Membership(_)
                    | ExpressionNode::Member(_)
                    | ExpressionNode::Borrow(_)
                    | ExpressionNode::Range(_)
                    | ExpressionNode::RequirementBinding(_)
                    | ExpressionNode::StructLiteral(_)
                    | ExpressionNode::String(_)
                    | ExpressionNode::Unary(_)
                    | ExpressionNode::TypeExpression(_)
                    | ExpressionNode::ZeroValue(_) => None,
                };
                if let Some((elements, in_body)) = resolved_collection {
                    let Some(&element_expr) = syntax
                        .expressions
                        .expression_handles(elements)
                        .get(element_index)
                    else {
                        return BodyFoldStep::None;
                    };
                    if !in_body {
                        return fold_external_projection(
                            inputs,
                            store,
                            element_expr,
                            owner_symbol_id,
                        );
                    }
                    let Some(raw_id) = body_child_raw_const_id(
                        dense_index,
                        spec_base,
                        spec_count,
                        folded_consts,
                        element_expr,
                    ) else {
                        return BodyFoldStep::None;
                    };
                    return store.record_passthrough_projection(raw_id);
                }
                if !store.spec_const_env_is_empty()
                    && let Some(collection_raw) = body_child_raw_const_id(
                        dense_index,
                        spec_base,
                        spec_count,
                        folded_consts,
                        indexed.collection,
                    )
                    && let Some(collection_id) = store.as_prepared_const_id(collection_raw)
                    && let Some(element_value) = store
                        .prepared()
                        .const_array_element(collection_id, element_index)
                {
                    return store.push_value(element_value, 0, 1);
                }
            }
            return BodyFoldStep::None;
        }

        ExpressionNode::Member(member_handle) => {
            let member = syntax.expressions.member(*member_handle);
            if member.receiver.is_valid() {
                let resolved_struct = match syntax.expressions.expression(member.receiver) {
                    ExpressionNode::StructLiteral(literal_handle) => Some((
                        syntax.expressions.struct_literal(*literal_handle).fields,
                        true,
                    )),
                    ExpressionNode::Name { .. } => resolved
                        .expression_symbol(dense_index, member.receiver)
                        .and_then(|symbol| index.const_by_symbol(symbol.raw()))
                        .and_then(|const_decl| {
                            match syntax.expressions.expression(const_decl.initializer) {
                                ExpressionNode::StructLiteral(literal_handle) => Some((
                                    syntax.expressions.struct_literal(*literal_handle).fields,
                                    false,
                                )),
                                ExpressionNode::Match(_)
                                | ExpressionNode::Block(_)
                                | ExpressionNode::SavedSubject(_)
                                | ExpressionNode::ArrayLiteral(_)
                                | ExpressionNode::Atomic(_)
                                | ExpressionNode::Binary(_)
                                | ExpressionNode::Boolean(_)
                                | ExpressionNode::Cast(_)
                                | ExpressionNode::Call(_)
                                | ExpressionNode::Float(_)
                                | ExpressionNode::UndeterminedNaN(_)
                                | ExpressionNode::Indexed(_)
                                | ExpressionNode::Integer(_)
                                | ExpressionNode::Membership(_)
                                | ExpressionNode::Member(_)
                                | ExpressionNode::Borrow(_)
                                | ExpressionNode::Name { .. }
                                | ExpressionNode::Range(_)
                                | ExpressionNode::RequirementBinding(_)
                                | ExpressionNode::String(_)
                                | ExpressionNode::Unary(_)
                                | ExpressionNode::TypeExpression(_)
                                | ExpressionNode::ZeroValue(_) => None,
                            }
                        }),
                    ExpressionNode::Match(_)
                    | ExpressionNode::Block(_)
                    | ExpressionNode::SavedSubject(_)
                    | ExpressionNode::ArrayLiteral(_)
                    | ExpressionNode::Atomic(_)
                    | ExpressionNode::Binary(_)
                    | ExpressionNode::Boolean(_)
                    | ExpressionNode::Cast(_)
                    | ExpressionNode::Call(_)
                    | ExpressionNode::Float(_)
                    | ExpressionNode::UndeterminedNaN(_)
                    | ExpressionNode::Indexed(_)
                    | ExpressionNode::Integer(_)
                    | ExpressionNode::Membership(_)
                    | ExpressionNode::Member(_)
                    | ExpressionNode::Borrow(_)
                    | ExpressionNode::Range(_)
                    | ExpressionNode::RequirementBinding(_)
                    | ExpressionNode::String(_)
                    | ExpressionNode::Unary(_)
                    | ExpressionNode::TypeExpression(_)
                    | ExpressionNode::ZeroValue(_) => None,
                };
                if let Some((literal_fields, in_body)) = resolved_struct {
                    let fields = syntax.expressions.struct_fields(literal_fields);
                    let target_field = if let Some(position) = member.position {
                        fields.get(position as usize)
                    } else {
                        let target_name = member.member.as_str(syntax);
                        fields
                            .iter()
                            .find(|field| field.name.as_str(syntax) == target_name)
                    };
                    if let Some(field) = target_field {
                        if !in_body {
                            return fold_external_projection(
                                inputs,
                                store,
                                field.value,
                                owner_symbol_id,
                            );
                        }
                        let Some(raw_id) = body_child_raw_const_id(
                            dense_index,
                            spec_base,
                            spec_count,
                            folded_consts,
                            field.value,
                        ) else {
                            return BodyFoldStep::None;
                        };
                        return store.record_passthrough_projection(raw_id);
                    }
                }
                if !store.spec_const_env_is_empty()
                    && let Some(receiver_raw) = body_child_raw_const_id(
                        dense_index,
                        spec_base,
                        spec_count,
                        folded_consts,
                        member.receiver,
                    )
                    && let Some(receiver_id) = store.as_prepared_const_id(receiver_raw)
                    && let Some(field_value) = store
                        .prepared()
                        .const_record_field(receiver_id, member.member.as_str(syntax))
                {
                    return store.push_value(field_value, 0, 1);
                }
            }
            return BodyFoldStep::None;
        }

        ExpressionNode::Call(call) => {
            if !call.arguments.is_empty() {
                return BodyFoldStep::None;
            }
            if let Some(CallRouteKind::DataLayout(query)) = resolved
                .call_route_for_slot(expression_slot)
                .map(|route| route.kind)
            {
                if let Some(existing) = store.prepared().expression_const_id(expression_slot) {
                    return BodyFoldStep::Folded {
                        raw_id: existing.raw(),
                        const_folded_delta: 0,
                        projection_folded_delta: 0,
                    };
                }
                let Some(prepared) = store.prepared_mut() else {
                    return BodyFoldStep::NeedsSerial;
                };
                let Some(operand) = layout_type_operand(syntax, call) else {
                    let (span_start, span_end) = expression_span_bounds(syntax, expression);
                    prepared.record_refusal(PrepareRefusal {
                        kind: PrepareRefusalKind::StaticArityMismatch,
                        span_start,
                        span_end,
                        related_symbol_id: owner_symbol_id,
                        specialization: None,
                    });
                    return BodyFoldStep::None;
                };
                let geometry = layout_queries::geometry(
                    syntax,
                    dense_index,
                    expression_slot,
                    typed,
                    index,
                    prepared,
                    operand,
                );
                let value_id = if let Some(layout) = geometry {
                    let bytes = match query {
                        DataLayoutQueryKind::Size => layout.byte_size,
                        DataLayoutQueryKind::Alignment => layout.byte_alignment,
                    };
                    prepared.push_const_value(PreparedConstValue::Uint(bytes))
                } else {
                    prepared.push_payload(PreparedPayload::DeferredLayout { expression_slot })
                };
                prepared.record_expression_const(expression_slot, value_id);
                prepared.metrics.const_folded_count =
                    prepared.metrics.const_folded_count.saturating_add(1);
                return BodyFoldStep::Folded {
                    raw_id: value_id.raw(),
                    const_folded_delta: 1,
                    projection_folded_delta: 0,
                };
            }
            return BodyFoldStep::None;
        }
    };

    match folded_value {
        Some(value) => store.push_value(value, 1, 0),
        None => BodyFoldStep::None,
    }
}

#[inline]
fn fold_external_projection<S: ConstFoldStore>(
    inputs: IndexedPreparationInputs<'_>,
    store: &mut S,
    target_expression: ExpressionHandle,
    owner_symbol_id: u32,
) -> BodyFoldStep {
    let Some((prepared, spec_const_env)) = store.prepared_mut_and_env() else {
        return BodyFoldStep::NeedsSerial;
    };
    let Some(value_id) = evaluate_const_expression_in_env(
        inputs,
        prepared,
        target_expression,
        ConstEvalContext {
            require_const: false,
            owner_symbol_id,
            spec_const_env,
        },
    ) else {
        return BodyFoldStep::None;
    };
    prepared.metrics.projection_folded_count =
        prepared.metrics.projection_folded_count.saturating_add(1);
    BodyFoldStep::Folded {
        raw_id: value_id.raw(),
        const_folded_delta: 0,
        projection_folded_delta: 1,
    }
}

/// Read-only parallel worker version of [`fold_body_expression_const`] that
/// appends newly folded scalar constants into a worker-local overlay vector
/// (`local_consts`, tagged with `LOCAL_CONST_TAG`) and returns
/// [`OverlayFoldOutcome::NeedsSerial`] on the rare mutating cases (`DataLayout`,
/// wide integer payloads, `UndeterminedNaN`, unvisited `const` symbols,
/// exact-rational landing refusals, or external `const` projections).
pub(super) fn fold_body_expression_const_overlay(
    inputs: IndexedPreparationInputs<'_>,
    prepared: &PreparedSideTable,
    expression: ExpressionHandle,
    expression_slot: u32,
    expression_node: &ExpressionNode,
    scope: OverlayBodyConstEvalScope<'_>,
    local_consts: &mut Vec<PreparedConstValue>,
) -> OverlayFoldOutcome {
    let mut store = OverlayConstFoldStore {
        prepared,
        spec_const_env: scope.spec_const_env,
        local_consts,
        local_const_base: scope.local_const_base,
    };
    match fold_body_expression_const_in(
        inputs,
        &mut store,
        expression,
        expression_slot,
        expression_node,
        CommonBodyFoldScope {
            expression_type: scope.expression_type,
            expression_symbol: scope.expression_symbol,
            spec_base: scope.spec_base,
            spec_count: scope.spec_count,
            folded_consts: scope.folded_consts,
            owner_symbol_id: scope.owner_symbol_id,
        },
    ) {
        BodyFoldStep::None => OverlayFoldOutcome::None,
        BodyFoldStep::Folded {
            raw_id,
            const_folded_delta,
            projection_folded_delta,
        } => OverlayFoldOutcome::Folded {
            raw_id,
            const_folded_delta,
            projection_folded_delta,
        },
        BodyFoldStep::NeedsSerial => OverlayFoldOutcome::NeedsSerial,
    }
}

/// Bottom-up constant evaluator for expressions inside a specialized machine body.
///
/// Called in reverse pre-order (children before parents) so child constant IDs
/// are read in O(1) from the flat `folded_consts` slice instead of recursing.
pub(super) fn fold_body_expression_const(
    inputs: IndexedPreparationInputs<'_>,
    prepared: &mut PreparedSideTable,
    expression: ExpressionHandle,
    expression_slot: u32,
    expression_node: &ExpressionNode,
    scope: BodyConstEvalScope<'_>,
) -> Option<ConstValueId> {
    let mut store = DirectConstFoldStore {
        prepared,
        spec_const_env: scope.spec_const_env,
    };
    match fold_body_expression_const_in(
        inputs,
        &mut store,
        expression,
        expression_slot,
        expression_node,
        CommonBodyFoldScope {
            expression_type: scope.expression_type,
            expression_symbol: scope.expression_symbol,
            spec_base: scope.spec_base,
            spec_count: scope.spec_count,
            folded_consts: scope.folded_consts,
            owner_symbol_id: scope.owner_symbol_id,
        },
    ) {
        BodyFoldStep::Folded { raw_id, .. } => ConstValueId::new(raw_id),
        BodyFoldStep::None | BodyFoldStep::NeedsSerial => None,
    }
}
