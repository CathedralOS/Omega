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
                initializer: constant.value(),
            });
            if prepared.symbol_const_id(symbol.raw()).is_none() {
                prepared.set_const_eval_state(symbol.raw(), ConstEvalState::Unvisited);
            }
        }
    }
    index.consts.sort_unstable_by_key(|record| record.symbol_id);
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
    for &record in &index.consts {
        let _ = evaluate_const_symbol(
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
    prepared.set_const_eval_state(symbol_id, ConstEvalState::InProgress);
    let value_id = evaluate_const_expression(
        IndexedPreparationInputs {
            syntax,
            dense_index,
            resolved,
            typed,
            index,
        },
        prepared,
        record.initializer,
        true,
        symbol_id,
    );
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
    syntax: &SyntaxTrees,
    dense: &DenseSyntaxIndex,
    resolved: &ResolvedSideTable,
    typed: &TypedSideTable,
    index: &DeclarationIndex,
    providers: &[ExplicitProviderBinding],
    mut expression: ExpressionHandle,
) -> Option<ExtentResult> {
    let mut stack = Vec::new();
    loop {
        let ExpressionNode::Call(call) = syntax.expressions.expression(expression) else {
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
                let mut traits = syntax
                    .root_item_handles()
                    .iter()
                    .copied()
                    .filter_map(|handle| {
                        let Item::Trait(definition) = syntax.items.item(handle) else {
                            return None;
                        };
                        (definition.is_boundary
                            && definition.name.as_str(syntax) == owner.as_str(syntax))
                        .then_some((handle, definition))
                    });
                let (handle, definition) = traits.next()?;
                if traits.next().is_some() || !definition.type_parameters.is_empty() {
                    return None;
                }
                let requirement = resolved.item_symbol(dense, handle)?.raw();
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
    for &expression in &index.fixed_array_extent_calls {
        let Some(slot) = dense.expression_slot(expression) else {
            continue;
        };
        let result =
            match extent_result(syntax, dense, resolved, typed, index, providers, expression) {
                Some(ExtentResult::Value(result)) => result,
                Some(ExtentResult::UnboundProvider) => {
                    prepared.unbound_extent_slots.push(slot);
                    continue;
                }
                None => continue,
            };
        if let Some(value) = evaluate_const_expression(
            IndexedPreparationInputs {
                syntax,
                dense_index: dense,
                resolved,
                typed,
                index,
            },
            prepared,
            result,
            false,
            0,
        ) && matches!(
            prepared.const_value(value),
            Some(PreparedConstValue::Uint(_))
        ) {
            prepared.record_expression_const(slot, value);
        }
    }
}

// During domain and body traversal most slots are first visits. Avoid a
// random hash probe per visit. Store the row position because
// record_expression_const can replace a row's value in place.
pub(super) struct FoldIndex {
    rows: Vec<u32>, // One-based positions in prepared.expression_consts.
    indexed: usize,
    non_constant: Vec<u64>,
}

impl FoldIndex {
    pub(super) fn new(count: usize) -> Self {
        Self {
            rows: vec![0; count],
            indexed: 0,
            non_constant: vec![0; count.div_ceil(64)],
        }
    }

    fn constant(&mut self, prepared: &PreparedSideTable, slot: u32) -> Option<ConstValueId> {
        // Also observe writes from untracked initializers and specialized environments.
        let entries = &prepared.expression_consts;
        for entry in &entries[self.indexed..] {
            self.indexed += 1;
            self.rows[entry.expression_slot as usize] = self.indexed as u32;
        }
        let position = self.rows[slot as usize].checked_sub(1)?;
        Some(entries[position as usize].value_id)
    }
}

#[test]
fn fold_lookup_observes_new_slots_and_replaced_values() {
    let mut prepared = PreparedSideTable::new();
    let mut folds = FoldIndex::new(66);
    let first = prepared.push_const_value(PreparedConstValue::Uint(9));
    let second = prepared.push_const_value(PreparedConstValue::Uint(11));
    prepared.record_expression_const(65, first);
    assert_eq!(folds.constant(&prepared, 65), Some(first));
    assert_eq!(folds.constant(&prepared, 0), None);
    prepared.record_expression_const(0, first);
    prepared.record_expression_const(65, second);
    assert_eq!(folds.constant(&prepared, 0), Some(first));
    assert_eq!(folds.constant(&prepared, 65), Some(second));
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
    evaluate_const_expression_in_env_tracked(
        inputs,
        prepared,
        expression,
        ConstEvalContext {
            require_const,
            owner_symbol_id,
            spec_const_env: &[],
        },
        None,
    )
}

pub(super) fn evaluate_const_expression_in_env(
    inputs: IndexedPreparationInputs<'_>,
    prepared: &mut PreparedSideTable,
    expression: ExpressionHandle,
    context: ConstEvalContext<'_>,
) -> Option<ConstValueId> {
    evaluate_const_expression_in_env_tracked(inputs, prepared, expression, context, None)
}

pub(super) fn evaluate_const_expression_in_env_tracked(
    inputs: IndexedPreparationInputs<'_>,
    prepared: &mut PreparedSideTable,
    expression: ExpressionHandle,
    context: ConstEvalContext<'_>,
    mut folds: Option<&mut FoldIndex>,
) -> Option<ConstValueId> {
    if !expression.is_valid() {
        return None;
    }
    let expression_slot = inputs.dense_index.expression_slot(expression)?;
    let track_non_const = context.spec_const_env.is_empty() && !context.require_const;
    if context.spec_const_env.is_empty() {
        let existing = if let Some(index) = folds.as_deref_mut() {
            if track_non_const
                && index.non_constant[expression_slot as usize / 64] & (1 << (expression_slot % 64))
                    != 0
            {
                return None;
            }
            index.constant(prepared, expression_slot)
        } else {
            prepared.expression_const_id(expression_slot)
        };
        if existing.is_some() {
            return existing;
        }
    }

    let result = evaluate_const_expression_inner(
        inputs,
        prepared,
        expression,
        expression_slot,
        context,
        folds.as_deref_mut(),
    );
    if result.is_none()
        && track_non_const
        && let Some(index) = folds
    {
        index.non_constant[expression_slot as usize / 64] |= 1 << (expression_slot % 64);
    }
    result
}

pub(super) fn evaluate_const_expression_inner(
    inputs: IndexedPreparationInputs<'_>,
    prepared: &mut PreparedSideTable,
    expression: ExpressionHandle,
    expression_slot: u32,
    context: ConstEvalContext<'_>,
    mut folds: Option<&mut FoldIndex>,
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
                match (row.kind, row.data_first) {
                    (TypeKind::Float, 32) => Some(numeric_literals::FloatFormat::F32),
                    (TypeKind::Float, 64) => Some(numeric_literals::FloatFormat::F64),
                    _ => None,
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
                let tail_id = evaluate_const_expression_in_env_tracked(
                    inputs, prepared, block.tail, context, folds,
                )?;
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
                let element_id = evaluate_const_expression_in_env_tracked(
                    inputs,
                    prepared,
                    element_expr,
                    context,
                    folds.as_deref_mut(),
                )?;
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
                let field_id = evaluate_const_expression_in_env_tracked(
                    inputs,
                    prepared,
                    field.value,
                    context,
                    folds.as_deref_mut(),
                )?;
                evaluated_fields.push((
                    field.name.as_str(syntax).to_owned(),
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
                name: literal.constructor_name.as_str(syntax).to_owned(),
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
            let index_id = evaluate_const_expression_in_env_tracked(
                inputs,
                prepared,
                indexed.index,
                context,
                folds.as_deref_mut(),
            )?;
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
                let element_id = evaluate_const_expression_in_env_tracked(
                    inputs,
                    prepared,
                    element_expr,
                    context,
                    folds,
                )?;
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
                    let field_id = evaluate_const_expression_in_env_tracked(
                        inputs,
                        prepared,
                        field.value,
                        context,
                        folds,
                    )?;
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
            } else {
                Some(PreparedConstValue::NullaryCase {
                    symbol_id: target_symbol,
                })
            }
        }
        ExpressionNode::Unary(unary) => {
            let operand_id = evaluate_const_expression_in_env_tracked(
                inputs,
                prepared,
                unary.operand,
                context,
                folds,
            )?;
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
                let rounded = match format {
                    TypeId::F32 => f64::from(value.to_f32()),
                    _ => value.to_f64(),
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
                let left_id = evaluate_const_expression_in_env_tracked(
                    inputs,
                    prepared,
                    binary.left,
                    context,
                    folds.as_deref_mut(),
                )?;
                let right_id = evaluate_const_expression_in_env_tracked(
                    inputs,
                    prepared,
                    binary.right,
                    context,
                    folds,
                )?;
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
            let inner_id = evaluate_const_expression_in_env_tracked(
                inputs, prepared, cast.value, context, folds,
            )?;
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
