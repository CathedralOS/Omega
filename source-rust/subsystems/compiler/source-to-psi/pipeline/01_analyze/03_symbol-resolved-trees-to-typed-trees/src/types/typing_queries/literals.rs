use super::*;

pub(crate) fn land_owned_fixed_byte_literal(
    program: &mut TypedTrees,
    value: ExpressionHandle,
    destination: TypeReferenceHandle,
) -> Result<(), Diagnostic> {
    if !matches!(
        program.expression_table.expression(value),
        ExpressionNode::String(_)
    ) {
        return Ok(());
    }
    let mut carrier = destination;
    while let TypeReferenceNode::Constrained { base_type, .. } =
        program.type_reference_table.type_reference(carrier)
    {
        carrier = *base_type;
    }
    let TypeReferenceNode::FixedArray { element_type, .. } =
        *program.type_reference_table.type_reference(carrier)
    else {
        return Ok(());
    };

    if program.primitive_type_reference(element_type) != Some(PrimitiveType::U8) {
        return Err(Diagnostic::error(format!(
            "quoted byte literal cannot initialize owned fixed array `{}`: its element type must be `u8`",
            program.display_type_reference(destination),
        ))
        .with_refusal_kind(diagnostics::TypingRefusalKind::InvalidByteArrayLiteral));
    }
    let Some(width) = program.closed_fixed_array_length(carrier) else {
        return Err(Diagnostic::error(format!(
            "quoted byte literal cannot initialize owned fixed byte array `{}`: its width must be a compile-known resolved integer literal",
            program.display_type_reference(destination),
        ))
        .with_refusal_kind(diagnostics::TypingRefusalKind::InvalidByteArrayLiteral));
    };
    let actual = match program.expression_table.expression(value) {
        ExpressionNode::String(bytes) => bytes.len(),
        _ => unreachable!("checked string literal above"),
    };
    if actual != width {
        return Err(Diagnostic::error(format!(
            "byte literal has {actual} byte(s), but fixed array `{}` requires exactly {width}",
            program.display_type_reference(destination),
        ))
        .with_refusal_kind(diagnostics::TypingRefusalKind::InvalidByteArrayLiteral));
    }

    let ExpressionNode::String(bytes) = program.expression_table.expression(value).clone() else {
        unreachable!("checked string literal above");
    };
    let elements = bytes
        .iter()
        .map(|byte| {
            program.expression_table.insert(ExpressionNode::Integer(
                numeric_literals::IntegerLiteral::from_value(i64::from(*byte)),
            ))
        })
        .collect::<Vec<_>>();
    let elements = program.expression_table.insert_expression_handles(elements);
    *program.expression_table.expression_mut(value) = ExpressionNode::ArrayLiteral(elements);
    program
        .expression_table
        .set_constructed_value_type_reference(value, carrier);
    Ok(())
}

pub(super) fn static_namespace(program: &TypedTrees, symbol: SymbolHandle) -> bool {
    symbol.is_valid()
        && matches!(
            program.symbols.get(symbol).kind,
            SymbolKind::Module
                | SymbolKind::BuiltinType
                | SymbolKind::Data
                | SymbolKind::Domain
                | SymbolKind::TypeAlias
                | SymbolKind::Machine
                | SymbolKind::Trait
                | SymbolKind::Conformance
        )
}

/// What a call is written on.
#[derive(Clone, Copy)]
pub(super) enum CallReceiver {
    Absent,
    /// A written path. Its symbol is invalid when the path names a value
    /// rather than a declaration.
    Named(SymbolHandle),
    /// Any other expression, which is always a value.
    Value,
}

/// Read a value's retained type in the exact formal scope. This operation
/// projects declarations and applied data views; it supplies no call verdict.
pub(crate) fn scoped_expression_type_reference(
    program: &TypedTrees,
    parameters: arena::RootRows<'_, StateParameter>,
    result: TypeReferenceHandle,
    expression: ExpressionHandle,
    state_scope: Option<&crate::source_state::state::State>,
) -> Result<Option<TypeReferenceHandle>, Diagnostic> {
    pub(super) fn visit(
        program: &TypedTrees,
        parameters: arena::RootRows<'_, StateParameter>,
        result: TypeReferenceHandle,
        expression: ExpressionHandle,
        state_scope: Option<&crate::source_state::state::State>,
        active: &mut Vec<ExpressionHandle>,
    ) -> Result<Option<TypeReferenceHandle>, Diagnostic> {
        if !program.expression_table.expression_is_valid(expression) || active.contains(&expression)
        {
            return Err(crate::unavailable_judgment(
                "stale or cyclic value type query",
            ));
        }
        if let Some(projection) = program.package_projection(expression) {
            return Ok(Some(projection.result_type));
        }
        if let Some(reference) = program
            .declared_callable_expression_type_reference(expression)
            .map_err(|reason| {
                Diagnostic::error(reason)
                    .with_refusal_kind(diagnostics::TypingRefusalKind::TypingStateDefect)
            })?
        {
            return Ok(Some(reference));
        }
        active.push(expression);
        let reference = match program.expression_table.expression(expression) {
            ExpressionNode::Name(path) => {
                if program.expression_table.names_reserved_result(expression) {
                    result.is_valid().then_some(result)
                } else {
                    let is_local_or_parameter = path.resolved_symbol().is_some_and(|symbol| {
                        program.symbols.symbols().nodes().is_valid(symbol)
                            && matches!(
                                program.symbols.get(symbol).kind,
                                SymbolKind::Parameter | SymbolKind::Local
                            )
                    });
                    if is_local_or_parameter && let Some(state) = state_scope {
                        Some(declared_place_type(program, state, expression)?)
                    } else if let Some(parameter) = parameters.iter().find(|parameter| {
                        parameter.symbol == path.symbol || parameter.symbol == path.head_symbol
                    }) {
                        Some(parameter.type_reference)
                    } else if is_local_or_parameter {
                        None
                    } else if let Some(constant) = program.named_const_declaration(path) {
                        if constant.declared_type.is_valid() {
                            Some(constant.declared_type)
                        } else if constant.materialized_initializer.is_valid() {
                            match program
                                .expression_table
                                .expression(constant.materialized_initializer)
                            {
                                ExpressionNode::MachineValue(value)
                                    if value.type_reference.is_valid() =>
                                {
                                    Some(value.type_reference)
                                }
                                _ => None,
                            }
                        } else if let Ok(Some(bound)) =
                            program.named_bound_callable_selection(constant.symbol)
                            && bound.type_reference.is_valid()
                        {
                            Some(bound.type_reference)
                        } else {
                            None
                        }
                    } else {
                        program.first_named_value_declared_type(path.symbol, path.head_symbol)
                    }
                }
            }
            ExpressionNode::Member(member) => {
                let Some(receiver) = visit(
                    program,
                    parameters,
                    result,
                    member.receiver,
                    state_scope,
                    active,
                )?
                else {
                    active.pop();
                    return Ok(None);
                };
                selected_member_value_type(program, receiver, member.selection)
            }
            ExpressionNode::Indexed(indexed) => {
                if matches!(
                    program.expression_table.expression(indexed.index),
                    ExpressionNode::Range(_)
                ) {
                    None
                } else {
                    match visit(
                        program,
                        parameters,
                        result,
                        indexed.collection,
                        state_scope,
                        active,
                    )? {
                        Some(collection) => Some(collection_element_type(program, collection)?),
                        None => None,
                    }
                }
            }
            ExpressionNode::Cast(cast) => Some(cast.target_type),
            ExpressionNode::SavedSubject(saved) => match program.saved_value_source(saved) {
                Some(value) => visit(program, parameters, result, value, state_scope, active)?,
                None => {
                    return Err(crate::unavailable_judgment("saved value source type"));
                }
            },
            // The exchange's checked result is a structural outcome. Its receiver
            // is storage, so it cannot supply the result type of this call.
            ExpressionNode::Atomic(atomic) if atomic.exchange_operands.is_some() => None,
            ExpressionNode::Atomic(atomic) => visit(
                program,
                parameters,
                result,
                atomic.value,
                state_scope,
                active,
            )?,
            ExpressionNode::Borrow(borrow) => visit(
                program,
                parameters,
                result,
                borrow.target,
                state_scope,
                active,
            )?,
            // A block's type is its final value's.
            ExpressionNode::Block(block) if block.tail.is_valid() => {
                visit(program, parameters, result, block.tail, state_scope, active)?
            }
            ExpressionNode::Match(dispatch) => {
                let arms = program.expression_table.match_arms(dispatch.arms);
                let mut joined = None;
                let mut joined_identity = None;
                for arm in arms {
                    let Some(candidate) =
                        visit(program, parameters, result, arm.value, state_scope, active)?
                    else {
                        active.pop();
                        return Ok(None);
                    };
                    if let Some(previous) = joined
                        && previous != candidate
                    {
                        let expected = *joined_identity
                            .get_or_insert_with(|| program.normalized_type_identity(previous));
                        if expected != program.normalized_type_identity(candidate) {
                            return Err(crate::unavailable_judgment(
                                "incompatible value type at match join",
                            ));
                        }
                    }
                    joined.get_or_insert(candidate);
                }
                joined
            }
            ExpressionNode::Call(call) if call.callback_result_relation.is_valid() => program
                .symbols
                .builtin_atom_symbol(symbols::BuiltinTypeAtom::Bool)
                .and_then(|symbol| {
                    program
                        .type_reference_table
                        .find_named_type_reference(symbol)
                }),
            ExpressionNode::Call(call) => {
                if !call.target_symbol.is_valid()
                    || !program
                        .symbols
                        .symbols()
                        .nodes()
                        .is_valid(call.target_symbol)
                {
                    None
                } else {
                    match program.symbols.get(call.target_symbol).kind {
                        SymbolKind::State => program
                            .state_by_symbol(call.target_symbol)
                            .map(|state| state.return_type)
                            .or_else(|| {
                                program
                                    .trait_machine_signature(call.target_symbol)
                                    .map(|(_, signature)| signature.return_type)
                            }),
                        SymbolKind::Machine => program
                            .machine_by_symbol(call.target_symbol)
                            .and_then(|machine| {
                                program
                                    .machine_states(machine)
                                    .first()
                                    .map(|state| state.return_type)
                            })
                            .or_else(|| {
                                program
                                    .operator_definition_by_symbol(call.target_symbol)
                                    .map(|operator| operator.return_type)
                            })
                            .or_else(|| {
                                program
                                    .trait_machine_signature(call.target_symbol)
                                    .map(|(_, signature)| signature.return_type)
                            }),
                        _ => program
                            .operator_definition_by_symbol(call.target_symbol)
                            .map(|operator| operator.return_type)
                            .or_else(|| {
                                program
                                    .trait_machine_signature(call.target_symbol)
                                    .map(|(_, signature)| signature.return_type)
                            }),
                    }
                }
            }
            _ => None,
        };
        active.pop();
        if let Some(reference) = reference
            && reference.is_valid()
            && !program
                .type_reference_table
                .contains_type_reference(reference)
        {
            return Err(crate::unavailable_judgment(
                "value type with stale source custody",
            ));
        }
        Ok(reference)
    }
    visit(
        program,
        parameters,
        result,
        expression,
        state_scope,
        &mut Vec::new(),
    )
}
