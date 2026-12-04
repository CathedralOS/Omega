use super::IndexIdentityArgument;
use crate::source_state::type_system::type_identity::constraint_identity::atom;
use crate::source_state::type_system::type_identity::constraint_identity::bare;
use crate::source_state::type_system::type_identity::constraint_identity::compound;
use crate::source_state::type_system::type_identity::identity_context::TypeIdentityContext;
use crate::source_state::type_system::type_identity::identity_context::normalize_canonical_index;
use crate::source_state::type_system::type_identity::identity_context::normalize_const_or_nominal_name;
use crate::source_state::type_system::type_identity::identity_context::normalize_index_expression;
use crate::source_state::type_system::type_identity::identity_context::normalize_type_reference;
use crate::source_state::type_system::type_identity::open_index_identity::{
    self, CanonicalIndex, CoreOperandCarrier,
};

use crate::source_state::{
    TypedTrees,
    expression::ExpressionNode,
    types::{TypeReferenceHandle, TypeReferenceNode},
};
use application_identity::const_value::CanonicalConstValue;
use application_identity::const_value::DecodedCanonicalConstValue;
use application_identity::type_identity::vocabulary::ArrayLengthForm;
use application_identity::type_identity::vocabulary::IndexForm;
use application_identity::type_identity::vocabulary::Label;
use symbols::SymbolHandle;

pub(crate) fn index_argument(
    program: &TypedTrees,
    argument: IndexIdentityArgument<'_>,
    context: &TypeIdentityContext<'_>,
) -> String {
    match argument {
        IndexIdentityArgument::TypeArgument(reference) => {
            if !program.contains_type_reference(reference) {
                return rejected(context);
            }
            normalize_type_reference(program, reference, context)
        }
        IndexIdentityArgument::Expression(expression) => {
            if !program.expression_table.expression_is_valid(expression) {
                return rejected(context);
            }
            normalize_index_expression(program, expression, context)
        }
        IndexIdentityArgument::TypeReference(reference) => {
            if !program.contains_type_reference(reference) {
                return rejected(context);
            }
            index_reference(program, reference, context)
        }
        IndexIdentityArgument::Subject(symbol) => {
            if !symbol.is_valid() {
                return rejected(context);
            }
            index_name(program, symbol, program.symbols.name(symbol), context)
        }
        IndexIdentityArgument::FieldProjection { receiver, field } => {
            if !program.expression_table.expression_is_valid(receiver) || !field.is_valid() {
                return rejected(context);
            }
            let declaration = program.symbols.get(field);
            let case = declaration.parent;
            if declaration.kind != symbols::SymbolKind::Field
                || !case.is_valid()
                || program.symbols.get(case).kind != symbols::SymbolKind::Variant
            {
                return rejected(context);
            }
            compound(
                IndexForm::Member,
                [
                    normalize_index_expression(program, receiver, context),
                    atom(Label::Member, program.symbols.name(field)),
                    atom(Label::Case, program.symbols.name(case)),
                ],
            )
        }
        IndexIdentityArgument::StaticArgument(argument) => {
            if argument
                .application
                .as_ref()
                .is_some_and(|application| application.member.is_valid())
            {
                return rejected(context);
            }
            if argument.type_reference.is_valid() {
                if !program.contains_type_reference(argument.type_reference) {
                    return rejected(context);
                }
                let selected = program
                    .static_operand_from_type_reference(argument.type_reference)
                    .ok();
                if context.invalid_application.is_some()
                    && let Some(selected) = &selected
                    && selected.symbol.is_valid()
                    && matches!(
                        program.symbols.get(selected.symbol).kind,
                        symbols::SymbolKind::Machine | symbols::SymbolKind::State
                    )
                {
                    return index_argument(
                        program,
                        IndexIdentityArgument::StaticArgument(selected),
                        context,
                    );
                }
                // A retained value reference and its explicit operand
                // must identify the same value, including record fields
                // and selected operations.
                if matches!(
                    program.type_reference_node(argument.type_reference),
                    TypeReferenceNode::ConstExpression(_)
                ) || selected.as_ref().is_some_and(|selected| {
                    crate::source_state::static_const_argument_value(program, selected).is_some()
                        || (selected.symbol.is_valid()
                            && program.conformance_by_symbol(selected.symbol).is_some())
                }) {
                    return index_reference(program, argument.type_reference, context);
                }
                return normalize_type_reference(program, argument.type_reference, context);
            }
            if let Some(literal) = &argument.const_literal {
                return index_integer(literal, context);
            }
            if !argument.symbol.is_valid()
                && argument.application.is_none()
                && argument.evidence_projection.is_none()
                && let [spelling] = argument.path.as_ref()
                && CanonicalConstValue::from_atom(spelling.as_str())
                    .and_then(|value| value.decode_encoding())
                    .is_some()
            {
                return index_name(program, argument.symbol, spelling.as_str(), context);
            }
            if let Some(identity) = static_callable_argument_identity(program, argument, context) {
                return identity;
            }
            if let Some(identity) = super::identity_context::static_nominal_argument_identity(
                program, argument, context,
            ) {
                return identity;
            }
            if !argument.symbol.is_valid() || argument.evidence_projection.is_some() {
                return rejected(context);
            }
            if context.identifies_constructed_values()
                && program.symbols.get(argument.symbol).kind == symbols::SymbolKind::Conformance
            {
                let head = program.implementation_value_head(argument.symbol);
                let Some(application) = &argument.application else {
                    return index_name(program, head, "", context);
                };
                let lifetimes = if let Some(order) =
                    program.implementation_canonical_lifetime_order(argument.symbol)
                {
                    order
                        .iter()
                        .filter_map(|&ordinal| application.lifetime_arguments.get(ordinal as usize))
                        .collect::<Vec<_>>()
                } else {
                    application
                        .lifetime_arguments
                        .iter()
                        .enumerate()
                        .filter(|(ordinal, _)| {
                            program.application_lifetime_is_relevant(argument.symbol, *ordinal)
                        })
                        .map(|(_, lifetime)| lifetime)
                        .collect::<Vec<_>>()
                };
                let arguments = if let Some(order) =
                    program.implementation_canonical_parameter_order(argument.symbol)
                {
                    order
                        .iter()
                        .filter_map(|&ordinal| application.arguments.get(ordinal as usize))
                        .collect::<Vec<_>>()
                } else {
                    application
                        .arguments
                        .iter()
                        .enumerate()
                        .filter(|(ordinal, _)| {
                            program.application_argument_is_relevant(argument.symbol, *ordinal)
                        })
                        .map(|(_, argument)| argument)
                        .collect::<Vec<_>>()
                };
                if lifetimes.is_empty() && arguments.is_empty() {
                    return index_name(program, head, "", context);
                }
                let owner = index_name(program, head, "", context);
                return compound(
                    IndexForm::StaticApplication,
                    std::iter::once(owner)
                        .chain(lifetimes.into_iter().map(|lifetime| {
                            if context.invalid_application.is_some() {
                                context.lifetime(program, lifetime.as_str())
                            } else {
                                atom(Label::Lifetime, lifetime.as_str())
                            }
                        }))
                        .chain(arguments.into_iter().map(|argument| {
                            index_argument(
                                program,
                                IndexIdentityArgument::StaticArgument(argument),
                                context,
                            )
                        })),
                );
            }
            let owner = index_name(program, argument.symbol, "", context);
            let Some(application) = &argument.application else {
                return owner;
            };
            compound(
                IndexForm::StaticApplication,
                std::iter::once(owner)
                    .chain(application.lifetime_arguments.iter().map(|lifetime| {
                        if context.invalid_application.is_some() {
                            context.lifetime(program, lifetime.as_str())
                        } else {
                            atom(Label::Lifetime, lifetime.as_str())
                        }
                    }))
                    .chain(application.arguments.iter().map(|argument| {
                        index_argument(
                            program,
                            IndexIdentityArgument::StaticArgument(argument),
                            context,
                        )
                    })),
            )
        }
    }
}

fn static_callable_argument_identity(
    program: &TypedTrees,
    argument: &crate::source_state::expression::StaticMachineArgument,
    context: &TypeIdentityContext<'_>,
) -> Option<String> {
    if context.invalid_application.is_none()
        || !argument.symbol.is_valid()
        || !matches!(
            program.symbols.get(argument.symbol).kind,
            symbols::SymbolKind::Machine | symbols::SymbolKind::State
        )
    {
        return None;
    }
    let machine = match program.symbols.get(argument.symbol).kind {
        symbols::SymbolKind::Machine => program.machine_by_symbol(argument.symbol),
        symbols::SymbolKind::State => program.machine_holding_state(argument.symbol),
        _ => unreachable!("callable kinds checked above"),
    };
    let Some(machine) = machine else {
        return Some(rejected(context));
    };
    let states = program.machine_states(machine);
    let state = if argument.symbol == machine.symbol {
        states.first()
    } else {
        let mut matching = states
            .iter()
            .filter(|state| state.symbol == argument.symbol);
        let selected = matching.next();
        if matching.next().is_some() {
            return Some(rejected(context));
        }
        selected
    };
    let Some(state) = state.filter(|state| state.symbol.is_valid()) else {
        return Some(rejected(context));
    };
    if let Some(projection) = context.portable_machine_applications
        && let Some(identity) = projection.nominal_name(program, argument.symbol, context)
    {
        let mut operands = vec![atom(IndexForm::ConstName, &identity)];
        if let Some(application) = &argument.application {
            operands.extend(
                application
                    .lifetime_arguments
                    .iter()
                    .map(|lifetime| context.lifetime(program, lifetime.as_str())),
            );
            operands.extend(application.arguments.iter().map(|argument| {
                index_argument(
                    program,
                    IndexIdentityArgument::StaticArgument(argument),
                    context,
                )
            }));
        }
        if let Some(binding) = &argument.requirement_binding {
            operands.push(atom(
                IndexForm::ConstName,
                &context.qualify_non_binder_name(
                    program,
                    binding.requirement_symbol,
                    program
                        .symbols
                        .display_path(binding.requirement_symbol, "::"),
                ),
            ));
            operands.extend(
                binding
                    .trait_arguments
                    .iter()
                    .map(|argument| normalize_type_reference(program, *argument, context)),
            );
        }
        return Some(compound(IndexForm::StaticApplication, operands));
    }
    let Some(overload) = program.machine_callable_identity_text(machine) else {
        return Some(rejected(context));
    };
    let mut operands = vec![
        atom(
            IndexForm::ConstName,
            &context.qualify_non_binder_name(
                program,
                machine.symbol,
                program.symbols.display_path(machine.symbol, "::"),
            ),
        ),
        atom(
            IndexForm::ConstName,
            &context.qualify_non_binder_name(
                program,
                state.symbol,
                program.symbols.display_path(state.symbol, "::"),
            ),
        ),
        atom(IndexForm::ConstName, &overload),
    ];
    if let Some(application) = &argument.application {
        operands.extend(
            application
                .lifetime_arguments
                .iter()
                .map(|lifetime| context.lifetime(program, lifetime.as_str())),
        );
        operands.extend(application.arguments.iter().map(|argument| {
            index_argument(
                program,
                IndexIdentityArgument::StaticArgument(argument),
                context,
            )
        }));
    }
    if let Some(binding) = &argument.requirement_binding {
        operands.push(atom(
            IndexForm::ConstName,
            &context.qualify_non_binder_name(
                program,
                binding.requirement_symbol,
                program
                    .symbols
                    .display_path(binding.requirement_symbol, "::"),
            ),
        ));
        operands.extend(
            binding
                .trait_arguments
                .iter()
                .map(|argument| normalize_type_reference(program, *argument, context)),
        );
    }
    Some(compound(IndexForm::StaticApplication, operands))
}

pub(crate) fn index_integer(
    literal: &numeric_literals::IntegerLiteral,
    context: &TypeIdentityContext<'_>,
) -> String {
    literal.value_bignum().map_or_else(
        || rejected(context),
        |value| atom(IndexForm::Integer, &value.to_string()),
    )
}

pub(crate) fn index_name(
    program: &TypedTrees,
    symbol: SymbolHandle,
    spelling: &str,
    context: &TypeIdentityContext<'_>,
) -> String {
    if let Some(identity) = index(program, symbol, spelling, context) {
        return identity;
    }
    if let Some(value) = integer(program, symbol, spelling) {
        return atom(IndexForm::Integer, &value.to_string());
    }
    if let Some(value) = boolean(program, symbol, spelling) {
        return atom(IndexForm::Boolean, &value.to_string());
    }
    if let Some(record) = program.conformance_by_symbol(symbol)
        && ((record.lifetime_parameters.is_empty()
            && program.conformance_type_parameters(record).is_empty())
            || (context.identifies_constructed_values()
                && program.implementation_is_closed_value(symbol)))
    {
        let symbol = if context.identifies_constructed_values() {
            program.implementation_value_head(symbol)
        } else {
            symbol
        };
        return match context.portable_machine_applications {
            Some(projection) => projection.record_value(program, symbol, context),
            None => {
                super::portable_machine_applications::portable_operation_record_value_in_context(
                    program, symbol, context,
                )
            }
        }
        .ok()
        .and_then(|value| value.index_identity())
        .unwrap_or_else(|| rejected(context));
    }
    if let Some(declaration) = program.const_declaration_by_symbol(symbol) {
        if let Ok(selected) = program.named_record_selection(declaration.symbol) {
            let value = match selected.target {
                crate::source_state::trait_definition::StaticRecordTarget::Implementation(
                    conformance,
                ) => match context.portable_machine_applications {
                    Some(projection) => projection.record_value(program, conformance, context),
                    None => super::portable_machine_applications::portable_operation_record_value_in_context(
                        program, conformance, context,
                    ),
                },
                crate::source_state::trait_definition::StaticRecordTarget::BoundarySlotView {
                    slot,
                    parent_trait,
                } => super::portable_machine_applications::portable_boundary_slot_view_value_in_context(
                    program,
                    slot,
                    parent_trait,
                    context,
                ),
            };
            return value
                .ok()
                .and_then(|value| value.index_identity())
                .unwrap_or_else(|| rejected(context));
        }
        if let Some(encoding) = declaration
            .evaluated_value
            .as_ref()
            .and_then(|value| value.encoding())
            && let Some(
                DecodedCanonicalConstValue::Array { .. }
                | DecodedCanonicalConstValue::Record { .. }
                | DecodedCanonicalConstValue::Variant { .. },
            ) = CanonicalConstValue::new("", encoding, "").decode_encoding()
        {
            return compound(
                IndexForm::CanonicalConst,
                [
                    atom(
                        Label::Type,
                        &program.normalized_type_identity_text(declaration.declared_type),
                    ),
                    atom(Label::Encoding, encoding),
                ],
            );
        }
    }
    normalize_const_or_nominal_name(program, symbol, spelling, IndexForm::ConstName, context)
}

fn selected(
    context: &TypeIdentityContext<'_>,
    symbol: SymbolHandle,
) -> Option<(usize, TypeReferenceHandle)> {
    if symbol.is_valid() {
        return context
            .substitutions
            .iter()
            .enumerate()
            .rev()
            .find(|(_, (candidate, _))| *candidate == symbol)
            .map(|(index, (_, reference))| (index, *reference));
    }
    None
}

fn selected_index<R>(
    program: &TypedTrees,
    symbol: SymbolHandle,
    context: &TypeIdentityContext<'_>,
    render: impl FnOnce(&TypedTrees, IndexIdentityArgument<'_>, &TypeIdentityContext<'_>) -> R,
    reject: impl FnOnce(&TypeIdentityContext<'_>) -> R,
) -> Option<R> {
    if let Some((argument, outer)) = context.applied_argument(symbol) {
        return Some(render(program, argument, &outer));
    }
    if symbol.is_valid()
        && let Some((_, replacement)) = context
            .index_substitutions
            .iter()
            .find(|(candidate, _)| *candidate == symbol)
    {
        return Some(render(
            program,
            *replacement,
            &TypeIdentityContext {
                index_substitutions: &[],
                ..*context
            },
        ));
    }
    let (ordinal, reference) = selected(context, symbol)?;
    if context.active_const_substitutions.len() >= 64
        || context.active_const_substitutions.contains(&symbol)
    {
        return Some(reject(context));
    }
    let mut active = context.active_const_substitutions.to_vec();
    active.push(symbol);
    let nested = TypeIdentityContext {
        active_const_substitutions: &active,
        ..context.replacement_context_at(ordinal)
    };
    Some(render(
        program,
        IndexIdentityArgument::TypeReference(reference),
        &nested,
    ))
}

/// Follow the same actual-argument frames used by index identity before
/// checking its declared scalar type. A type binder is never a value,
/// and a policy-qualified integer is not its plain carrier.
pub(crate) fn scalar_argument_matches(
    program: &TypedTrees,
    argument: IndexIdentityArgument<'_>,
    context: &TypeIdentityContext<'_>,
    expected: crate::source_state::types::PrimitiveType,
) -> bool {
    use crate::source_state::data::TypeParameterKind;
    if let IndexIdentityArgument::TypeReference(reference) = argument
        && program
            .type_reference_table
            .contains_type_reference(reference)
        && let TypeReferenceNode::ConstExpression(expression) =
            program.type_reference_node(reference)
    {
        return const_expression_scalar_matches(program, *expression, context, expected, 0);
    }
    let operand = match argument {
        IndexIdentityArgument::TypeReference(reference) => {
            match program.static_operand_from_type_reference(reference) {
                Ok(operand) => operand,
                Err(_) => return false,
            }
        }
        IndexIdentityArgument::Subject(symbol) => {
            crate::source_state::expression::StaticMachineArgument {
                symbol,
                ..Default::default()
            }
        }
        IndexIdentityArgument::StaticArgument(argument) => argument.clone(),
        _ => return false,
    };
    let declared = program.data_type_parameter_by_symbol(operand.symbol);
    if let Some(parameter) = declared
        && !matches!(parameter.kind, TypeParameterKind::Const { type_reference }
            | TypeParameterKind::Value { type_reference }
            if matches!(program.type_reference_node(type_reference), TypeReferenceNode::Named { .. })
                && program.primitive_type_reference(type_reference) == Some(expected))
    {
        return false;
    }
    if let Some(matches) = selected_index(
        program,
        operand.symbol,
        context,
        |program, argument, context| scalar_argument_matches(program, argument, context, expected),
        |_| false,
    ) {
        return matches;
    }
    if declared.is_some() {
        return true;
    }
    program
        .prepare_callable_scalar_argument(expected, &operand)
        .is_ok()
}

fn const_expression_scalar_matches(
    program: &TypedTrees,
    expression: crate::source_state::expression::ExpressionHandle,
    context: &TypeIdentityContext<'_>,
    expected: crate::source_state::types::PrimitiveType,
    depth: usize,
) -> bool {
    use crate::source_state::expression::{BinaryOperator, ExpressionNode};
    if depth > 64 || !program.expression_table.expression_is_valid(expression) {
        return false;
    }
    match program.expression_table.expression(expression) {
        ExpressionNode::Boolean(_) => expected == crate::source_state::types::PrimitiveType::Bool,
        ExpressionNode::Integer(literal) => {
            let Some(integer_type) = expected.computational_integer() else {
                return false;
            };
            if let Some(landing) = literal.landing() {
                return landing.landed_type == integer_type
                    && landing.domain == numerics::arithmetic::ArithmeticDomain::Exact;
            }
            literal
                .value_bignum()
                .is_some_and(|value| integer_type.admits(&value))
        }
        ExpressionNode::Name(path) => path.resolved_symbol().is_some_and(|symbol| {
            scalar_argument_matches(
                program,
                IndexIdentityArgument::Subject(symbol),
                context,
                expected,
            )
        }),
        ExpressionNode::Binary(binary) => {
            let Some(carrier) = expected.computational_integer() else {
                return false;
            };
            let policy_matches = if binary.policy == numerics::arithmetic::ArithmeticDomain::Exact {
                true
            } else {
                matches!(
                    (carrier, binary.policy_operands),
                    (
                        numeric_literals::LandedIntegerType::Fixed(expected_carrier),
                        Some([left, right]),
                    ) if left == expected_carrier && right == expected_carrier
                )
            };
            policy_matches
                && matches!(
                    binary.operator,
                    BinaryOperator::Add | BinaryOperator::Subtract | BinaryOperator::Multiply
                )
                && const_expression_scalar_matches(
                    program,
                    binary.left,
                    context,
                    expected,
                    depth + 1,
                )
                && const_expression_scalar_matches(
                    program,
                    binary.right,
                    context,
                    expected,
                    depth + 1,
                )
        }
        ExpressionNode::Call(call) if call.runtime_call.is_none() => {
            let constructed = program
                .expression_table
                .constructed_value_type_reference(expression);
            let return_type = if constructed.is_valid() {
                Some(constructed)
            } else {
                program
                    .machine_by_symbol(call.target_symbol)
                    .and_then(|machine| program.machine_states(machine).first())
                    .map(|entry| entry.return_type)
                    .or_else(|| {
                        program
                            .trait_machine_signature(call.target_symbol)
                            .map(|(_, signature)| signature.return_type)
                    })
                    .or_else(|| {
                        program
                            .bodyless_machine_signature(call.target_symbol)
                            .ok()
                            .flatten()
                            .map(|(_, signature)| signature.return_type)
                    })
            };
            return_type.is_some_and(|return_type| {
                return_type.is_valid()
                    && matches!(
                        program.type_reference_node(return_type),
                        TypeReferenceNode::Named { .. }
                    )
                    && program.primitive_type_reference(return_type) == Some(expected)
            })
        }
        _ => false,
    }
}

pub(crate) fn index_argument_canonical(
    program: &TypedTrees,
    argument: IndexIdentityArgument<'_>,
    context: &TypeIdentityContext<'_>,
) -> CanonicalIndex {
    match argument {
        IndexIdentityArgument::Expression(expression) => {
            if !program.expression_table.expression_is_valid(expression) {
                return CanonicalIndex::rejected(context);
            }
            normalize_canonical_index(program, expression, context)
        }
        IndexIdentityArgument::TypeReference(reference) => {
            if !program.contains_type_reference(reference) {
                return CanonicalIndex::rejected(context);
            }
            index_reference_canonical(program, reference, context)
        }
        IndexIdentityArgument::Subject(symbol) => {
            if !symbol.is_valid() {
                return CanonicalIndex::rejected(context);
            }
            index_name_canonical(program, symbol, program.symbols.name(symbol), context)
        }
        IndexIdentityArgument::StaticArgument(argument) => {
            if argument
                .application
                .as_ref()
                .is_some_and(|application| application.member.is_valid())
            {
                return CanonicalIndex::rejected(context);
            }
            if argument.type_reference.is_valid() {
                if !program.contains_type_reference(argument.type_reference) {
                    return CanonicalIndex::rejected(context);
                }
                let selected = program
                    .static_operand_from_type_reference(argument.type_reference)
                    .ok();
                if context.invalid_application.is_some()
                    && let Some(selected) = &selected
                    && selected.symbol.is_valid()
                    && matches!(
                        program.symbols.get(selected.symbol).kind,
                        symbols::SymbolKind::Machine | symbols::SymbolKind::State
                    )
                {
                    return index_argument_canonical(
                        program,
                        IndexIdentityArgument::StaticArgument(selected),
                        context,
                    );
                }
                if matches!(
                    program.type_reference_node(argument.type_reference),
                    TypeReferenceNode::ConstExpression(_)
                ) || selected.as_ref().is_some_and(|selected| {
                    crate::source_state::static_const_argument_value(program, selected).is_some()
                        || (selected.symbol.is_valid()
                            && program.conformance_by_symbol(selected.symbol).is_some())
                }) {
                    return index_reference_canonical(program, argument.type_reference, context);
                }
                return CanonicalIndex::opaque(
                    normalize_type_reference(program, argument.type_reference, context),
                    CoreOperandCarrier::Other,
                );
            }
            if let Some(literal) = &argument.const_literal {
                return CanonicalIndex::from_integer_literal(literal, context);
            }
            if !argument.symbol.is_valid()
                && argument.application.is_none()
                && argument.evidence_projection.is_none()
                && let [spelling] = argument.path.as_ref()
                && CanonicalConstValue::from_atom(spelling.as_str())
                    .and_then(|value| value.decode_encoding())
                    .is_some()
            {
                return index_name_canonical(program, argument.symbol, spelling.as_str(), context);
            }
            CanonicalIndex::opaque(
                index_argument(
                    program,
                    IndexIdentityArgument::StaticArgument(argument),
                    context,
                ),
                CoreOperandCarrier::Other,
            )
        }
        other => CanonicalIndex::opaque(
            index_argument(program, other, context),
            CoreOperandCarrier::Other,
        ),
    }
}

pub(crate) fn index_name_canonical(
    program: &TypedTrees,
    symbol: SymbolHandle,
    spelling: &str,
    context: &TypeIdentityContext<'_>,
) -> CanonicalIndex {
    if let Some(canonical) = index_canonical(program, symbol, spelling, context) {
        return canonical;
    }
    if let Some(value) = integer(program, symbol, spelling) {
        let carrier = if symbol.is_valid() {
            open_index_identity::carrier_for_symbol(program, symbol)
        } else {
            CoreOperandCarrier::ExactInteger(None)
        };
        let landing = open_index_identity::landing_for_carrier(carrier);
        let effective = match carrier {
            CoreOperandCarrier::ExactInteger(_) | CoreOperandCarrier::PolicyInteger(_, _) => {
                carrier
            }
            _ => CoreOperandCarrier::ExactInteger(None),
        };
        return CanonicalIndex::from_closed_integer(value, landing, effective);
    }
    if let Some(value) = boolean(program, symbol, spelling) {
        return CanonicalIndex::from_closed_boolean(value);
    }
    let identity = index_name(program, symbol, spelling, context);
    CanonicalIndex::opaque(
        identity,
        open_index_identity::carrier_for_symbol(program, symbol),
    )
}

pub(crate) fn index_canonical(
    program: &TypedTrees,
    symbol: SymbolHandle,
    _spelling: &str,
    context: &TypeIdentityContext<'_>,
) -> Option<CanonicalIndex> {
    selected_index(
        program,
        symbol,
        context,
        index_argument_canonical,
        CanonicalIndex::rejected,
    )
}

fn index_reference_canonical(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
    context: &TypeIdentityContext<'_>,
) -> CanonicalIndex {
    if context.invalid_application.is_some()
        && let Ok(selected) = program.static_operand_from_type_reference(reference)
        && identifies_as_static_operand(program, reference, &selected)
    {
        return index_argument_canonical(
            program,
            IndexIdentityArgument::StaticArgument(&selected),
            context,
        );
    }
    match program.type_reference_table.type_reference(reference) {
        TypeReferenceNode::Named { symbol, name } => {
            index_name_canonical(program, *symbol, name.as_str(), context)
        }
        TypeReferenceNode::Generic { base_symbol, .. }
            if context.identifies_constructed_values()
                && program.implementation_is_closed_value(*base_symbol) =>
        {
            index_name_canonical(program, *base_symbol, "", context)
        }
        TypeReferenceNode::ConstExpression(expression) => {
            normalize_canonical_index(program, *expression, context)
        }
        _ => CanonicalIndex::opaque(
            normalize_type_reference(program, reference, context),
            CoreOperandCarrier::Other,
        ),
    }
}

/// A machine, state or applied implementation keeps its operand identity.
/// A closed implementation written by name is the same const record value
/// a call site supplies for it, so it takes `index_name`'s record identity.
fn identifies_as_static_operand(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
    selected: &crate::source_state::expression::StaticMachineArgument,
) -> bool {
    if !selected.symbol.is_valid() {
        return false;
    }
    match program.symbols.get(selected.symbol).kind {
        symbols::SymbolKind::Machine | symbols::SymbolKind::State => true,
        symbols::SymbolKind::Conformance => {
            selected.application.is_some()
                || !matches!(
                    program.type_reference_table.type_reference(reference),
                    TypeReferenceNode::Named { .. }
                )
                || program
                    .conformance_by_symbol(selected.symbol)
                    .is_none_or(|record| {
                        !record.lifetime_parameters.is_empty()
                            || !program.conformance_type_parameters(record).is_empty()
                    })
        }
        _ => false,
    }
}

pub(crate) fn index(
    program: &TypedTrees,
    symbol: SymbolHandle,
    _spelling: &str,
    context: &TypeIdentityContext<'_>,
) -> Option<String> {
    selected_index(program, symbol, context, index_argument, rejected)
}

fn index_reference(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
    context: &TypeIdentityContext<'_>,
) -> String {
    if context.invalid_application.is_some()
        && let Ok(selected) = program.static_operand_from_type_reference(reference)
        && identifies_as_static_operand(program, reference, &selected)
    {
        return index_argument(
            program,
            IndexIdentityArgument::StaticArgument(&selected),
            context,
        );
    }
    match program.type_reference_table.type_reference(reference) {
        TypeReferenceNode::Named { symbol, name } => {
            index_name(program, *symbol, name.as_str(), context)
        }
        TypeReferenceNode::Generic { base_symbol, .. }
            if context.identifies_constructed_values()
                && program.implementation_is_closed_value(*base_symbol) =>
        {
            index_name(program, *base_symbol, "", context)
        }
        TypeReferenceNode::ConstExpression(expression) => {
            normalize_index_expression(program, *expression, context)
        }
        _ => normalize_type_reference(program, reference, context),
    }
}

pub(crate) fn array_length(
    program: &TypedTrees,
    symbol: SymbolHandle,
    _spelling: &str,
    context: &TypeIdentityContext<'_>,
) -> Option<String> {
    selected_index(program, symbol, context, array_length_argument, rejected)
}

fn literal_array_length(value: impl TryInto<usize>, context: &TypeIdentityContext<'_>) -> String {
    match value.try_into() {
        Ok(value) => atom(ArrayLengthForm::Literal, &value.to_string()),
        Err(_) => rejected(context),
    }
}

pub(crate) fn unbound_array_length(
    program: &TypedTrees,
    symbol: SymbolHandle,
    spelling: &str,
    context: &TypeIdentityContext<'_>,
) -> String {
    if symbol.is_valid() {
        let is_value = match program.symbols.get(symbol).kind {
            symbols::SymbolKind::Const | symbols::SymbolKind::Parameter => true,
            symbols::SymbolKind::TypeParameter => program
                .data_type_parameter_by_symbol(symbol)
                .is_some_and(|parameter| parameter.kind.is_const_or_value()),
            _ => false,
        };
        if !is_value {
            return rejected(context);
        }
    }
    if let Some(value) = integer(program, symbol, spelling) {
        literal_array_length(value, context)
    } else {
        atom(
            ArrayLengthForm::ConstParameter,
            &context.name(program, symbol, spelling),
        )
    }
}

pub(crate) fn array_length_expression(
    program: &TypedTrees,
    expression: crate::source_state::expression::ExpressionHandle,
    context: &TypeIdentityContext<'_>,
) -> String {
    let Some(source) = context.index_source(program, expression) else {
        return rejected(context);
    };
    if let ExpressionNode::Integer(value) = program.expression_table.expression(source) {
        return value.value_bignum().map_or_else(
            || rejected(context),
            |value| literal_array_length(value, context),
        );
    }
    if let Some(value) =
        crate::source_state::const_integer::closed_literal(&program.expression_table, source)
    {
        return value.value_bignum().map_or_else(
            || rejected(context),
            |value| literal_array_length(value, context),
        );
    }
    let canonical = normalize_canonical_index(program, expression, context);
    if !canonical.rejected
        && let Some(value) = canonical.closed_integer_value()
    {
        return literal_array_length(value.clone(), context);
    }
    compound(ArrayLengthForm::ConstExpression, [canonical.identity])
}

fn array_length_reference(
    program: &TypedTrees,
    reference: TypeReferenceHandle,
    context: &TypeIdentityContext<'_>,
) -> String {
    if !program.contains_type_reference(reference) {
        return rejected(context);
    }
    // Retained callable/conformance index applications use the existing
    // exact operand route. Ordinary type-only references are not values.
    if context.invalid_application.is_some()
        && let Ok(selected) = program.static_operand_from_type_reference(reference)
        && selected.symbol.is_valid()
        && matches!(
            program.symbols.get(selected.symbol).kind,
            symbols::SymbolKind::Machine
                | symbols::SymbolKind::State
                | symbols::SymbolKind::Conformance
        )
    {
        return compound(
            ArrayLengthForm::ConstExpression,
            [index_reference(program, reference, context)],
        );
    }
    match program.type_reference_table.type_reference(reference) {
        TypeReferenceNode::Named { symbol, name } => {
            array_length(program, *symbol, name.as_str(), context)
                .unwrap_or_else(|| unbound_array_length(program, *symbol, name.as_str(), context))
        }
        TypeReferenceNode::ConstExpression(expression) => {
            array_length_expression(program, *expression, context)
        }
        _ => rejected(context),
    }
}

fn array_length_argument(
    program: &TypedTrees,
    argument: IndexIdentityArgument<'_>,
    context: &TypeIdentityContext<'_>,
) -> String {
    match argument {
        IndexIdentityArgument::TypeArgument(_) => rejected(context),
        IndexIdentityArgument::TypeReference(reference) => {
            array_length_reference(program, reference, context)
        }
        IndexIdentityArgument::Expression(expression)
            if program.expression_table.expression_is_valid(expression) =>
        {
            array_length_expression(program, expression, context)
        }
        IndexIdentityArgument::Subject(symbol) if symbol.is_valid() => {
            array_length(program, symbol, program.symbols.name(symbol), context).unwrap_or_else(
                || unbound_array_length(program, symbol, program.symbols.name(symbol), context),
            )
        }
        IndexIdentityArgument::StaticArgument(argument)
            if argument.application.is_none()
                && argument.evidence_projection.is_none()
                && argument.type_reference.is_valid() =>
        {
            array_length_reference(program, argument.type_reference, context)
        }
        IndexIdentityArgument::StaticArgument(argument)
            if argument.application.is_none()
                && argument.evidence_projection.is_none()
                && !argument.type_reference.is_valid()
                && argument.const_literal.is_some() =>
        {
            argument
                .const_literal
                .as_ref()
                .and_then(numeric_literals::IntegerLiteral::value_bignum)
                .map_or_else(
                    || rejected(context),
                    |value| literal_array_length(value, context),
                )
        }
        _ => compound(
            ArrayLengthForm::ConstExpression,
            [index_argument(program, argument, context)],
        ),
    }
}

pub(crate) fn rejected(context: &TypeIdentityContext<'_>) -> String {
    if let Some(invalid) = context.invalid_application {
        invalid.set(true);
    }
    if let Some(invalid) = context.invalid_index_argument {
        invalid.set(true);
    }
    if let Some(missing) = context.missing_exact_nominal_owner {
        missing.set(true);
    }
    bare(IndexForm::UnsupportedConstSubstitution)
}

fn boolean(program: &TypedTrees, symbol: SymbolHandle, spelling: &str) -> Option<bool> {
    let value = if symbol.is_valid() {
        let declaration = program.const_declaration_by_symbol(symbol)?;
        let encoding = declaration.evaluated_value.as_ref()?.encoding()?;
        CanonicalConstValue::new("", encoding.to_owned(), "").decode_encoding()?
    } else {
        if let Some(value) = application_identity::const_value::boolean_literal_spelling(spelling) {
            return Some(value);
        }
        CanonicalConstValue::from_atom(spelling)?.decode_encoding()?
    };
    match value {
        DecodedCanonicalConstValue::Boolean(value) => Some(value),
        _ => None,
    }
}

fn integer(program: &TypedTrees, symbol: SymbolHandle, spelling: &str) -> Option<bignum::BigInt> {
    if !symbol.is_valid() {
        if let Some(value) = bignum::BigInt::from_decimal_str(spelling) {
            return Some(value);
        }
        let value = CanonicalConstValue::from_atom(spelling)?;
        return match value.identity().decode_encoding()? {
            DecodedCanonicalConstValue::Integer { value, .. } => Some(value),
            _ => None,
        };
    }
    let declaration = program.const_declaration_by_symbol(symbol)?;
    let encoding = declaration.evaluated_value.as_ref()?.encoding()?;
    match CanonicalConstValue::new("", encoding.to_owned(), "").decode_encoding()? {
        DecodedCanonicalConstValue::Integer { value, .. } => Some(value),
        _ => None,
    }
}
