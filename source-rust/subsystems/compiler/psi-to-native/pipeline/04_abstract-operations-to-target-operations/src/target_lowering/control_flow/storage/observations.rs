use super::aggregate_results::established_home;
use super::{KnownUnitInteger, LiveDefinitions, RowSite};
use crate::target_lowering::LoweringError;
use crate::target_lowering::dense_id_map::DenseIdMap;
use crate::target_lowering::scalar::try_lower_integer_operation;
use crate::target_lowering::scalar::{
    KnownInteger, KnownScalar, byte_views, element_views, equal_boolean, equal_integer,
    order_integer, scalar_parameter_location,
};
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use abstract_operations::{
    AbstractFunction, AbstractOperation, AbstractParameter, IntegerArithmeticOperator,
    IntegerOverflowPolicy,
};
use calling_conventions::ValueShape;
use semantic_vocabulary::{IntegerSign, PlaceId, ScalarType, ValueId};
use target_operations::{
    ScalarAbiValue, TargetBooleanExpression, TargetIntegerExpression, TargetScalarExpression,
    TargetUnitOperation, TargetUnitScalarHomeRequirement, TerminalPsiProvenance,
};

#[allow(clippy::too_many_arguments)]
pub(crate) fn lower(
    operation: &AbstractOperation,
    site: &mut RowSite<'_>,
    prepared: &crate::target_lowering::function_signature::PreparedFunctionSignature,
) -> Result<(), LoweringError> {
    let (function, structural_types, live, operations, provenance) = site.parts();
    let mut values = scalar_values(live, &prepared.scalar_parameters, structural_types)?;

    let lower_byte_observation = |operation, values, provenance_operations| {
        byte_views::lower_byte_observation_with_lengths(
            operation,
            function,
            structural_types,
            &prepared.parameters,
            live.element_view_backings(),
            values,
            &live.lengths,
            provenance_operations,
        )
    };
    let lower_element_observation = |operation, values, provenance_operations| {
        element_views::lower_element_observation_with_lengths(
            operation,
            function,
            structural_types,
            &prepared.parameters,
            live.element_view_backings(),
            values,
            &live.lengths,
            provenance_operations,
        )
    };
    match operation {
        AbstractOperation::ByteSequenceRead { .. } => {
            lower_byte_observation(operation, &mut values, &mut provenance.operations)?;
        }
        AbstractOperation::ByteSequencePredicate { operand, .. } => {
            byte_sequence_operand_gate(function, structural_types, prepared, live, operand)?;
            lower_byte_observation(operation, &mut values, &mut provenance.operations)?;
        }
        AbstractOperation::ByteSequenceEqual { left, right, .. } => {
            for operand in [left, right] {
                byte_sequence_operand_gate(function, structural_types, prepared, live, operand)?;
            }
            lower_byte_observation(operation, &mut values, &mut provenance.operations)?;
        }
        AbstractOperation::ElementViewLength { .. }
        | AbstractOperation::ByteSequenceLength { .. }
        | AbstractOperation::ByteSequenceSubslice { .. }
        | AbstractOperation::ElementViewSubslice { .. } => match operation {
            AbstractOperation::ElementViewLength { .. } => {
                lower_element_observation(operation, &mut values, &mut provenance.operations)?;
            }
            AbstractOperation::ByteSequenceLength { .. } => {
                lower_byte_observation(operation, &mut values, &mut provenance.operations)?;
            }
            _ => {}
        },
        AbstractOperation::ElementViewRead { result, .. }
            if matches!(result.scalar_type, ScalarType::IeeeFloat(_)) => {}
        AbstractOperation::ElementViewRead { .. } => {
            lower_element_observation(operation, &mut values, &mut provenance.operations)?;
        }
        _ => {}
    }
    if let AbstractOperation::ByteSequenceSubslice {
        psi_operation,
        result,
        ..
    } = operation
    {
        let (view, _) = byte_views::resolve_byte_view(
            function,
            structural_types,
            &prepared.parameters,
            live.element_view_backings(),
            &values,
            &live.lengths,
            result.place,
            &mut Vec::new(),
        )?;
        record_view_result(
            live,
            function.machine,
            structural_types,
            provenance,
            *psi_operation,
            result,
        )?;
        operations.push(TargetUnitOperation::ByteSequenceSubslice {
            result: result.clone(),
            view,
        });
        return Ok(());
    }
    if let AbstractOperation::ElementViewSubslice {
        psi_operation,
        result,
        ..
    } = operation
    {
        let (view, _, _) = element_views::resolve_element_view(
            function,
            structural_types,
            &prepared.parameters,
            live.element_view_backings(),
            &values,
            &live.lengths,
            result.place,
            &mut Vec::new(),
        )?;
        record_view_result(
            live,
            function.machine,
            structural_types,
            provenance,
            *psi_operation,
            result,
        )?;
        operations.push(TargetUnitOperation::ElementViewSubslice {
            result: result.clone(),
            view,
        });
        return Ok(());
    }
    let (psi_operation, result, scalar_type, expression) = match operation {
        AbstractOperation::IntegerArithmetic {
            psi_operation,
            result,
            scalar_type,
            arithmetic,
            left,
            right,
        } if arithmetic.policy() == IntegerOverflowPolicy::Exact
            && matches!(
                arithmetic.operator(),
                IntegerArithmeticOperator::Add | IntegerArithmeticOperator::Subtract
            ) =>
        {
            use crate::target_lowering::scalar::{IntegerBinaryKind, lower_integer_binary};
            let known = lower_integer_binary(
                &values,
                *result,
                *scalar_type,
                *left,
                *right,
                IntegerBinaryKind::Arithmetic(*arithmetic),
                *psi_operation,
            )?;
            provenance.operations.push(*psi_operation);
            (
                *psi_operation,
                *result,
                ScalarType::Integer(*scalar_type),
                TargetScalarExpression::Integer {
                    scalar_type: *scalar_type,
                    expression: known.into_expression(*result),
                },
            )
        }
        AbstractOperation::IntegerArithmetic {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::IntegerBitwiseAnd {
            psi_operation,
            result,
            ..
        }
        | abstract_operations::bitwise_or_xor_pair_pattern!(psi_operation, result, ..)
        | AbstractOperation::IntegerBitwiseNot {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::IntegerShift {
            psi_operation,
            result,
            ..
        } => {
            if !try_lower_integer_operation(operation, &mut values, &mut provenance.operations)? {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            let known = values
                .remove(result)
                .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
            let expression = known.into_expression(*result)?;
            let TargetScalarExpression::Integer { scalar_type, .. } = &expression else {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            };
            (
                *psi_operation,
                *result,
                ScalarType::Integer(*scalar_type),
                expression,
            )
        }
        AbstractOperation::IntegerExactCast {
            psi_operation,
            obligation,
            result,
            source_type,
            target_type,
            operand,
        } => {
            let operand_value = match values.get(operand).cloned() {
                Some(KnownScalar::Integer { scalar_type, value })
                    if scalar_type == *source_type
                        && source_type.can_exact_cast_to(*target_type) =>
                {
                    value
                }
                Some(_) => return Err(LoweringError::IntegerExactCastTypeMismatch(*result)),
                None => return Err(LoweringError::UnknownValue(*operand)),
            };
            provenance.operations.push(*psi_operation);
            (
                *psi_operation,
                *result,
                ScalarType::Integer(*target_type),
                TargetScalarExpression::Integer {
                    scalar_type: *target_type,
                    expression: TargetIntegerExpression::IntegerExactCast {
                        psi_operation: *psi_operation,
                        obligation: *obligation,
                        source_type: *source_type,
                        operand: Box::new(operand_value.into_expression(*operand)),
                    },
                },
            )
        }
        AbstractOperation::TrappingInteger {
            psi_operation,
            result,
            scalar_type,
            operand_type,
            operation: primitive,
        } => {
            let operand = |value: ValueId, expected: semantic_vocabulary::IntegerType| match values
                .get(&value)
                .cloned()
            {
                Some(KnownScalar::Integer {
                    scalar_type,
                    value: known,
                }) if scalar_type == expected => Ok(Box::new(known.into_expression(value))),
                Some(_) => Err(LoweringError::ValueTypeMismatch(value)),
                None => Err(LoweringError::UnknownValue(value)),
            };
            use terminal_psi::TrappingIntegerOperation as T;
            let (left, right) = match *primitive {
                terminal_psi::trapping_arith_set_pattern!(left, right, ..) => {
                    if operand_type != scalar_type {
                        return Err(LoweringError::ValueTypeMismatch(*result));
                    }
                    (
                        operand(left, *scalar_type)?,
                        Some(operand(right, *scalar_type)?),
                    )
                }
                T::ShiftLeft { value, count } | T::ShiftRight { value, count } => (
                    operand(value, *scalar_type)?,
                    Some(operand(count, *operand_type)?),
                ),
                T::Convert { operand: source } => (operand(source, *operand_type)?, None),
            };
            provenance.operations.push(*psi_operation);
            (
                *psi_operation,
                *result,
                ScalarType::Integer(*scalar_type),
                TargetScalarExpression::Integer {
                    scalar_type: *scalar_type,
                    expression: TargetIntegerExpression::Trapping {
                        psi_operation: *psi_operation,
                        primitive: primitive.primitive(),
                        operand_type: *operand_type,
                        left,
                        right,
                    },
                },
            )
        }
        AbstractOperation::ByteSequenceLength {
            psi_operation,
            result,
            source,
        } => {
            if source.path.is_empty() {
                live.lengths.insert(result.value, source.clone());
            }
            let expression =
                removed_scalar_expression(&mut values, function.machine, result.value)?;
            (*psi_operation, result.value, result.scalar_type, expression)
        }
        AbstractOperation::ElementViewLength {
            psi_operation,
            result,
            source,
        } => {
            live.lengths.insert(result.value, source.clone());
            let expression =
                removed_scalar_expression(&mut values, function.machine, result.value)?;
            (*psi_operation, result.value, result.scalar_type, expression)
        }
        abstract_operations::byte_read_predicate_equal_pattern!(psi_operation, result, ..) => {
            let expression = values
                .remove(&result.value)
                .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?
                .into_expression(result.value)?;
            (*psi_operation, result.value, result.scalar_type, expression)
        }
        AbstractOperation::ElementViewRead {
            psi_operation,
            result,
            ..
        } if matches!(result.scalar_type, ScalarType::IeeeFloat(_)) => {
            let expression = element_views::float_element_read(
                operation,
                function,
                structural_types,
                live.element_view_backings(),
                &values,
                &live.lengths,
            )?;
            provenance.operations.push(*psi_operation);
            (*psi_operation, result.value, result.scalar_type, expression)
        }
        AbstractOperation::ElementViewRead {
            psi_operation,
            result,
            ..
        } => {
            let expression = values
                .remove(&result.value)
                .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?
                .into_expression(result.value)?;
            (*psi_operation, result.value, result.scalar_type, expression)
        }
        AbstractOperation::BooleanEqual {
            psi_operation,
            result,
            left,
            right,
        } => {
            let operand = |value| {
                let known = values
                    .get(&value)
                    .cloned()
                    .ok_or(LoweringError::UnknownValue(value))?;
                let TargetScalarExpression::Boolean(expression) = known.into_expression(value)?
                else {
                    return Err(LoweringError::ValueTypeMismatch(value));
                };
                Ok(KnownScalar::BooleanRuntime(expression))
            };
            let known = equal_boolean(operand(*left)?, operand(*right)?, *psi_operation, *result)?;
            provenance.operations.push(*psi_operation);
            (
                *psi_operation,
                *result,
                ScalarType::Boolean,
                known.into_expression(*result)?,
            )
        }
        AbstractOperation::BooleanNot {
            psi_operation,
            result,
            operand,
        } => {
            let known_operand = values
                .get(operand)
                .cloned()
                .ok_or(LoweringError::UnknownValue(*operand))?;
            let TargetScalarExpression::Boolean(operand_expression) =
                known_operand.into_expression(*operand)?
            else {
                return Err(LoweringError::ValueTypeMismatch(*result));
            };
            provenance.operations.push(*psi_operation);
            (
                *psi_operation,
                *result,
                ScalarType::Boolean,
                TargetScalarExpression::Boolean(TargetBooleanExpression::Not {
                    psi_operation: *psi_operation,
                    operand: Box::new(operand_expression),
                }),
            )
        }
        abstract_operations::integer_equal_less_pair_pattern!(
            psi_operation,
            result,
            left,
            right,
            ..
        )
        | AbstractOperation::IntegerLessOrEqual {
            psi_operation,
            result,
            left,
            right,
        } => {
            let left_value = values
                .get(left)
                .cloned()
                .ok_or(LoweringError::UnknownValue(*left))?;
            let right_value = values
                .get(right)
                .cloned()
                .ok_or(LoweringError::UnknownValue(*right))?;
            let known = if matches!(operation, AbstractOperation::IntegerEqual { .. }) {
                equal_integer(
                    *left,
                    left_value,
                    *right,
                    right_value,
                    *psi_operation,
                    *result,
                )?
            } else {
                order_integer(
                    *left,
                    left_value,
                    *right,
                    right_value,
                    *psi_operation,
                    *result,
                    matches!(operation, AbstractOperation::IntegerLessOrEqual { .. }),
                )?
            };
            provenance.operations.push(*psi_operation);
            (
                *psi_operation,
                *result,
                ScalarType::Boolean,
                known.into_expression(*result)?,
            )
        }
        _ => return Err(LoweringError::unsupported_control_flow(function.machine)),
    };
    let shape = ValueShape::for_internal_scalar(scalar_type)
        .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?;
    let home = TargetUnitScalarHomeRequirement {
        defining_operation: psi_operation,
        source_value: result,
        scalar_type,
        shape,
    };
    match scalar_type {
        ScalarType::Callable(_) | ScalarType::IeeeFloat(_) | ScalarType::Boolean => {
            std::sync::Arc::make_mut(&mut live.scalar_homes).insert(result, home);
        }
        ScalarType::Integer(_) => {
            live.integers.insert(result, KnownUnitInteger::Home(home));
        }
    }
    operations.push(TargetUnitOperation::ScalarDefinition {
        result_home: home,
        expression,
    });
    Ok(())
}

pub(crate) fn scalar_values(
    live: &LiveDefinitions,
    parameters: &[ScalarAbiValue],
    types: &StructuralTypeLookup<'_>,
) -> Result<DenseIdMap<ValueId, KnownScalar>, LoweringError> {
    let mut values = live
        .integers
        .iter()
        .map(|(value, known)| {
            let scalar_type = known.scalar_type();
            let expression = match *known {
                KnownUnitInteger::BlockParameter {
                    block,
                    value,
                    scalar_type,
                } => TargetIntegerExpression::BlockParameter(
                    target_operations::TargetScalarBlockValue {
                        block,
                        value,
                        scalar_type: ScalarType::Integer(scalar_type),
                    },
                ),
                KnownUnitInteger::Parameter {
                    parameter_index, ..
                } => {
                    let parameter_index = usize::try_from(parameter_index)
                        .map_err(|_| LoweringError::UnknownValue(value))?;
                    let parameter = parameters
                        .get(parameter_index)
                        .ok_or(LoweringError::UnknownValue(value))?;
                    if parameter.value != value
                        || parameter.scalar_type != ScalarType::Integer(scalar_type)
                    {
                        return Err(LoweringError::ValueTypeMismatch(value));
                    }
                    TargetIntegerExpression::Parameter {
                        source_value: value,
                        parameter_index,
                        location: scalar_parameter_location(
                            &AbstractParameter {
                                value,
                                scalar_type: parameter.scalar_type,
                            },
                            &parameter.placement,
                            types,
                        )?,
                    }
                }
                KnownUnitInteger::Immediate { value: literal, .. } => {
                    TargetIntegerExpression::Immediate {
                        source_value: value,
                        value: literal,
                    }
                }
                KnownUnitInteger::Home(home) => TargetIntegerExpression::ScalarHome(home),
            };
            Ok((
                value,
                KnownScalar::Integer {
                    scalar_type,
                    value: KnownInteger::Runtime(expression),
                },
            ))
        })
        .collect::<Result<DenseIdMap<_, _>, LoweringError>>()?;
    for (parameter_index, parameter) in parameters.iter().enumerate() {
        if parameter.scalar_type == ScalarType::Boolean {
            values.insert(
                parameter.value,
                KnownScalar::BooleanRuntime(TargetBooleanExpression::Parameter {
                    source_value: parameter.value,
                    parameter_index,
                    location: scalar_parameter_location(
                        &AbstractParameter {
                            value: parameter.value,
                            scalar_type: parameter.scalar_type,
                        },
                        &parameter.placement,
                        types,
                    )?,
                }),
            );
        }
    }
    for (value, (_, immediate)) in &live.booleans {
        values.insert(value, KnownScalar::Boolean(*immediate));
    }
    for (value, home) in live.scalar_homes.iter() {
        if home.scalar_type == ScalarType::Boolean {
            values.insert(
                value,
                KnownScalar::BooleanRuntime(TargetBooleanExpression::ScalarHome(*home)),
            );
        }
    }
    for (value, parameter) in &live.scalar_block_parameters {
        if matches!(
            parameter.scalar_type,
            ScalarType::IeeeFloat(_) | ScalarType::Callable(_)
        ) {
            continue;
        }
        if parameter.scalar_type != ScalarType::Boolean || parameter.value != value {
            return Err(LoweringError::ValueTypeMismatch(value));
        }
        values.insert(
            value,
            KnownScalar::BooleanRuntime(TargetBooleanExpression::BlockParameter(*parameter)),
        );
    }
    Ok(values)
}

pub(crate) fn bounded_owner_storage(
    function: &AbstractFunction,
    structural_types: &StructuralTypeLookup<'_>,
    live: &LiveDefinitions,
    source: PlaceId,
) -> bool {
    let bounded_owner = |structural_type| {
        structural_types
            .get(structural_type)
            .is_some_and(|declaration| declaration.shape.is_bounded_owned_byte_sequence())
    };
    (live.address_joins.contains(source)
        && super::transfers::address_parameter(function, live, source)
            .is_some_and(|parameter| bounded_owner(parameter.structural_type)))
        || live
            .structural_homes
            .get(&source)
            .is_some_and(|home| bounded_owner(home.structural_type()))
}

fn byte_sequence_operand_gate(
    function: &AbstractFunction,
    structural_types: &StructuralTypeLookup<'_>,
    prepared: &crate::target_lowering::function_signature::PreparedFunctionSignature,
    live: &LiveDefinitions,
    operand: &terminal_psi::control_flow::ByteSequenceOperand,
) -> Result<(), LoweringError> {
    match operand {
        terminal_psi::control_flow::ByteSequenceOperand::Whole { .. } => {}
        terminal_psi::control_flow::ByteSequenceOperand::Field {
            source,
            field,
            length,
        } => {
            let authority = super::primitive_storage::byte_field_observation(
                function,
                structural_types,
                prepared,
                live,
                source.place,
                &source.path,
                *field,
                terminal_semantics::SequenceFieldObservation::Contents,
            )?;
            if source.access != terminal_psi::StructuralAccess::SharedBorrow
                || authority.access == terminal_psi::StructuralAccess::WriteOnlyBorrow
                || !function.operations().any(|candidate| {
                    matches!(candidate,
                AbstractOperation::StructuralByteSequenceFieldLength {
                    source: measured, path, field: measured_field, result, ..
                } if *measured == source.place && *path == source.path
                    && measured_field == field && result.value == *length)
                })
            {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
            let scalar = live
                .integers
                .get(length)
                .ok_or_else(|| LoweringError::unsupported_control_flow(function.machine))?
                .scalar_type();
            if scalar.sign() != IntegerSign::Unsigned
                || scalar.bits() != Some(64)
                || scalar.is_address()
            {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
        }
    }
    Ok(())
}

fn removed_scalar_expression(
    values: &mut DenseIdMap<ValueId, KnownScalar>,
    machine: semantic_vocabulary::MachineId,
    result_value: ValueId,
) -> Result<TargetScalarExpression, LoweringError> {
    values
        .remove(&result_value)
        .ok_or_else(|| LoweringError::unsupported_control_flow(machine))?
        .into_expression(result_value)
}

fn record_view_result(
    live: &mut LiveDefinitions,
    machine: semantic_vocabulary::MachineId,
    structural_types: &StructuralTypeLookup<'_>,
    provenance: &mut TerminalPsiProvenance,
    psi_operation: semantic_vocabulary::OperationId,
    result: &terminal_psi::StructuralOperationResult,
) -> Result<(), LoweringError> {
    if live
        .views
        .insert(result.place, (psi_operation, result.structural_type))
        .is_some()
    {
        return Err(LoweringError::unsupported_control_flow(machine));
    }
    established_home(live, psi_operation, result, structural_types, machine)?;
    provenance.operations.push(psi_operation);
    Ok(())
}
