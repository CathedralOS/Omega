use super::super::{
    Builder, IntegerSign, IntegerValue, LegalizedScalarInstructionKind, MachineSemanticKind,
    RegisterConstraintKey, SaturatingCarrier, SelectedConstraintKeys, SelectedInstructionId,
    SelectedInstructionKind, SelectedInstructionProvenance, TrappingForm, TrappingOperation,
    VirtualRegisterId,
};
use crate::instruction_selection::SelectedInstructionError;
use crate::instruction_selection::selection::construction::scalar_graph::structural::operation_provenance;

use target_vocabulary::arithmetic::fixed_integer_word;

pub(crate) fn emit(
    function: usize,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    operation: &legalized_operations::LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let invalid = || SelectedInstructionError::unsupported_shape(function);
    let result = operation.result.ok_or_else(invalid)?;
    let scalar_type = result.scalar_type;
    let constraints = builder.constraints;
    let normalized_result = |builder: &mut Builder<'_>,
                             normalization: SelectedInstructionKind,
                             raw: VirtualRegisterId|
     -> Result<VirtualRegisterId, SelectedInstructionError> {
        if normalization == SelectedInstructionKind::CopyI64 {
            Ok(raw)
        } else {
            let output = builder.register(result.value, result.definition_site, scalar_type)?;
            builder.emit_integer(
                normalization,
                crate::instruction_selection::selection::scalar_call_abi::normalization_constraint(
                    normalization,
                    &constraints.keys,
                ),
                &[raw, output],
                super::super::value_provenance(result.value),
            )?;
            Ok(output)
        }
    };
    Ok(match &operation.kind {
        LegalizedScalarInstructionKind::Constant(value) => {
            if scalar_type == semantic_vocabulary::ClosedScalarType::Boolean
                && !matches!(value, IntegerValue::Unsigned(0 | 1))
            {
                return Err(invalid());
            }
            if matches!(
                scalar_type,
                semantic_vocabulary::ClosedScalarType::IeeeFloat(
                    semantic_vocabulary::IeeeFloatFormat::Binary32
                )
            ) && !matches!(value, IntegerValue::Unsigned(bits) if *bits <= u128::from(u32::MAX))
                || matches!(
                    scalar_type,
                    semantic_vocabulary::ClosedScalarType::IeeeFloat(
                        semantic_vocabulary::IeeeFloatFormat::Binary64
                    )
                ) && !matches!(value, IntegerValue::Unsigned(bits) if *bits <= u128::from(u64::MAX))
            {
                return Err(invalid());
            }
            if scalar_type == semantic_vocabulary::ClosedScalarType::Boolean
                && !matches!(value, IntegerValue::Unsigned(0 | 1))
            {
                return Err(invalid());
            }
            let output = builder.register(result.value, result.definition_site, scalar_type)?;
            builder.emit_materialize_i64(
                *value,
                output,
                operation_provenance(operation, vec![result.value]),
            )?;
            output
        }
        LegalizedScalarInstructionKind::BitwiseAnd { left, right }
        | LegalizedScalarInstructionKind::BitwiseOr { left, right }
        | LegalizedScalarInstructionKind::BitwiseXor { left, right } => {
            let (_, left_register, _, left_type) = builder.resolve(*left).ok_or_else(invalid)?;
            let (_, right_register, _, right_type) = builder.resolve(*right).ok_or_else(invalid)?;
            if left_type != scalar_type
                || right_type != scalar_type
                || fixed_integer_word(scalar_type).is_none()
            {
                return Err(invalid());
            }
            let output = builder.register(result.value, result.definition_site, scalar_type)?;
            builder.emit_integer(
                match operation.kind {
                    LegalizedScalarInstructionKind::BitwiseOr { .. } => {
                        SelectedInstructionKind::BitwiseOrI64
                    }
                    LegalizedScalarInstructionKind::BitwiseXor { .. } => {
                        SelectedInstructionKind::BitwiseXorI64
                    }
                    _ => SelectedInstructionKind::BitwiseAndI64,
                },
                constraints.keys.subtract_i64,
                &[left_register, right_register, output],
                operation_provenance(operation, vec![*left, *right, result.value]),
            )?;
            output
        }
        LegalizedScalarInstructionKind::BitwiseNot { operand } => {
            let (_, input, _, operand_type) = builder.resolve(*operand).ok_or_else(invalid)?;
            if operand_type != scalar_type || fixed_integer_word(scalar_type).is_none() {
                return Err(invalid());
            }
            let raw = builder.register(result.value, result.definition_site, scalar_type)?;
            builder.emit_integer(
                SelectedInstructionKind::BitwiseNotI64,
                constraints.keys.copy_i64,
                &[input, raw],
                operation_provenance(operation, vec![*operand, result.value]),
            )?;
            let normalization = if matches!(scalar_type, semantic_vocabulary::ClosedScalarType::Integer(integer)
                    if integer.sign() == IntegerSign::Unsigned)
            {
                crate::instruction_selection::selection::scalar_call_abi::integer_carrier_normalization(scalar_type)
            } else {
                SelectedInstructionKind::CopyI64
            };
            normalized_result(builder, normalization, raw)?
        }
        LegalizedScalarInstructionKind::SaturatingBinary {
            operator,
            left,
            right,
        } => {
            use legalized_operations::LegalizedSaturatingOperator as Operator;
            use semantic_vocabulary::{ClosedScalarType, IntegerCarrier};

            let (_, left_register, _, left_type) = builder.resolve(*left).ok_or_else(invalid)?;
            let (_, right_register, _, right_type) = builder.resolve(*right).ok_or_else(invalid)?;
            let ClosedScalarType::Integer(integer) = scalar_type else {
                return Err(invalid());
            };
            if left_type != scalar_type
                || right_type != scalar_type
                || integer.carrier() != IntegerCarrier::Fixed
                || integer.bits() > 64
            {
                return Err(invalid());
            }
            let carrier = SaturatingCarrier::from_integer(integer.as_checking()).unwrap_or(
                if integer.sign() == IntegerSign::Signed {
                    SaturatingCarrier::I64
                } else {
                    SaturatingCarrier::U64
                },
            );
            let mut provenance = operation_provenance(operation, vec![*left, *right, result.value]);
            let mut pinned = false;
            let (kind, constraint, scratch) = match *operator {
                Operator::Add | Operator::Subtract => saturating_add_or_subtract_selection(
                    *operator == Operator::Add,
                    carrier,
                    &constraints.keys,
                ),
                Operator::Multiply => (
                    SelectedInstructionKind::SaturatingMultiply { carrier },
                    saturating_multiply_selection(carrier, &constraints.keys),
                    BinaryScratch::Signed,
                ),
                Operator::Divide {
                    obligation,
                    accepted_fact,
                }
                | Operator::Remainder {
                    obligation,
                    accepted_fact,
                } => {
                    provenance.obligations.push(obligation);
                    pinned = environment.target().architecture == target::Architecture::X86_64;
                    saturating_division_selection(
                        matches!(operator, Operator::Divide { .. }),
                        carrier,
                        obligation,
                        accepted_fact,
                        &constraints.keys,
                        environment.target().architecture,
                    )
                }
            };
            let physical_type = ClosedScalarType::Integer(
                semantic_vocabulary::ClosedIntegerType::new(carrier.sign(), carrier.bits())
                    .map_err(|_| invalid())?,
            );
            let raw = builder.register(result.value, result.definition_site, physical_type)?;
            let [left_register, right_register] = binary_operands(
                builder,
                constraint,
                (*left, left_register),
                (*right, right_register),
            )?;
            let mut operands = vec![left_register, right_register, raw];
            scratch.append(builder, &mut operands)?;
            builder.emit_integer(kind, constraint, &operands, provenance)?;
            let raw = if pinned {
                builder.copy(raw, result.value, result.definition_site, physical_type)?
            } else {
                raw
            };
            if carrier.bits() == integer.bits() {
                raw
            } else {
                let limited = super::super::ValueSequence {
                    state: builder,
                    value: result.value,
                    site: result.definition_site,
                    provenance: super::super::value_provenance(result.value),
                }
                .clamp_saturating_word(raw, integer)?;
                builder.copy(limited, result.value, result.definition_site, scalar_type)?
            }
        }
        LegalizedScalarInstructionKind::TrappingBinary { form, left, right } => {
            let (_, left_register, _, left_type) = builder.resolve(*left).ok_or_else(invalid)?;
            let (_, right_register, _, right_type) = builder.resolve(*right).ok_or_else(invalid)?;
            let integer = fixed_integer_word(scalar_type).ok_or_else(invalid)?;
            if left_type != scalar_type
                || !carries_trapping(scalar_type, form.carrier)
                || !trapping_right_type(*form, scalar_type, right_type)
            {
                return Err(invalid());
            }
            let provenance = operation_provenance(operation, vec![*left, *right, result.value]);
            if form.carrier.bits() == integer.bits() {
                let output = builder.register(result.value, result.definition_site, scalar_type)?;
                let constraint = trapping_constraint(*form, &constraints.keys)?;
                let [left_register, right_register] = binary_operands(
                    builder,
                    constraint,
                    (*left, left_register),
                    (*right, right_register),
                )?;
                let scratch = instruction_scratch(builder, 3, IntegerSign::Unsigned)?;
                builder.emit_integer(
                    SelectedInstructionKind::TrappingInteger { form: *form },
                    constraint,
                    &[left_register, right_register, output, scratch],
                    provenance,
                )?;
                output
            } else {
                select_partial_trapping_binary(
                    builder,
                    &constraints.keys,
                    result,
                    integer,
                    *form,
                    (*left, left_register),
                    (*right, right_register),
                    provenance,
                )?
            }
        }
        LegalizedScalarInstructionKind::TrappingConvert {
            form,
            source,
            operand,
        } => {
            let (_, input, _, operand_type) = builder.resolve(*operand).ok_or_else(invalid)?;
            let integer = fixed_integer_word(scalar_type).ok_or_else(invalid)?;
            if !carries_trapping(scalar_type, form.carrier)
                || !carries_trapping(operand_type, *source)
                || form.operation
                    != (TrappingOperation::Convert {
                        source: source.sign(),
                    })
            {
                return Err(invalid());
            }
            let provenance = operation_provenance(operation, vec![*operand, result.value]);
            if form.carrier.bits() == integer.bits() {
                let output = builder.register(result.value, result.definition_site, scalar_type)?;
                let scratch = instruction_scratch(builder, 2, IntegerSign::Unsigned)?;
                builder.emit_integer(
                    SelectedInstructionKind::TrappingInteger { form: *form },
                    trapping_constraint(*form, &constraints.keys)?,
                    &[input, output, scratch],
                    provenance,
                )?;
                output
            } else {
                select_partial_trapping_convert(
                    builder,
                    &constraints.keys,
                    result,
                    integer,
                    *form,
                    input,
                    provenance,
                )?
            }
        }
        LegalizedScalarInstructionKind::WrappingRemainder {
            left,
            right,
            obligation,
            accepted_fact,
        }
        | LegalizedScalarInstructionKind::WrappingDivide {
            left,
            right,
            obligation,
            accepted_fact,
        } => {
            let (_, left_register, _, left_type) = builder.resolve(*left).ok_or_else(invalid)?;
            let (_, right_register, _, right_type) = builder.resolve(*right).ok_or_else(invalid)?;
            let integer = fixed_integer_word(scalar_type).ok_or_else(invalid)?;
            if left_type != scalar_type || right_type != scalar_type {
                return Err(invalid());
            }
            let divides = matches!(
                operation.kind,
                LegalizedScalarInstructionKind::WrappingDivide { .. }
            );
            if !divides
                && let Some(output) = power_of_two_remainder(
                    builder,
                    operation,
                    result,
                    *left,
                    left_register,
                    *right,
                    *obligation,
                )?
            {
                return Ok(output);
            }
            let selection = WrappingDivision::of(divides, integer);
            let (kind, key) =
                selection.kind_and_key(*obligation, *accepted_fact, &constraints.keys);
            let raw = builder.register(result.value, result.definition_site, scalar_type)?;
            let [left_register, right_register] = binary_operands(
                builder,
                key,
                (*left, left_register),
                (*right, right_register),
            )?;
            let mut operands = vec![left_register, right_register, raw];
            let scratch = if selection == WrappingDivision::DivideU64 {
                BinaryScratch::ZeroHighHalf
            } else {
                BinaryScratch::Signed
            };
            scratch.on_x86(builder).append(builder, &mut operands)?;
            builder.emit_integer(
                kind,
                key,
                &operands,
                obligated_binary_provenance(operation, *left, *right, result.value, *obligation),
            )?;
            if selection != WrappingDivision::DivideSignedNarrow {
                if environment.target().architecture == target::Architecture::X86_64 {
                    builder.copy(raw, result.value, result.definition_site, scalar_type)?
                } else {
                    raw
                }
            } else {
                let output = builder.register(result.value, result.definition_site, scalar_type)?;
                let (kind, key) = crate::instruction_selection::selection::scalar_call_abi::integer_carrier_transfer(scalar_type, &constraints.keys);
                builder.emit_integer(
                    kind,
                    key,
                    &[raw, output],
                    super::super::value_provenance(result.value),
                )?;
                output
            }
        }
        LegalizedScalarInstructionKind::WrappingAdd { left, right }
        | LegalizedScalarInstructionKind::WrappingSubtract { left, right }
        | LegalizedScalarInstructionKind::WrappingMultiply { left, right } => {
            let (_, left_register, _, left_type) = builder.resolve(*left).ok_or_else(invalid)?;
            let (_, right_register, _, right_type) = builder.resolve(*right).ok_or_else(invalid)?;
            if left_type != scalar_type
                || right_type != scalar_type
                || fixed_integer_word(scalar_type).is_none()
            {
                return Err(invalid());
            }
            let (kind, key) = match operation.kind {
                LegalizedScalarInstructionKind::WrappingSubtract { .. } => (
                    SelectedInstructionKind::WrappingSubtractI64,
                    constraints.keys.subtract_i64,
                ),
                LegalizedScalarInstructionKind::WrappingMultiply { .. } => (
                    SelectedInstructionKind::WrappingMultiplyI64,
                    constraints.keys.multiply_i64,
                ),
                _ => (
                    SelectedInstructionKind::WrappingAddI64,
                    constraints.keys.add_i64,
                ),
            };
            let raw = builder.register(result.value, result.definition_site, scalar_type)?;
            let [left_register, right_register] = binary_operands(
                builder,
                key,
                (*left, left_register),
                (*right, right_register),
            )?;
            builder.emit_integer(
                kind,
                key,
                &[left_register, right_register, raw],
                operation_provenance(operation, vec![*left, *right, result.value]),
            )?;
            let normalization =
                crate::instruction_selection::selection::scalar_call_abi::integer_carrier_normalization(scalar_type);
            normalized_result(builder, normalization, raw)?
        }
        LegalizedScalarInstructionKind::WrappingShiftLeft { value, count }
        | LegalizedScalarInstructionKind::WrappingShiftRight { value, count }
        | LegalizedScalarInstructionKind::ExactShiftLeft { value, count, .. }
        | LegalizedScalarInstructionKind::ExactShiftRight { value, count, .. } => {
            let (_, value_register, _, resolved_value_type) =
                builder.resolve(*value).ok_or_else(invalid)?;
            let (_, mut count_register, count_site, count_type) =
                builder.resolve(*count).ok_or_else(invalid)?;
            let semantic_vocabulary::ClosedScalarType::Integer(value_integer) = scalar_type else {
                return Err(invalid());
            };
            let semantic_vocabulary::ClosedScalarType::Integer(count_integer) = count_type else {
                return Err(invalid());
            };
            if resolved_value_type != scalar_type
                || value_integer.carrier() != semantic_vocabulary::IntegerCarrier::Fixed
                || !(1..=64).contains(&value_integer.bits())
                || count_integer.carrier() != semantic_vocabulary::IntegerCarrier::Fixed
                || !(1..=64).contains(&count_integer.bits())
            {
                return Err(invalid());
            }
            let proof = match operation.kind {
                LegalizedScalarInstructionKind::ExactShiftLeft {
                    obligation,
                    accepted_fact,
                    ..
                }
                | LegalizedScalarInstructionKind::ExactShiftRight {
                    obligation,
                    accepted_fact,
                    ..
                } => Some((obligation, accepted_fact)),
                _ => None,
            };
            if proof.is_none() && value_integer.bits() < 64 {
                count_register = super::super::ValueSequence {
                    state: builder,
                    value: *count,
                    site: count_site,
                    provenance: super::super::value_provenance(*count),
                }
                .wrapping_shift_count(
                    count_register,
                    count_integer.sign(),
                    value_integer.bits(),
                )?;
            }
            let left_shift = matches!(
                operation.kind,
                LegalizedScalarInstructionKind::WrappingShiftLeft { .. }
                    | LegalizedScalarInstructionKind::ExactShiftLeft { .. }
            );
            let signed = value_integer.sign() == IntegerSign::Signed;
            let kind = match (proof, left_shift) {
                (None, true) => SelectedInstructionKind::WrappingShiftLeftI64,
                (None, false) if signed => SelectedInstructionKind::WrappingShiftRightI64,
                (None, false) => SelectedInstructionKind::WrappingShiftRightU64,
                (Some((obligation, accepted_fact)), true) => {
                    SelectedInstructionKind::ExactShiftLeftI64 {
                        obligation,
                        accepted_fact,
                    }
                }
                (Some((obligation, accepted_fact)), false) if signed => {
                    SelectedInstructionKind::ExactShiftRightI64 {
                        obligation,
                        accepted_fact,
                    }
                }
                (Some((obligation, accepted_fact)), false) => {
                    SelectedInstructionKind::ExactShiftRightU64 {
                        obligation,
                        accepted_fact,
                    }
                }
            };
            let key = constraints.keys.shift_i64;
            let raw = builder.register(result.value, result.definition_site, scalar_type)?;
            let [value_register, count_register] = binary_operands(
                builder,
                key,
                (*value, value_register),
                (*count, count_register),
            )?;
            builder.emit_integer(
                kind,
                key,
                &[value_register, count_register, raw],
                SelectedInstructionProvenance::from_data(
                    selected_instructions::SelectedInstructionProvenanceData {
                        operations: vec![operation.operation],
                        values: vec![*value, *count, result.value],
                        obligations: proof
                            .map(|(obligation, _)| obligation)
                            .into_iter()
                            .collect(),
                        work: operation.work.clone(),
                        ..Default::default()
                    },
                ),
            )?;
            let normalization = if proof.is_some() {
                SelectedInstructionKind::CopyI64
            } else {
                crate::instruction_selection::selection::scalar_call_abi::integer_carrier_normalization(scalar_type)
            };
            normalized_result(builder, normalization, raw)?
        }
        LegalizedScalarInstructionKind::ExactBinary {
            operator,
            left,
            right,
            obligation,
            accepted_fact,
        } => {
            let (_, left_register, _, left_type) = builder.resolve(*left).ok_or_else(invalid)?;
            let (_, right_register, _, right_type) = builder.resolve(*right).ok_or_else(invalid)?;
            let operands_match = if *operator
                == legalized_operations::LegalizedExactIntegerOperator::Add
            {
                matches!((scalar_type, left_type, right_type),
                    (semantic_vocabulary::ClosedScalarType::Integer(result), semantic_vocabulary::ClosedScalarType::Integer(left), semantic_vocabulary::ClosedScalarType::Integer(right))
                        if result.as_checking().admits_exact_add_operands(left.as_checking(), right.as_checking()))
            } else if *operator == legalized_operations::LegalizedExactIntegerOperator::Subtract {
                matches!((scalar_type, left_type, right_type),
                    (semantic_vocabulary::ClosedScalarType::Integer(result), semantic_vocabulary::ClosedScalarType::Integer(left), semantic_vocabulary::ClosedScalarType::Integer(right))
                        if result.as_checking().admits_exact_subtract_operands(left.as_checking(), right.as_checking()))
            } else {
                left_type == scalar_type && right_type == scalar_type
            };
            if !operands_match {
                return Err(invalid());
            }
            let divide_operator = matches!(
                *operator,
                legalized_operations::LegalizedExactIntegerOperator::Divide
                    | legalized_operations::LegalizedExactIntegerOperator::Remainder
            );
            if divide_operator && fixed_integer_word(scalar_type).is_none() {
                return Err(invalid());
            }
            let unsigned_divide = divide_operator
                && scalar_type
                    == semantic_vocabulary::ClosedScalarType::Integer(
                        semantic_vocabulary::ClosedIntegerType::new(IntegerSign::Unsigned, 64)
                            .map_err(|_| invalid())?,
                    );
            if *operator == legalized_operations::LegalizedExactIntegerOperator::Remainder
                && let Some(output) = power_of_two_remainder(
                    builder,
                    operation,
                    result,
                    *left,
                    left_register,
                    *right,
                    *obligation,
                )?
            {
                return Ok(output);
            }
            let (kind, key) = match operator {
                legalized_operations::LegalizedExactIntegerOperator::Divide => {
                    if unsigned_divide {
                        (
                            SelectedInstructionKind::ExactDivideU64 {
                                obligation: *obligation,
                                accepted_fact: *accepted_fact,
                            },
                            constraints.keys.divide_u64,
                        )
                    } else {
                        (
                            SelectedInstructionKind::ExactDivideI64 {
                                obligation: *obligation,
                                accepted_fact: *accepted_fact,
                            },
                            constraints.keys.divide_i64,
                        )
                    }
                }
                legalized_operations::LegalizedExactIntegerOperator::Remainder => {
                    if unsigned_divide {
                        (
                            SelectedInstructionKind::ExactRemainderU64 {
                                obligation: *obligation,
                                accepted_fact: *accepted_fact,
                            },
                            constraints.keys.remainder_u64,
                        )
                    } else {
                        (
                            SelectedInstructionKind::ExactRemainderI64 {
                                obligation: *obligation,
                                accepted_fact: *accepted_fact,
                            },
                            constraints.keys.remainder_i64,
                        )
                    }
                }
                legalized_operations::LegalizedExactIntegerOperator::Add => (
                    SelectedInstructionKind::ExactAddI64 {
                        obligation: *obligation,
                        accepted_fact: *accepted_fact,
                    },
                    constraints.keys.add_i64,
                ),
                legalized_operations::LegalizedExactIntegerOperator::Subtract => (
                    SelectedInstructionKind::ExactSubtractI64 {
                        obligation: *obligation,
                        accepted_fact: *accepted_fact,
                    },
                    constraints.keys.subtract_i64,
                ),
                legalized_operations::LegalizedExactIntegerOperator::Multiply => (
                    SelectedInstructionKind::ExactMultiplyI64 {
                        obligation: *obligation,
                        accepted_fact: *accepted_fact,
                    },
                    constraints.keys.multiply_i64,
                ),
            };
            let output = builder.register(result.value, result.definition_site, scalar_type)?;
            let [left_register, right_register] = binary_operands(
                builder,
                key,
                (*left, left_register),
                (*right, right_register),
            )?;
            let mut operands = vec![left_register, right_register, output];
            if divide_operator {
                let scratch = if unsigned_divide
                    && *operator == legalized_operations::LegalizedExactIntegerOperator::Divide
                {
                    BinaryScratch::ZeroHighHalf
                } else {
                    BinaryScratch::Signed
                };
                scratch.on_x86(builder).append(builder, &mut operands)?;
            }
            builder.emit_integer(
                kind,
                key,
                &operands,
                obligated_binary_provenance(operation, *left, *right, result.value, *obligation),
            )?;
            if divide_operator && environment.target().architecture == target::Architecture::X86_64
            {
                builder.copy(output, result.value, result.definition_site, scalar_type)?
            } else {
                output
            }
        }
        _ => return Err(invalid()),
    })
}

fn power_of_two_remainder(
    builder: &mut Builder<'_>,
    operation: &legalized_operations::LegalizedScalarInstruction,
    result: legalized_operations::LegalizedValueDefinition,
    left: semantic_vocabulary::ValueId,
    left_register: VirtualRegisterId,
    right: semantic_vocabulary::ValueId,
    obligation: semantic_vocabulary::ObligationId,
) -> Result<Option<VirtualRegisterId>, SelectedInstructionError> {
    if !matches!(result.scalar_type, semantic_vocabulary::ClosedScalarType::Integer(integer)
        if integer.sign() == IntegerSign::Unsigned && integer.carrier() == semantic_vocabulary::IntegerCarrier::Fixed)
    {
        return Ok(None);
    }
    let Ok(slot) = builder
        .remainder_masks
        .binary_search_by_key(&right, |(value, _)| *value)
    else {
        return Ok(None);
    };
    let mask = builder.remainder_masks[slot].1;
    let mask_register = instruction_scratch(builder, 0, IntegerSign::Unsigned)?;
    let provenance = obligated_binary_provenance(operation, left, right, result.value, obligation);
    builder.emit_materialize_i64(
        IntegerValue::Unsigned(u128::from(mask)),
        mask_register,
        provenance.clone(),
    )?;
    let output = builder.register(result.value, result.definition_site, result.scalar_type)?;
    builder.emit_integer(
        SelectedInstructionKind::BitwiseAndI64,
        builder.constraints.keys.subtract_i64,
        &[left_register, mask_register, output],
        provenance,
    )?;
    Ok(Some(output))
}

fn binary_operands(
    builder: &mut Builder<'_>,
    key: RegisterConstraintKey,
    left: (semantic_vocabulary::ValueId, VirtualRegisterId),
    right: (semantic_vocabulary::ValueId, VirtualRegisterId),
) -> Result<[VirtualRegisterId; 2], SelectedInstructionError> {
    let row = super::super::row(builder.catalog, key)?;
    let inputs = row
        .operands
        .get(..2)
        .ok_or_else(SelectedInstructionError::custody)?;
    if inputs
        .iter()
        .any(|operand| operand.access != register_model::RegisterOperandAccess::Use)
    {
        return Err(SelectedInstructionError::custody());
    }
    let pinned = [
        inputs[0].fixed_view.is_some(),
        inputs[1].fixed_view.is_some(),
    ];
    let distinct = row.operands.iter().any(|operand| operand.early_clobber);
    let mut registers = [left.1, right.1];
    for (index, (value, register)) in [left, right].into_iter().enumerate() {
        if pinned[index] || index == 1 && distinct && registers[0] == registers[1] {
            let (_, _, site, scalar_type) = builder
                .resolve(value)
                .ok_or_else(SelectedInstructionError::custody)?;
            registers[index] = builder.copy(register, value, site, scalar_type)?;
        }
    }
    Ok(registers)
}

fn obligated_binary_provenance(
    operation: &legalized_operations::LegalizedScalarInstruction,
    left: semantic_vocabulary::ValueId,
    right: semantic_vocabulary::ValueId,
    result: semantic_vocabulary::ValueId,
    obligation: semantic_vocabulary::ObligationId,
) -> SelectedInstructionProvenance {
    SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            operations: vec![operation.operation],
            values: vec![left, right, result],
            obligations: vec![obligation],
            work: operation.work.clone(),
            ..Default::default()
        },
    )
}

fn carries_trapping(
    scalar_type: semantic_vocabulary::ClosedScalarType,
    carrier: SaturatingCarrier,
) -> bool {
    let Some(integer) = fixed_integer_word(scalar_type) else {
        return false;
    };
    let expected = SaturatingCarrier::from_integer(integer.as_checking()).unwrap_or(
        if integer.sign() == IntegerSign::Signed {
            SaturatingCarrier::I64
        } else {
            SaturatingCarrier::U64
        },
    );
    expected == carrier
}

#[allow(clippy::too_many_arguments)]
fn select_partial_trapping_binary(
    builder: &mut Builder<'_>,
    keys: &SelectedConstraintKeys,
    result: legalized_operations::LegalizedValueDefinition,
    integer: semantic_vocabulary::ClosedIntegerType,
    form: TrappingForm,
    left: (semantic_vocabulary::ValueId, VirtualRegisterId),
    right: (semantic_vocabulary::ValueId, VirtualRegisterId),
    provenance: SelectedInstructionProvenance,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let physical_type = semantic_vocabulary::ClosedScalarType::Integer(
        semantic_vocabulary::ClosedIntegerType::new(form.carrier.sign(), 64)
            .map_err(|_| SelectedInstructionError::custody())?,
    );
    if matches!(
        form.operation,
        TrappingOperation::ShiftLeft | TrappingOperation::ShiftRight
    ) {
        emit_partial_trapping_shift_count_check(
            builder,
            keys,
            integer.bits(),
            right.1,
            provenance.clone(),
        )?;
    }
    if form.operation == TrappingOperation::Remainder && integer.sign() == IntegerSign::Signed {
        // Signed partial-width `MIN % -1` traps just like `MIN / -1`, even though
        // the 64-bit remainder is 0. Checking the 64-bit quotient against the
        // partial-width signed range traps on `right == 0` and `MIN / -1`.
        let div_form = TrappingForm {
            operation: TrappingOperation::Divide,
            carrier: SaturatingCarrier::I64,
        };
        let div_constraint = trapping_constraint(div_form, keys)?;
        let [div_left, div_right] = binary_operands(builder, div_constraint, left, right)?;
        let div_raw = builder.register(result.value, result.definition_site, physical_type)?;
        let div_scratch = instruction_scratch(builder, 3, IntegerSign::Unsigned)?;
        builder.emit_integer(
            SelectedInstructionKind::TrappingInteger { form: div_form },
            div_constraint,
            &[div_left, div_right, div_raw, div_scratch],
            provenance.clone(),
        )?;
        let div_unpinned =
            builder.copy(div_raw, result.value, result.definition_site, physical_type)?;
        emit_partial_trapping_range_check(
            builder,
            keys,
            integer,
            div_unpinned,
            provenance.clone(),
        )?;
    }
    let constraint = trapping_constraint(form, keys)?;
    let [left_register, right_register] = binary_operands(builder, constraint, left, right)?;
    let raw = builder.register(result.value, result.definition_site, physical_type)?;
    let scratch = instruction_scratch(builder, 3, IntegerSign::Unsigned)?;
    builder.emit_integer(
        SelectedInstructionKind::TrappingInteger { form },
        constraint,
        &[left_register, right_register, raw, scratch],
        provenance.clone(),
    )?;
    let raw = builder.copy(raw, result.value, result.definition_site, physical_type)?;
    let needs_range_check = matches!(
        (integer.sign(), form.operation),
        (
            IntegerSign::Unsigned,
            TrappingOperation::Add | TrappingOperation::Multiply | TrappingOperation::ShiftLeft,
        ) | (
            IntegerSign::Signed,
            TrappingOperation::Add
                | TrappingOperation::Subtract
                | TrappingOperation::Multiply
                | TrappingOperation::Divide
                | TrappingOperation::ShiftLeft,
        )
    );
    if needs_range_check {
        emit_partial_trapping_range_check(builder, keys, integer, raw, provenance)?;
    }
    builder.copy(
        raw,
        result.value,
        result.definition_site,
        result.scalar_type,
    )
}

fn select_partial_trapping_convert(
    builder: &mut Builder<'_>,
    keys: &SelectedConstraintKeys,
    result: legalized_operations::LegalizedValueDefinition,
    integer: semantic_vocabulary::ClosedIntegerType,
    form: TrappingForm,
    input: VirtualRegisterId,
    provenance: SelectedInstructionProvenance,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let physical_type = semantic_vocabulary::ClosedScalarType::Integer(
        semantic_vocabulary::ClosedIntegerType::new(form.carrier.sign(), 64)
            .map_err(|_| SelectedInstructionError::custody())?,
    );
    let raw = builder.register(result.value, result.definition_site, physical_type)?;
    let scratch = instruction_scratch(builder, 2, IntegerSign::Unsigned)?;
    builder.emit_integer(
        SelectedInstructionKind::TrappingInteger { form },
        trapping_constraint(form, keys)?,
        &[input, raw, scratch],
        provenance.clone(),
    )?;
    let raw = builder.copy(raw, result.value, result.definition_site, physical_type)?;
    emit_partial_trapping_range_check(builder, keys, integer, raw, provenance)?;
    builder.copy(
        raw,
        result.value,
        result.definition_site,
        result.scalar_type,
    )
}

fn emit_partial_trapping_shift_count_check(
    builder: &mut Builder<'_>,
    keys: &SelectedConstraintKeys,
    bits: u16,
    count_register: VirtualRegisterId,
    provenance: SelectedInstructionProvenance,
) -> Result<(), SelectedInstructionError> {
    // Shift counts <= 64 bits are zero- or sign-extended to 64 bits, so adding
    // `u64::MAX - (bits - 1)` overflows u64 iff `count < 0` or `count >= bits`.
    let count_bias = u64::MAX - u64::from(bits - 1);
    let bias_register = instruction_scratch(builder, 0, IntegerSign::Unsigned)?;
    builder.emit_materialize_i64(
        IntegerValue::Unsigned(u128::from(count_bias)),
        bias_register,
        provenance.clone(),
    )?;
    let check_form = TrappingForm {
        operation: TrappingOperation::Add,
        carrier: SaturatingCarrier::U64,
    };
    let check_output = instruction_scratch(builder, 2, IntegerSign::Unsigned)?;
    let check_scratch = instruction_scratch(builder, 3, IntegerSign::Unsigned)?;
    builder.emit_integer(
        SelectedInstructionKind::TrappingInteger { form: check_form },
        trapping_constraint(check_form, keys)?,
        &[count_register, bias_register, check_output, check_scratch],
        provenance,
    )
}

fn emit_partial_trapping_range_check(
    builder: &mut Builder<'_>,
    keys: &SelectedConstraintKeys,
    integer: semantic_vocabulary::ClosedIntegerType,
    raw: VirtualRegisterId,
    provenance: SelectedInstructionProvenance,
) -> Result<(), SelectedInstructionError> {
    let bits = integer.bits();
    if integer.sign() == IntegerSign::Unsigned {
        // `raw + (u64::MAX << bits)` overflows u64 iff `raw > (1 << bits) - 1`.
        let upper_bias = u64::MAX << bits;
        let bias_register = instruction_scratch(builder, 0, IntegerSign::Unsigned)?;
        builder.emit_materialize_i64(
            IntegerValue::Unsigned(u128::from(upper_bias)),
            bias_register,
            provenance.clone(),
        )?;
        let check_form = TrappingForm {
            operation: TrappingOperation::Add,
            carrier: SaturatingCarrier::U64,
        };
        let check_output = instruction_scratch(builder, 2, IntegerSign::Unsigned)?;
        let check_scratch = instruction_scratch(builder, 3, IntegerSign::Unsigned)?;
        builder.emit_integer(
            SelectedInstructionKind::TrappingInteger { form: check_form },
            trapping_constraint(check_form, keys)?,
            &[raw, bias_register, check_output, check_scratch],
            provenance,
        )
    } else {
        // For signed `i<W>` (`1 <= W <= 63`), `bias = i64::MAX - ((1 << (W - 1)) - 1)`.
        // `raw + bias` overflows i64 iff `raw > max(i<W>)`, and `raw - bias`
        // overflows i64 iff `raw < min(i<W>)`.
        let max_signed = (1_i64 << (bits - 1)) - 1;
        let signed_bias = (i64::MAX - max_signed) as u64;
        let bias_register = instruction_scratch(builder, 0, IntegerSign::Signed)?;
        builder.emit_materialize_i64(
            IntegerValue::Unsigned(u128::from(signed_bias)),
            bias_register,
            provenance.clone(),
        )?;
        let add_form = TrappingForm {
            operation: TrappingOperation::Add,
            carrier: SaturatingCarrier::I64,
        };
        let add_output = instruction_scratch(builder, 2, IntegerSign::Signed)?;
        let add_scratch = instruction_scratch(builder, 3, IntegerSign::Unsigned)?;
        builder.emit_integer(
            SelectedInstructionKind::TrappingInteger { form: add_form },
            trapping_constraint(add_form, keys)?,
            &[raw, bias_register, add_output, add_scratch],
            provenance.clone(),
        )?;
        let sub_form = TrappingForm {
            operation: TrappingOperation::Subtract,
            carrier: SaturatingCarrier::I64,
        };
        let sub_output = instruction_scratch(builder, 2, IntegerSign::Signed)?;
        let sub_scratch = instruction_scratch(builder, 3, IntegerSign::Unsigned)?;
        builder.emit_integer(
            SelectedInstructionKind::TrappingInteger { form: sub_form },
            trapping_constraint(sub_form, keys)?,
            &[raw, bias_register, sub_output, sub_scratch],
            provenance,
        )
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum BinaryScratch {
    None,
    Signed,
    ZeroHighHalf,
}

impl BinaryScratch {
    pub(crate) fn on_x86(self, builder: &Builder<'_>) -> Self {
        if builder.environment.target().architecture == target::Architecture::X86_64 {
            self
        } else {
            Self::None
        }
    }

    pub(crate) fn append(
        self,
        builder: &mut Builder<'_>,
        operands: &mut Vec<VirtualRegisterId>,
    ) -> Result<(), SelectedInstructionError> {
        let register = match self {
            Self::None => return Ok(()),
            Self::Signed => instruction_scratch(builder, 3, IntegerSign::Signed)?,
            Self::ZeroHighHalf => {
                let high = instruction_scratch(builder, 0, IntegerSign::Unsigned)?;
                builder.emit_materialize_i64(
                    IntegerValue::Unsigned(0),
                    high,
                    Default::default(),
                )?;
                high
            }
        };
        operands.push(register);
        Ok(())
    }
}

fn saturating_add_or_subtract_selection(
    adds: bool,
    carrier: SaturatingCarrier,
    keys: &SelectedConstraintKeys,
) -> (
    SelectedInstructionKind,
    RegisterConstraintKey,
    BinaryScratch,
) {
    if adds {
        let kind = SelectedInstructionKind::SaturatingAdd { carrier };
        if carrier == SaturatingCarrier::U64 {
            (kind, keys.saturating_add_u64, BinaryScratch::None)
        } else {
            (kind, keys.saturating_add_clamped, BinaryScratch::Signed)
        }
    } else {
        let kind = SelectedInstructionKind::SaturatingSubtract { carrier };
        if carrier.is_signed() {
            (
                kind,
                keys.saturating_subtract_clamped,
                BinaryScratch::Signed,
            )
        } else {
            (kind, keys.saturating_subtract_unsigned, BinaryScratch::None)
        }
    }
}

fn saturating_division_selection(
    divides: bool,
    carrier: SaturatingCarrier,
    obligation: semantic_vocabulary::ObligationId,
    accepted_fact: optimization_core::AcceptedObligationFactIdentity,
    keys: &SelectedConstraintKeys,
    architecture: target::Architecture,
) -> (
    SelectedInstructionKind,
    RegisterConstraintKey,
    BinaryScratch,
) {
    let x86 = architecture == target::Architecture::X86_64;
    let signed = carrier.is_signed();
    if divides {
        let key = if signed {
            keys.saturating_divide_signed
        } else {
            keys.divide_u64
        };
        let scratch = match (x86, signed) {
            (true, _) => BinaryScratch::ZeroHighHalf,
            (false, true) => BinaryScratch::Signed,
            (false, false) => BinaryScratch::None,
        };
        let kind = SelectedInstructionKind::SaturatingDivide {
            carrier,
            obligation,
            accepted_fact,
        };
        (kind, key, scratch)
    } else {
        let key = if signed {
            keys.remainder_i64
        } else {
            keys.remainder_u64
        };
        let scratch = if x86 {
            BinaryScratch::Signed
        } else {
            BinaryScratch::None
        };
        let kind = SelectedInstructionKind::SaturatingRemainder {
            carrier,
            obligation,
            accepted_fact,
        };
        (kind, key, scratch)
    }
}

fn saturating_multiply_selection(
    carrier: SaturatingCarrier,
    keys: &SelectedConstraintKeys,
) -> RegisterConstraintKey {
    if carrier == SaturatingCarrier::U64 {
        keys.saturating_multiply_u64
    } else {
        keys.saturating_multiply_clamped
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum WrappingDivision {
    DivideSignedNarrow,
    DivideI64,
    DivideU64,
    RemainderI64,
    RemainderU64,
}

impl WrappingDivision {
    fn of(divides: bool, integer: semantic_vocabulary::ClosedIntegerType) -> Self {
        let u64_carrier = integer.sign() == IntegerSign::Unsigned && integer.bits() == 64;
        match (divides, u64_carrier) {
            (true, true) => Self::DivideU64,
            (false, true) => Self::RemainderU64,
            (false, false) => Self::RemainderI64,
            (true, false) if integer.sign() == IntegerSign::Signed && integer.bits() < 64 => {
                Self::DivideSignedNarrow
            }
            (true, false) => Self::DivideI64,
        }
    }

    fn kind_and_key(
        self,
        obligation: semantic_vocabulary::ObligationId,
        accepted_fact: optimization_core::AcceptedObligationFactIdentity,
        keys: &SelectedConstraintKeys,
    ) -> (SelectedInstructionKind, RegisterConstraintKey) {
        match self {
            Self::DivideSignedNarrow | Self::DivideI64 => (
                SelectedInstructionKind::WrappingDivideI64 {
                    obligation,
                    accepted_fact,
                },
                keys.divide_i64,
            ),
            Self::DivideU64 => (
                SelectedInstructionKind::ExactDivideU64 {
                    obligation,
                    accepted_fact,
                },
                keys.divide_u64,
            ),
            Self::RemainderI64 => (
                SelectedInstructionKind::WrappingRemainderI64 {
                    obligation,
                    accepted_fact,
                },
                keys.remainder_i64,
            ),
            Self::RemainderU64 => (
                SelectedInstructionKind::ExactRemainderU64 {
                    obligation,
                    accepted_fact,
                },
                keys.remainder_u64,
            ),
        }
    }
}

fn trapping_right_type(
    form: TrappingForm,
    scalar_type: semantic_vocabulary::ClosedScalarType,
    right_type: semantic_vocabulary::ClosedScalarType,
) -> bool {
    match form.operation {
        TrappingOperation::ShiftLeft | TrappingOperation::ShiftRight => {
            fixed_integer_word(right_type).is_some()
        }
        _ => right_type == scalar_type,
    }
}

fn trapping_constraint(
    form: TrappingForm,
    keys: &SelectedConstraintKeys,
) -> Result<RegisterConstraintKey, SelectedInstructionError> {
    keys.for_semantic(MachineSemanticKind::TrappingInteger(form))
        .ok_or(SelectedInstructionError::custody())
}

#[track_caller]
pub(crate) fn instruction_scratch(
    builder: &mut Builder<'_>,
    operand: u16,
    sign: IntegerSign,
) -> Result<VirtualRegisterId, SelectedInstructionError> {
    let instruction = SelectedInstructionId(super::super::next_index(builder.instructions.len())?);
    super::super::push_scratch(
        &mut builder.registers,
        builder.class,
        sign,
        instruction,
        operand,
    )
    .ok_or_else(SelectedInstructionError::custody)
}
