// Lowers scalar arithmetic, casts, comparisons, and byte/element view
// observations and subslices into `TargetUnitOperation` rows using an
// on-demand view of live scalar definitions.

use super::aggregate_results::established_home;
use super::{KnownUnitInteger, LiveDefinitions, RowSite};
use crate::target_lowering::LoweringError;
use crate::target_lowering::scalar::try_lower_integer_operation;
use crate::target_lowering::scalar::{
    KnownInteger, KnownScalar, byte_views, element_views, equal_boolean, equal_integer,
    order_integer, scalar_parameter_location,
};
use crate::target_lowering::structural_type_lookup::StructuralTypeLookup;
use abstract_operations::{
    AbstractOperation, AbstractParameter, IntegerArithmeticOperator, IntegerOverflowPolicy,
};
use calling_conventions::ValueShape;
use semantic_vocabulary::{IntegerSign, PlaceId, ScalarType, ValueId};
use target_operations::{
    ScalarAbiValue, TargetBooleanExpression, TargetIntegerExpression, TargetScalarExpression,
    TargetUnitOperation, TargetUnitScalarHomeRequirement,
};

pub(crate) fn lower<'a>(
    operation: &'a AbstractOperation,
    site: &mut RowSite<'_, 'a>,
    prepared: &crate::target_lowering::function_signature::PreparedFunctionSignature,
) -> Result<(), LoweringError> {
    let (function, structural_types, live, operations, provenance) = site.parts();
    let allow_scalar_cleanup = live.allow_scalar_cleanup;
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
        AbstractOperation::ElementViewLength { .. } => {
            lower_element_observation(operation, &mut values, &mut provenance.operations)?;
        }
        AbstractOperation::ByteSequenceLength { .. } => {
            lower_byte_observation(operation, &mut values, &mut provenance.operations)?;
        }
        AbstractOperation::ByteSequenceSubslice {
            psi_operation,
            result,
            ..
        } => {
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
        AbstractOperation::ElementViewSubslice {
            psi_operation,
            result,
            ..
        } => {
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
        AbstractOperation::ElementViewRead { result, .. }
            if matches!(result.scalar_type, ScalarType::IeeeFloat(_)) => {}
        AbstractOperation::ElementViewRead { .. } => {
            lower_element_observation(operation, &mut values, &mut provenance.operations)?;
        }
        AbstractOperation::EstablishActivationClaim { .. }
        | AbstractOperation::ReleaseActivationClaim { .. }
        | AbstractOperation::SplitActivationClaim { .. }
        | AbstractOperation::MergeActivationClaim { .. }
        | AbstractOperation::EstablishNativeCodeLayout { .. }
        | AbstractOperation::MachineAddress { .. }
        | AbstractOperation::ActivateTaskRegister { .. }
        | AbstractOperation::ReloadSegmentDescriptors { .. }
        | AbstractOperation::ReadSegmentSelector { .. }
        | AbstractOperation::ReadTaskRegister { .. }
        | AbstractOperation::GlobalDescriptorTable { .. }
        | AbstractOperation::FxState { .. }
        | AbstractOperation::ObserveStorageLocation { .. }
        | AbstractOperation::EstablishScalarArray { .. }
        | AbstractOperation::EstablishStructuralArray { .. }
        | AbstractOperation::EstablishPrimitiveLocal { .. }
        | AbstractOperation::PrimitiveLocalStore { .. }
        | AbstractOperation::PrimitiveScalarRead { .. }
        | AbstractOperation::StructuralCaseMembership { .. }
        | AbstractOperation::ByteSequenceWrite { .. }
        | AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
        | AbstractOperation::ByteSequenceStore { .. }
        | AbstractOperation::StructuralByteSequenceFieldStore { .. }
        | AbstractOperation::StructuralByteViewFieldStore { .. }
        | AbstractOperation::StructuralByteSequenceFieldRead { .. }
        | AbstractOperation::StructuralByteSequenceFieldLength { .. }
        | AbstractOperation::EstablishElementView { .. }
        | AbstractOperation::ElementViewWrite { .. }
        | AbstractOperation::ElementViewFixedArray { .. }
        | AbstractOperation::WriteOnlyPrimitiveStore { .. }
        | AbstractOperation::StructuralScalarFieldStore { .. }
        | AbstractOperation::MoveStructuralField { .. }
        | AbstractOperation::MoveStructuralValue { .. }
        | AbstractOperation::DecomposeStructuralValue { .. }
        | AbstractOperation::TransformContent { .. }
        | AbstractOperation::PackedIntegerUnary { .. }
        | AbstractOperation::PackedIntegerBinary { .. }
        | AbstractOperation::PackedFloatUnary { .. }
        | AbstractOperation::PackedFloatBinary { .. }
        | AbstractOperation::PackedIntegerTernary { .. }
        | AbstractOperation::PackedFloatTernary { .. }
        | AbstractOperation::StructuralLeafCopy { .. }
        | AbstractOperation::StoreStructuralField { .. }
        | AbstractOperation::AtomicEvent { .. }
        | AbstractOperation::EstablishCase { .. }
        | AbstractOperation::EstablishByteSequenceConcatenation { .. }
        | AbstractOperation::EstablishByteSequenceLiteral { .. }
        | AbstractOperation::EstablishTrivialAffineLocal { .. }
        | AbstractOperation::EstablishZeroedStructural { .. }
        | AbstractOperation::EstablishStructuralLocal { .. }
        | AbstractOperation::EstablishRecord { .. }
        | AbstractOperation::CallStructural { .. }
        | AbstractOperation::SelectMachine { .. }
        | AbstractOperation::BoundaryCall { .. }
        | AbstractOperation::PortWrite { .. }
        | AbstractOperation::RegisterAccess { .. }
        | AbstractOperation::IntegerConstant { .. }
        | AbstractOperation::WideIntegerConstant { .. }
        | AbstractOperation::IeeeFloatConstant { .. }
        | AbstractOperation::FloatResultPolicy { .. }
        | AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
        | AbstractOperation::IeeeFloatCompare { .. }
        | AbstractOperation::BooleanConstant { .. }
        | AbstractOperation::StructuralScalarFieldRead { .. }
        | AbstractOperation::BooleanNot { .. }
        | AbstractOperation::BooleanEqual { .. }
        | AbstractOperation::IntegerEqual { .. }
        | AbstractOperation::IntegerLessThan { .. }
        | AbstractOperation::IntegerLessOrEqual { .. }
        | AbstractOperation::IntegerBitwiseNot { .. }
        | AbstractOperation::IntegerBitOp { .. }
        | AbstractOperation::IntegerWiden { .. }
        | AbstractOperation::IntegerExactCast { .. }
        | AbstractOperation::ScalarRepresentationView { .. }
        | AbstractOperation::ScalarSelect { .. }
        | AbstractOperation::ScalarClassify { .. }
        | AbstractOperation::ScalarDeclassify { .. }
        | AbstractOperation::IntegerBitwiseAnd { .. }
        | AbstractOperation::IntegerBitwiseOr { .. }
        | AbstractOperation::IntegerBitwiseXor { .. }
        | AbstractOperation::IntegerShift { .. }
        | AbstractOperation::IntegerArithmetic { .. }
        | AbstractOperation::TrappingInteger { .. }
        | AbstractOperation::Jump { .. }
        | AbstractOperation::Conditional { .. }
        | AbstractOperation::StructuralCase { .. }
        | AbstractOperation::Return { .. }
        | AbstractOperation::ReturnUnit { .. }
        | AbstractOperation::ReturnStructural { .. }
        | AbstractOperation::EstablishAccessReference { .. }
        | AbstractOperation::BorrowAt { .. }
        | AbstractOperation::UpgradeMutability { .. }
        | AbstractOperation::EstablishReference { .. }
        | AbstractOperation::ReleaseReference { .. }
        | AbstractOperation::EliminateEmpty { .. }
        | AbstractOperation::InvokeNoNormal { .. }
        | AbstractOperation::ExternalCompletion { .. }
        | AbstractOperation::Crash { .. }
        | AbstractOperation::PrivilegeExit { .. } => {}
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
                allow_scalar_cleanup,
            )?;
            provenance.operations.push(*psi_operation);
            (
                *psi_operation,
                *result,
                ScalarType::Integer(*scalar_type),
                TargetScalarExpression::Integer {
                    scalar_type: *scalar_type,
                    expression: known.into_expression(*result)?,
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
        | AbstractOperation::IntegerBitOp {
            psi_operation,
            result,
            ..
        }
        | AbstractOperation::IntegerShift {
            psi_operation,
            result,
            ..
        } => {
            if !try_lower_integer_operation(
                operation,
                &mut values,
                &mut provenance.operations,
                allow_scalar_cleanup,
            )? {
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
            let operand_value = match values.get(operand) {
                Some(KnownScalar::Integer { scalar_type, value })
                    if scalar_type == *source_type
                        && source_type.can_exact_cast_to(*target_type) =>
                {
                    value
                }
                Some(_) => {
                    return Err(LoweringError::IntegerOperandTypeMismatch {
                        operation: crate::target_lowering::IntegerOperandMismatchKind::ExactCast,
                        value: *result,
                    });
                }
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
                        operand: operand_value.into_operand(*operand)?,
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
            {
                Some(KnownScalar::Integer {
                    scalar_type,
                    value: known,
                }) if scalar_type == expected => known.into_operand(value),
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
        }
        | AbstractOperation::ElementViewLength {
            psi_operation,
            result,
            source,
        } => {
            let expression =
                removed_scalar_expression(&mut values, function.machine, result.value)?;
            live.lengths.insert(result.value, source.clone());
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
            result_type,
            left,
            right,
        } => {
            let operand = |value| {
                let known = values
                    .get(&value)
                    .ok_or(LoweringError::UnknownValue(value))?;
                let TargetScalarExpression::Boolean(expression) = known.into_expression(value)?
                else {
                    return Err(LoweringError::ValueTypeMismatch(value));
                };
                let width = match super::scalar_sources::source(value, function, live)?
                    .scalar_type()
                {
                    ScalarType::UnsizedBoolean => None,
                    ScalarType::BooleanBits(width) => Some(width),
                    ScalarType::Integer(_) | ScalarType::IeeeFloat(_) | ScalarType::Callable(_) => {
                        return Err(LoweringError::ValueTypeMismatch(value));
                    }
                };
                Ok((value, width, KnownScalar::BooleanRuntime(expression)))
            };
            let known = equal_boolean(
                operand(*left)?,
                operand(*right)?,
                *psi_operation,
                *result,
                allow_scalar_cleanup,
            )?;
            provenance.operations.push(*psi_operation);
            (
                *psi_operation,
                *result,
                *result_type,
                known.into_expression(*result)?,
            )
        }
        AbstractOperation::BooleanNot {
            psi_operation,
            result,
            result_type,
            operand,
        } => {
            let known_operand = values
                .get(operand)
                .ok_or(LoweringError::UnknownValue(*operand))?;
            let TargetScalarExpression::Boolean(operand_expression) =
                known_operand.into_expression(*operand)?
            else {
                return Err(LoweringError::ValueTypeMismatch(*result));
            };
            let operand = operand_expression
                .as_operand()
                .ok_or(LoweringError::ValueTypeMismatch(*result))?;
            provenance.operations.push(*psi_operation);
            (
                *psi_operation,
                *result,
                *result_type,
                TargetScalarExpression::Boolean(TargetBooleanExpression::Not {
                    psi_operation: *psi_operation,
                    operand,
                }),
            )
        }
        abstract_operations::integer_equal_less_pair_pattern!(
            psi_operation,
            result,
            result_type,
            left,
            right,
            ..
        )
        | AbstractOperation::IntegerLessOrEqual {
            psi_operation,
            result,
            result_type,
            left,
            right,
        } => {
            let left_value = values.get(left).ok_or(LoweringError::UnknownValue(*left))?;
            let right_value = values
                .get(right)
                .ok_or(LoweringError::UnknownValue(*right))?;
            let known = if matches!(operation, AbstractOperation::IntegerEqual { .. }) {
                equal_integer(
                    *left,
                    left_value,
                    *right,
                    right_value,
                    *psi_operation,
                    *result,
                    allow_scalar_cleanup,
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
                    allow_scalar_cleanup,
                )?
            };
            provenance.operations.push(*psi_operation);
            (
                *psi_operation,
                *result,
                *result_type,
                known.into_expression(*result)?,
            )
        }
        abstract_operations::AbstractOperation::EstablishActivationClaim { .. }
        | abstract_operations::AbstractOperation::ReleaseActivationClaim { .. }
        | abstract_operations::AbstractOperation::SplitActivationClaim { .. }
        | abstract_operations::AbstractOperation::MergeActivationClaim { .. }
        | abstract_operations::AbstractOperation::EstablishNativeCodeLayout { .. }
        | abstract_operations::AbstractOperation::MachineAddress { .. }
        | abstract_operations::AbstractOperation::ActivateTaskRegister { .. }
        | abstract_operations::AbstractOperation::ReloadSegmentDescriptors { .. }
        | abstract_operations::AbstractOperation::ReadSegmentSelector { .. }
        | abstract_operations::AbstractOperation::ReadTaskRegister { .. }
        | abstract_operations::AbstractOperation::GlobalDescriptorTable { .. }
        | abstract_operations::AbstractOperation::FxState { .. }
        | abstract_operations::AbstractOperation::ObserveStorageLocation { .. }
        | abstract_operations::AbstractOperation::EstablishScalarArray { .. }
        | abstract_operations::AbstractOperation::EstablishStructuralArray { .. }
        | abstract_operations::AbstractOperation::EstablishPrimitiveLocal { .. }
        | abstract_operations::AbstractOperation::PrimitiveLocalStore { .. }
        | abstract_operations::AbstractOperation::PrimitiveScalarRead { .. }
        | abstract_operations::AbstractOperation::StructuralCaseMembership { .. }
        | abstract_operations::AbstractOperation::ByteSequenceSubslice { .. }
        | abstract_operations::AbstractOperation::ByteSequenceWrite { .. }
        | abstract_operations::AbstractOperation::StructuralByteSequenceFieldByteStore { .. }
        | abstract_operations::AbstractOperation::ByteSequenceStore { .. }
        | abstract_operations::AbstractOperation::StructuralByteSequenceFieldStore { .. }
        | abstract_operations::AbstractOperation::StructuralByteViewFieldStore { .. }
        | abstract_operations::AbstractOperation::StructuralByteSequenceFieldRead { .. }
        | abstract_operations::AbstractOperation::StructuralByteSequenceFieldLength { .. }
        | abstract_operations::AbstractOperation::EstablishElementView { .. }
        | abstract_operations::AbstractOperation::ElementViewWrite { .. }
        | abstract_operations::AbstractOperation::ElementViewSubslice { .. }
        | abstract_operations::AbstractOperation::ElementViewFixedArray { .. }
        | abstract_operations::AbstractOperation::WriteOnlyPrimitiveStore { .. }
        | abstract_operations::AbstractOperation::StructuralScalarFieldStore { .. }
        | abstract_operations::AbstractOperation::MoveStructuralField { .. }
        | abstract_operations::AbstractOperation::MoveStructuralValue { .. }
        | abstract_operations::AbstractOperation::DecomposeStructuralValue { .. }
        | abstract_operations::AbstractOperation::TransformContent { .. }
        | abstract_operations::AbstractOperation::PackedIntegerUnary { .. }
        | abstract_operations::AbstractOperation::PackedIntegerBinary { .. }
        | abstract_operations::AbstractOperation::PackedFloatUnary { .. }
        | abstract_operations::AbstractOperation::PackedFloatBinary { .. }
        | abstract_operations::AbstractOperation::PackedIntegerTernary { .. }
        | abstract_operations::AbstractOperation::PackedFloatTernary { .. }
        | abstract_operations::AbstractOperation::StructuralLeafCopy { .. }
        | abstract_operations::AbstractOperation::StoreStructuralField { .. }
        | abstract_operations::AbstractOperation::AtomicEvent { .. }
        | abstract_operations::AbstractOperation::EstablishCase { .. }
        | abstract_operations::AbstractOperation::EstablishByteSequenceConcatenation { .. }
        | abstract_operations::AbstractOperation::EstablishByteSequenceLiteral { .. }
        | abstract_operations::AbstractOperation::EstablishTrivialAffineLocal { .. }
        | abstract_operations::AbstractOperation::EstablishZeroedStructural { .. }
        | abstract_operations::AbstractOperation::EstablishStructuralLocal { .. }
        | abstract_operations::AbstractOperation::EstablishRecord { .. }
        | abstract_operations::AbstractOperation::CallStructural { .. }
        | abstract_operations::AbstractOperation::SelectMachine { .. }
        | abstract_operations::AbstractOperation::BoundaryCall { .. }
        | abstract_operations::AbstractOperation::PortWrite { .. }
        | abstract_operations::AbstractOperation::RegisterAccess { .. }
        | abstract_operations::AbstractOperation::IntegerConstant { .. }
        | abstract_operations::AbstractOperation::WideIntegerConstant { .. }
        | abstract_operations::AbstractOperation::IeeeFloatConstant { .. }
        | abstract_operations::AbstractOperation::FloatResultPolicy { .. }
        | abstract_operations::AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
        | abstract_operations::AbstractOperation::IeeeFloatCompare { .. }
        | abstract_operations::AbstractOperation::BooleanConstant { .. }
        | abstract_operations::AbstractOperation::StructuralScalarFieldRead { .. }
        | abstract_operations::AbstractOperation::IntegerWiden { .. }
        | abstract_operations::AbstractOperation::ScalarRepresentationView { .. }
        | abstract_operations::AbstractOperation::ScalarSelect { .. }
        | abstract_operations::AbstractOperation::ScalarClassify { .. }
        | abstract_operations::AbstractOperation::ScalarDeclassify { .. }
        | abstract_operations::AbstractOperation::Jump { .. }
        | abstract_operations::AbstractOperation::Conditional { .. }
        | abstract_operations::AbstractOperation::StructuralCase { .. }
        | abstract_operations::AbstractOperation::Return { .. }
        | abstract_operations::AbstractOperation::ReturnUnit { .. }
        | abstract_operations::AbstractOperation::ReturnStructural { .. }
        | abstract_operations::AbstractOperation::EstablishAccessReference { .. }
        | abstract_operations::AbstractOperation::BorrowAt { .. }
        | abstract_operations::AbstractOperation::UpgradeMutability { .. }
        | abstract_operations::AbstractOperation::EstablishReference { .. }
        | abstract_operations::AbstractOperation::ReleaseReference { .. }
        | abstract_operations::AbstractOperation::EliminateEmpty { .. }
        | abstract_operations::AbstractOperation::InvokeNoNormal { .. }
        | abstract_operations::AbstractOperation::ExternalCompletion { .. }
        | abstract_operations::AbstractOperation::Crash { .. }
        | abstract_operations::AbstractOperation::PrivilegeExit { .. } => {
            return Err(LoweringError::unsupported_control_flow(function.machine));
        }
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
        ScalarType::Callable(_)
        | ScalarType::IeeeFloat(_)
        | ScalarType::UnsizedBoolean
        | ScalarType::BooleanBits(_) => {
            live.scalar_homes.insert(result, home);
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

/// On-demand view of live scalar definitions for one operation, avoiding
/// cloning every live integer and boolean into a fresh dense map on each op.
pub(crate) struct ScalarValues<'a> {
    live: &'a LiveDefinitions<'a>,
    parameters: &'a [ScalarAbiValue],
    types: &'a StructuralTypeLookup<'a>,
    inserted: Option<(ValueId, KnownScalar)>, // Fast single-entry slot for the common one-result-per-op case.
    overflow: Vec<(ValueId, KnownScalar)>, // Kept strictly sorted by `ValueId` for binary search when an op inserts more than one value.
}

impl std::fmt::Debug for ScalarValues<'_> {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("ScalarValues")
            .field("integers", &self.live.integers.len())
            .field("booleans", &self.live.booleans.len())
            .field("scalar_homes", &self.live.scalar_homes.len())
            .field(
                "scalar_block_parameters",
                &self.live.scalar_block_parameters.len(),
            )
            .field("inserted", &self.inserted)
            .finish()
    }
}

impl<'a> ScalarValues<'a> {
    pub(crate) fn new(
        live: &'a LiveDefinitions<'a>,
        parameters: &'a [ScalarAbiValue],
        types: &'a StructuralTypeLookup<'a>,
    ) -> Self {
        Self {
            live,
            parameters,
            types,
            inserted: None,
            overflow: Vec::new(),
        }
    }

    pub(crate) fn get(&self, value: &ValueId) -> Option<KnownScalar> {
        if let Some((inserted_id, inserted_value)) = &self.inserted
            && inserted_id == value
        {
            return Some(inserted_value.clone());
        }
        if !self.overflow.is_empty()
            && let Some(inserted_value) = find_sorted_overflow(&self.overflow, value)
        {
            return Some(inserted_value.clone());
        }
        if let Some(parameter) = self.live.scalar_block_parameters.get(value)
            && parameter.scalar_type.is_boolean()
            && parameter.value == *value
        {
            return Some(KnownScalar::BooleanRuntime(
                TargetBooleanExpression::BlockParameter(*parameter),
            ));
        }
        if let Some(home) = self.live.scalar_homes.get(value)
            && home.scalar_type.is_boolean()
        {
            return Some(KnownScalar::BooleanRuntime(
                TargetBooleanExpression::ScalarHome(*home),
            ));
        }
        if let Some((_, immediate, _)) = self.live.booleans.get(value) {
            return Some(KnownScalar::Boolean(*immediate));
        }
        if let Some(known) = self.live.integers.get(value) {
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
                    let parameter_index = usize::try_from(parameter_index).ok()?;
                    let parameter = self.parameters.get(parameter_index)?;
                    if parameter.value != *value
                        || parameter.scalar_type != ScalarType::Integer(scalar_type)
                    {
                        return None;
                    }
                    let location = scalar_parameter_location(
                        &AbstractParameter {
                            value: *value,
                            scalar_type: parameter.scalar_type,
                        },
                        &parameter.placement,
                        self.types,
                    )
                    .ok()?;
                    TargetIntegerExpression::Parameter {
                        source_value: *value,
                        parameter_index,
                        location,
                    }
                }
                KnownUnitInteger::Immediate { value: literal, .. } => {
                    TargetIntegerExpression::Immediate {
                        source_value: *value,
                        value: literal,
                    }
                }
                KnownUnitInteger::Home(home) => TargetIntegerExpression::ScalarHome(home),
            };
            return Some(KnownScalar::Integer {
                scalar_type,
                value: KnownInteger::Runtime(expression),
            });
        }
        for (parameter_index, parameter) in self.parameters.iter().enumerate() {
            if parameter.value == *value && parameter.scalar_type.is_boolean() {
                let location = scalar_parameter_location(
                    &AbstractParameter {
                        value: parameter.value,
                        scalar_type: parameter.scalar_type,
                    },
                    &parameter.placement,
                    self.types,
                )
                .ok()?;
                return Some(KnownScalar::BooleanRuntime(
                    TargetBooleanExpression::Parameter {
                        source_value: parameter.value,
                        parameter_index,
                        location,
                    },
                ));
            }
        }
        None
    }

    pub(crate) fn insert(&mut self, id: ValueId, value: KnownScalar) -> Option<KnownScalar> {
        if let Some(existing) = self.get(&id) {
            return Some(existing);
        }
        if self.inserted.is_none() {
            self.inserted = Some((id, value));
        } else {
            insert_sorted_overflow(&mut self.overflow, id, value);
        }
        None
    }

    pub(crate) fn remove(&mut self, id: &ValueId) -> Option<KnownScalar> {
        if self
            .inserted
            .as_ref()
            .is_some_and(|(inserted_id, _)| inserted_id == id)
        {
            return self.inserted.take().map(|(_, value)| value);
        }
        remove_sorted_overflow(&mut self.overflow, id)
    }
}

fn find_sorted_overflow<'a>(
    overflow: &'a [(ValueId, KnownScalar)],
    value: &ValueId,
) -> Option<&'a KnownScalar> {
    let entry_index = overflow.binary_search_by_key(value, |(id, _)| *id).ok()?;
    Some(&overflow[entry_index].1)
}

fn insert_sorted_overflow(
    overflow: &mut Vec<(ValueId, KnownScalar)>,
    id: ValueId,
    value: KnownScalar,
) {
    if overflow.last().is_none_or(|(last_id, _)| *last_id < id) {
        overflow.push((id, value));
    } else {
        let insert_index = overflow.partition_point(|(existing_id, _)| *existing_id < id);
        overflow.insert(insert_index, (id, value));
    }
}

fn remove_sorted_overflow(
    overflow: &mut Vec<(ValueId, KnownScalar)>,
    id: &ValueId,
) -> Option<KnownScalar> {
    let entry_index = overflow
        .binary_search_by_key(id, |(inserted_id, _)| *inserted_id)
        .ok()?;
    Some(overflow.remove(entry_index).1)
}

pub(crate) fn scalar_values<'a>(
    live: &'a LiveDefinitions<'a>,
    parameters: &'a [ScalarAbiValue],
    types: &'a StructuralTypeLookup<'a>,
) -> Result<ScalarValues<'a>, LoweringError> {
    Ok(ScalarValues::new(live, parameters, types))
}

pub(crate) fn bounded_owner_storage(
    function: &optimization_unit::PsiOptimizationFunction,
    structural_types: &StructuralTypeLookup<'_>,
    live: &LiveDefinitions<'_>,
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
    function: &optimization_unit::PsiOptimizationFunction,
    structural_types: &StructuralTypeLookup<'_>,
    prepared: &crate::target_lowering::function_signature::PreparedFunctionSignature,
    live: &LiveDefinitions<'_>,
    operand: &terminal_psi::control_flow::ByteSequenceOperand,
) -> Result<(), LoweringError> {
    match operand {
        terminal_psi::control_flow::ByteSequenceOperand::Whole { .. } => {}
        terminal_psi::control_flow::ByteSequenceOperand::Field {
            source,
            field,
            length,
        } => {
            if source.access != terminal_psi::StructuralAccess::SharedBorrow {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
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
            if authority.access == terminal_psi::StructuralAccess::WriteOnlyBorrow {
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
                || !live.byte_field_lengths.get(length).is_some_and(
                    |(measured, path, measured_field)| {
                        *measured == source.place
                            && *path == source.path.as_slice()
                            && measured_field == field
                    },
                )
            {
                return Err(LoweringError::unsupported_control_flow(function.machine));
            }
        }
    }
    Ok(())
}

fn removed_scalar_expression(
    values: &mut ScalarValues<'_>,
    machine: semantic_vocabulary::MachineId,
    result_value: ValueId,
) -> Result<TargetScalarExpression, LoweringError> {
    values
        .remove(&result_value)
        .ok_or_else(|| LoweringError::unsupported_control_flow(machine))?
        .into_expression(result_value)
}

fn record_view_result<'a>(
    live: &mut LiveDefinitions<'a>,
    machine: semantic_vocabulary::MachineId,
    structural_types: &StructuralTypeLookup<'_>,
    provenance: &mut crate::target_lowering::control_flow::row::ProvenanceBuilder,
    psi_operation: semantic_vocabulary::OperationId,
    result: &'a terminal_psi::StructuralOperationResult,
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sorted_overflow_supports_find_insert_and_remove() {
        let mut overflow = Vec::new();

        let id_5 = ValueId::new(5).unwrap();
        let id_10 = ValueId::new(10).unwrap();
        let id_15 = ValueId::new(15).unwrap();
        let id_20 = ValueId::new(20).unwrap();
        let id_30 = ValueId::new(30).unwrap();

        insert_sorted_overflow(&mut overflow, id_20, KnownScalar::Boolean(true));
        insert_sorted_overflow(&mut overflow, id_30, KnownScalar::Boolean(false));
        insert_sorted_overflow(&mut overflow, id_10, KnownScalar::Boolean(true));
        insert_sorted_overflow(&mut overflow, id_15, KnownScalar::Boolean(false));
        insert_sorted_overflow(&mut overflow, id_5, KnownScalar::Boolean(true));

        assert!(overflow.windows(2).all(|pair| pair[0].0 < pair[1].0));
        assert!(matches!(
            find_sorted_overflow(&overflow, &id_5),
            Some(KnownScalar::Boolean(true))
        ));
        assert!(matches!(
            find_sorted_overflow(&overflow, &id_15),
            Some(KnownScalar::Boolean(false))
        ));
        assert!(matches!(
            find_sorted_overflow(&overflow, &id_30),
            Some(KnownScalar::Boolean(false))
        ));

        assert!(matches!(
            remove_sorted_overflow(&mut overflow, &id_15),
            Some(KnownScalar::Boolean(false))
        ));
        assert!(find_sorted_overflow(&overflow, &id_15).is_none());
        assert!(matches!(
            remove_sorted_overflow(&mut overflow, &id_5),
            Some(KnownScalar::Boolean(true))
        ));
        assert!(remove_sorted_overflow(&mut overflow, &id_5).is_none());
        assert!(matches!(
            find_sorted_overflow(&overflow, &id_10),
            Some(KnownScalar::Boolean(true))
        ));
        assert!(matches!(
            find_sorted_overflow(&overflow, &id_20),
            Some(KnownScalar::Boolean(true))
        ));
        assert!(matches!(
            find_sorted_overflow(&overflow, &id_30),
            Some(KnownScalar::Boolean(false))
        ));
    }

    #[test]
    fn scalar_cleanup_gates_integer_immediate_folding() {
        use abstract_operations::{
            IntegerArithmetic, IntegerArithmeticOperator, IntegerOverflowPolicy,
            IntegerShiftDirection, IntegerShiftPolicy,
        };
        use semantic_vocabulary::{
            BlockId, IntegerType, IntegerValue, OperationId, ScalarBitOperation,
        };

        let empty_effects: std::sync::Arc<_> = std::sync::Arc::new(Default::default());
        let live = LiveDefinitions {
            byte_field_lengths: Default::default(),
            borrowed_reference_sources: std::sync::Arc::new(Default::default()),
            stored_reference_effects: &empty_effects,
            reference_position: (BlockId::new(1).unwrap(), 0),
            access_formals: Vec::new(),
            structural_homes: Default::default(),
            integers: Default::default(),
            booleans: Default::default(),
            scalar_homes: Default::default(),
            ieee_float_constants: Default::default(),
            scalar_block_parameters: Default::default(),
            views: Default::default(),
            block_views: Default::default(),
            address_joins: Default::default(),
            owned_arrivals: Default::default(),
            lengths: Default::default(),
            trivial_affine_locals: Default::default(),
            references: Default::default(),
            retired_reference_roots: Default::default(),
            reference_edge_exits: Vec::new(),
            allow_scalar_cleanup: false,
        };
        let catalog = abstract_operations::StructuralTypeCatalog::default();
        let types = StructuralTypeLookup::new(
            &catalog,
            target::TargetProfile::LinuxX64
                .native_realization()
                .unwrap(),
            None,
            &[],
        )
        .unwrap();

        let u32_type = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let operation = OperationId::new(1).unwrap();
        let left_id = ValueId::new(1).unwrap();
        let right_id = ValueId::new(2).unwrap();
        let result_id = ValueId::new(3).unwrap();

        let run_case = |operation: &AbstractOperation, allow_cleanup: bool| {
            let mut values = ScalarValues::new(&live, &[], &types);
            values.insert(
                left_id,
                KnownScalar::Integer {
                    scalar_type: u32_type,
                    value: KnownInteger::Immediate(IntegerValue::Unsigned(12)),
                },
            );
            values.insert(
                right_id,
                KnownScalar::Integer {
                    scalar_type: u32_type,
                    value: KnownInteger::Immediate(IntegerValue::Unsigned(2)),
                },
            );
            let mut provenance = Vec::new();
            assert!(
                try_lower_integer_operation(operation, &mut values, &mut provenance, allow_cleanup)
                    .unwrap()
            );
            values.remove(&result_id).unwrap()
        };

        let cases = [
            AbstractOperation::IntegerArithmetic {
                psi_operation: operation,
                result: result_id,
                scalar_type: u32_type,
                arithmetic: IntegerArithmetic::new(
                    IntegerOverflowPolicy::Wrapping,
                    IntegerArithmeticOperator::Add,
                    None,
                )
                .unwrap(),
                left: left_id,
                right: right_id,
            },
            AbstractOperation::IntegerBitwiseAnd {
                psi_operation: operation,
                result: result_id,
                scalar_type: u32_type,
                left: left_id,
                right: right_id,
            },
            AbstractOperation::IntegerBitwiseNot {
                psi_operation: operation,
                result: result_id,
                scalar_type: u32_type,
                operand: left_id,
            },
            AbstractOperation::IntegerBitOp {
                psi_operation: operation,
                result: result_id,
                scalar_type: u32_type,
                operation: ScalarBitOperation::TrailingZeros,
                operand: left_id,
            },
            AbstractOperation::IntegerWiden {
                psi_operation: operation,
                result: result_id,
                source_type: u32_type,
                target_type: u64_type,
                operand: left_id,
            },
            AbstractOperation::IntegerShift {
                psi_operation: operation,
                result: result_id,
                value_type: u32_type,
                count_type: u32_type,
                policy: IntegerShiftPolicy::Wrapping,
                direction: IntegerShiftDirection::Left,
                value: left_id,
                count: right_id,
            },
        ];

        for operation in &cases {
            assert!(
                matches!(
                    run_case(operation, false),
                    KnownScalar::Integer {
                        value: KnownInteger::Runtime(_),
                        ..
                    }
                ),
                "expected unfolded runtime expression when TargetScalarCleanup is disabled for {operation:?}"
            );
            assert!(
                matches!(
                    run_case(operation, true),
                    KnownScalar::Integer {
                        value: KnownInteger::Immediate(_),
                        ..
                    }
                ),
                "expected folded immediate when TargetScalarCleanup is enabled for {operation:?}"
            );
        }
    }
}
