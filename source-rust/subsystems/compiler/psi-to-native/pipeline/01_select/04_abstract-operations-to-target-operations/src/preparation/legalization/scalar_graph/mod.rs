//! Retained target-operation legalization helpers and boundary checks.

use crate::preparation::LegalizationError;
use calling_conventions::ValueShape;
use legalized_operations::{SaturatingCarrier, TrappingForm, TrappingOperation};
use semantic_vocabulary::{IntegerType, ScalarType};
use target_operations::{TargetFunction, TargetOperationPlan, TargetUnitOperation};

pub(crate) mod call_origin;

pub(crate) mod normalized_foreign;

pub(crate) fn structural_parameters(
    target: &TargetFunction,
) -> Option<&[target_operations::TargetStructuralParameter]> {
    if let Some(abi) = &target.mixed_structural_scalar_abi {
        Some(&abi.structural_parameters)
    } else {
        (!target.graph.parameters.is_empty()).then_some(target.graph.parameters.as_slice())
    }
}

pub(crate) fn structural_contract(
    target: &TargetFunction,
) -> Result<Option<legalized_operations::LegalizedStructuralContract>, LegalizationError> {
    let Some(contract) = &target.structural_contract else {
        return Ok(None);
    };
    let parameters = structural_parameters(target).unwrap_or(&[]);
    if parameters.len() != contract.parameters.len() {
        return Err(LegalizationError::custody());
    }
    Ok(Some(legalized_operations::LegalizedStructuralContract {
        structural_types: target.graph.structural_types.clone(),
        parameters: contract
            .parameters
            .iter()
            .zip(parameters)
            .map(
                |(semantic, target)| legalized_operations::LegalizedCallUnitParameter {
                    semantic: semantic.clone(),
                    target: target.clone(),
                },
            )
            .collect(),
        structural_places: contract.places.clone(),
        entry_claims: contract.entry_claims.clone(),
        published_service_ceiling: contract.published_service_ceiling.clone(),
        result: contract.result.clone(),
    }))
}

pub(crate) fn scalar_shape(scalar: ScalarType) -> Option<ValueShape> {
    ValueShape::for_scalar(scalar)
}

pub(crate) fn physical_trapping_carrier(integer: IntegerType) -> Option<SaturatingCarrier> {
    let closed =
        target_vocabulary::arithmetic::fixed_integer_carrier(ScalarType::Integer(integer))?;
    Some(SaturatingCarrier::from_integer(integer).unwrap_or(
        if closed.sign() == semantic_vocabulary::IntegerSign::Signed {
            SaturatingCarrier::I64
        } else {
            SaturatingCarrier::U64
        },
    ))
}

pub(crate) fn trapping_form(
    scalar_type: IntegerType,
    operand_type: IntegerType,
    primitive: terminal_psi::TrappingIntegerPrimitive,
) -> Option<TrappingForm> {
    use terminal_psi::TrappingIntegerPrimitive as P;
    let carrier = physical_trapping_carrier(scalar_type)?;
    let source = physical_trapping_carrier(operand_type)?;
    let operation = match primitive {
        P::Add | P::Subtract | P::Multiply | P::Divide | P::Remainder
            if operand_type != scalar_type =>
        {
            return None;
        }
        P::Add => TrappingOperation::Add,
        P::Subtract => TrappingOperation::Subtract,
        P::Multiply => TrappingOperation::Multiply,
        P::Divide => TrappingOperation::Divide,
        P::Remainder => TrappingOperation::Remainder,
        P::ShiftLeft => TrappingOperation::ShiftLeft,
        P::ShiftRight => TrappingOperation::ShiftRight,
        P::Convert => TrappingOperation::Convert {
            source: source.sign(),
        },
    };
    Some(TrappingForm { operation, carrier })
}

pub(crate) fn unique_row(
    function: &TargetFunction,
    mut matches: impl FnMut(&TargetUnitOperation) -> bool,
) -> Result<Option<&TargetUnitOperation>, LegalizationError> {
    let mut rows = function.graph.operations().filter(|row| matches(row));
    let row = rows.next();
    if rows.next().is_some() {
        return Err(LegalizationError::custody());
    }
    Ok(row)
}
