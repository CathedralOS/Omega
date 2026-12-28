// Identify unique register-returned affine structural call results whose contiguous register fragments can back projected argument reads.

use crate::target_lowering::control_flow::PendingInstructions;
use calling_conventions::{ValueLocation, ValuePlacement};
use semantic_vocabulary::PlaceId;
use target_operations::TargetUnitOperation;
use target_operations::{TargetStructuralHomeLayout, TargetStructuralHomeRequirement};
use terminal_psi::StructuralMultiplicity;

pub(crate) fn has_store_fragments(placement: &ValuePlacement) -> bool {
    placement.shape.class.is_integer()
        && placement.shape.byte_size != 0
        && placement
            .locations
            .iter()
            .try_fold(0_u32, |cursor, location| {
                let ValueLocation::Register {
                    value_byte_offset,
                    byte_size,
                    ..
                } = location
                else {
                    return None;
                };
                if *value_byte_offset != cursor || !matches!(byte_size, 1..=8) {
                    return None;
                }
                cursor.checked_add(*byte_size)
            })
            == Some(placement.shape.byte_size)
}

pub(crate) fn source(
    operations: &PendingInstructions,
    place: PlaceId,
) -> Option<(&TargetStructuralHomeRequirement, &ValuePlacement)> {
    let mut sources = operations.iter().filter_map(|operation| {
        let TargetUnitOperation::Call {
            psi_operation,
            result: target_operations::TargetCallResult::Structural(contract),
            call_plan,
            ..
        } = operation
        else {
            return None;
        };
        let result = &contract.result;
        let home = contract.result_home.as_ref()?;
        let TargetStructuralHomeLayout::Aggregate(shape) = home.layout else {
            return None;
        };
        let placement = call_plan.result.as_ref()?;
        (result.place == place
            && home.operation_result() == Some((*psi_operation, result))
            && shape == placement.shape
            && has_store_fragments(placement)
            && result.multiplicity == StructuralMultiplicity::Affine
            && result.qualifications.is_empty()
            && result.projected_qualifications.is_empty()
            && result.claims.is_empty())
        .then_some((home, placement))
    });
    let result = sources.next()?;
    sources.next().is_none().then_some(result)
}
