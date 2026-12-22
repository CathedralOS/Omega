// Verifies that a published internal call's scalar or wide-scalar result matches the callee ABI, emission facts, and defining instruction operands.

use super::PlanningSource;
use super::{Error, source};
use calling_conventions::{ValueLocation, ValuePlacement, ValueShape};
use selected_instructions::{
    LocalStorageSlotId, SelectedCallTarget, SelectedFunction, SelectedInstruction,
    SelectedInstructionKind, VirtualRegisterOrigin,
};
use semantic_vocabulary::{IntegerSign, ScalarType};

pub(super) fn result<'a>(
    source: &PlanningSource<'_>,
    selected: &'a SelectedFunction,
    contract: &selected_instructions::SelectedCallContract,
    roster: Option<&mut Option<crate::instruction_roster::SelectedInstructionRoster<'a>>>,
) -> Result<Option<operation_operands::values::AbstractResult>, Error> {
    let Some(callee_machine) = contract.call.target.machine() else {
        return Ok(None);
    };
    let Some(placement) = &contract.call.result_placement else {
        return Ok(None);
    };
    let invalid = || Error::Mismatch("structural scalar call result differs from current source");
    let abstracted = source::function_facts(source, selected.machine)?;
    let installed_boundary = match &contract.call.source {
        target_vocabulary::NativeCallOrigin::InstalledProvider { boundary, .. }
        | target_vocabulary::NativeCallOrigin::ProgramEntry { boundary, .. } => Some(*boundary),
        target_vocabulary::NativeCallOrigin::Authored => None,
    };
    let mut operations = abstracted.scalar_call_results.iter().filter_map(|row| {
        if contract.owner != target_vocabulary::CallSiteOwner::Operation(row.operation) {
            return None;
        }
        let matches = match row.target {
            target_vocabulary::publication::ScalarCallOrigin::Authored(callee) => {
                installed_boundary.is_none()
                    && source::call_target_matches(source, callee, contract.call.target)
            }
            target_vocabulary::publication::ScalarCallOrigin::Boundary(boundary) => {
                installed_boundary == Some(boundary)
            }
        };
        matches.then_some(row.result)
    });
    let result = operations.next().ok_or_else(invalid)?;
    let callee = source::function_facts(source, callee_machine)?;
    let abi = source::function_abi(source, callee_machine)?
        .mixed_structural_scalar
        .as_ref()
        .ok_or_else(invalid)?;
    if operations.next().is_some()
        || callee
            .result
            .scalar()
            .is_none_or(|value| value.scalar_type != result.scalar_type)
        || abi.result.scalar_type != result.scalar_type
        || abi.result.placement != *placement
        || abi.call_plan != contract.call.call_plan
    {
        return Err(invalid());
    }
    let instruction = if let Some(slot) = roster {
        let roster = slot.get_or_insert_with(|| {
            crate::instruction_roster::SelectedInstructionRoster::new(selected.blocks.iter())
        });
        roster.unique(contract.instruction).ok_or_else(invalid)?.1
    } else {
        let mut instructions = selected
            .instructions_and_terminators()
            .filter(|instruction| instruction.id == contract.instruction);
        let instruction = instructions.next().ok_or_else(invalid)?;
        if instructions.next().is_some() {
            return Err(invalid());
        }
        instruction
    };
    if instruction.kind
        == (selected_instructions::SelectedInstructionKind::TailCall {
            target: selected_instructions::SelectedCallTarget::Machine(callee_machine),
        })
    {
        return Ok(Some(result));
    }
    if let SelectedInstructionKind::CallAggregate { target } = instruction.kind {
        if target != SelectedCallTarget::Machine(callee_machine)
            || !wide_definition_is_exact(selected, instruction, contract.owner, result, placement)
        {
            return Err(invalid());
        }
        return Ok(Some(result));
    }
    let output = instruction
        .operands
        .last()
        .ok_or_else(invalid)?
        .virtual_register;
    if instruction.kind
        != (selected_instructions::SelectedInstructionKind::CallScalar {
            target: selected_instructions::SelectedCallTarget::Machine(callee_machine),
        })
        || !selected
            .virtual_register(output)
            .is_some_and(|register| definition_is_exact(register, contract.instruction, result))
    {
        return Err(invalid());
    }
    Ok(Some(result))
}

// Wide scalar calls define a value in a WideScalar slot. The register
// outputs, when present, are individual limbs. Selection records the
// result last in the call provenance after the scalar inputs.
fn wide_definition_is_exact(
    selected: &SelectedFunction,
    instruction: &SelectedInstruction,
    owner: target_vocabulary::CallSiteOwner,
    result: operation_operands::values::AbstractResult,
    placement: &ValuePlacement,
) -> bool {
    let target_vocabulary::CallSiteOwner::Operation(operation) = owner else {
        return false;
    };
    let slot = LocalStorageSlotId::WideScalar {
        value: result.value,
    };
    if instruction.provenance.operations.as_slice() != [operation]
        || instruction.provenance.values.last() != Some(&result.value)
        || !wide_slot_matches(&selected.local_storage_slots, result, placement.shape)
    {
        return false;
    }

    let mut outputs = instruction.vreg_defs();
    if let [ValueLocation::Indirect { .. }] = placement.locations.as_slice() {
        let Some(pointer) = instruction.vreg_uses().last() else {
            return false;
        };
        return outputs.next().is_none()
            && selected.instructions_and_terminators().any(|address| {
                address.kind
                    == (SelectedInstructionKind::FrameAddress {
                        slot: selected_instructions::FrameStorageSlotId::Local(slot),
                        byte_offset: 0,
                    })
                    && address.vreg_defs().eq([pointer])
            });
    }

    placement.locations.len() == (placement.shape.byte_size / 8) as usize
        && placement
            .locations
            .iter()
            .enumerate()
            .all(|(index, location)| {
                matches!(location, ValueLocation::Register { value_byte_offset, byte_size: 8, .. }
                if *value_byte_offset == index as u32 * 8)
                    && outputs
                        .next()
                        .and_then(|id| selected.virtual_register(id))
                        .is_some_and(|limb| limb_is_exact(limb, instruction.id, index))
            })
        && outputs.next().is_none()
}

fn wide_slot_matches(
    slots: &[selected_instructions::SelectedLocalStorageSlot],
    result: operation_operands::values::AbstractResult,
    shape: ValueShape,
) -> bool {
    matches!(result.scalar_type, ScalarType::Integer(integer) if integer.bits().is_some_and(|bits| bits > 64))
        && ValueShape::for_internal_scalar(result.scalar_type) == Some(shape)
        && slots.iter().any(|slot| {
            slot.id
                == (LocalStorageSlotId::WideScalar {
                    value: result.value,
                })
                && slot.byte_size == shape.byte_size
                && slot.alignment == shape.alignment
        })
}

fn limb_is_exact(
    register: &selected_instructions::VirtualRegister,
    instruction: selected_instructions::SelectedInstructionId,
    index: usize,
) -> bool {
    // Register limbs are allocated as 1-based `InstructionScratch` operands on
    // the call instruction (`operand == index + 1`).
    matches!(register.scalar_type, ScalarType::Integer(integer)
        if integer.sign() == IntegerSign::Unsigned && integer.bits() == Some(64))
        && matches!(register.origin,
            VirtualRegisterOrigin::InstructionScratch { instruction: defining, operand }
                if defining == instruction && usize::from(operand) == index + 1)
}

fn definition_is_exact(
    register: &selected_instructions::VirtualRegister,
    instruction: selected_instructions::SelectedInstructionId,
    result: operation_operands::values::AbstractResult,
) -> bool {
    register.scalar_type == result.scalar_type
        && matches!(register.origin,
            selected_instructions::VirtualRegisterOrigin::InstructionResult { instruction: defining, source_value }
                if defining == instruction && source_value == result.value)
}

#[cfg(test)]
mod tests;
