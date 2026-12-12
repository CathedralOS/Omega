use super::PlanningSource;
use super::{Error, source};
use selected_instructions::SelectedFunction;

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
                    && source::call_target_matches(callee, contract.call.target)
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
