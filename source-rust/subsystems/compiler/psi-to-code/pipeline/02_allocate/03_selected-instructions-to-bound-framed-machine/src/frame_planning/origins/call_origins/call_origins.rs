// We project per-call provenance (`PhysicalCallOrigins`) while physical planning
// still owns the selected instruction columns so encoding and object publication
// can carry immutable call records forward without retaining instruction blocks.
//
// For each function with call records, `capture` builds a `SelectedInstructionRoster`
// once and resolves each call record via `roster.unique`, binding it to its unique
// owning block, target, machine callee, and operation/edge provenance. Absent or
// duplicate instruction IDs produce `occurrence: None` rather than guessing.

// Provenance: unit tests covering completion-call capture and absent/ambiguous
// instruction refusal live in `tests.rs`.

use crate::instruction_roster::SelectedInstructionRoster;
use machine_code::call_origins::{
    PhysicalCallInstructionOrigin, PhysicalCallOrigins, PhysicalFunctionCallOrigins,
    PhysicalInternalCallOrigin,
};
use selected_instructions::SelectedInstructionId;

pub fn capture(
    program: &post_allocation_machine::PostAllocationMachineProgram,
) -> PhysicalCallOrigins {
    PhysicalCallOrigins {
        psi: program.psi,
        target: program.target,
        post_allocation_machine: post_allocation_machine::PostAllocationMachinePlanHandle::of(
            &program.machine,
        ),
        functions: program.functions.iter().map(capture_function).collect(),
    }
}

pub(crate) fn capture_function(
    function: &selected_instructions::SelectedFunction,
) -> PhysicalFunctionCallOrigins {
    // Only functions with call records need the roster.
    let roster = if function.calls.is_empty() {
        SelectedInstructionRoster::default()
    } else {
        SelectedInstructionRoster::new(function.blocks.iter())
    };
    PhysicalFunctionCallOrigins {
        machine: function.machine,
        structural_types: function
            .structural
            .as_ref()
            .map(|contract| contract.structural_types.clone()),
        calls: function
            .calls
            .iter()
            .map(|record| PhysicalInternalCallOrigin {
                owner: record.owner,
                instruction: record.instruction,
                call: record.call.clone(),
                inline_path: record.inline_path.clone(),
                effect: record.effect,
                ownership: record.ownership.clone(),
                occurrence: instruction_origin(&roster, record.instruction),
            })
            .collect(),
    }
}

pub(crate) fn from_resolved_occurrences(
    function: &selected_instructions::SelectedFunction,
    occurrences: impl IntoIterator<Item = Option<PhysicalCallInstructionOrigin>>,
) -> PhysicalFunctionCallOrigins {
    PhysicalFunctionCallOrigins {
        machine: function.machine,
        structural_types: function
            .structural
            .as_ref()
            .map(|contract| contract.structural_types.clone()),
        calls: function
            .calls
            .iter()
            .zip(occurrences)
            .map(|(record, occurrence)| PhysicalInternalCallOrigin {
                owner: record.owner,
                instruction: record.instruction,
                call: record.call.clone(),
                inline_path: record.inline_path.clone(),
                effect: record.effect,
                ownership: record.ownership.clone(),
                occurrence,
            })
            .collect(),
    }
}

pub(crate) fn instruction_origin_from_row(
    block: selected_instructions::SelectedBlockId,
    row: &selected_instructions::SelectedInstruction,
) -> PhysicalCallInstructionOrigin {
    PhysicalCallInstructionOrigin {
        target: row.kind.call_target(),
        block,
        callee: row.kind.machine_callee(),
        operations: row.provenance.operations_slice().to_vec(),
        edges: row.provenance.edges_slice().to_vec(),
    }
}

fn instruction_origin(
    roster: &SelectedInstructionRoster<'_>,
    instruction: SelectedInstructionId,
) -> Option<PhysicalCallInstructionOrigin> {
    let (block, row) = roster.unique(instruction)?;
    Some(instruction_origin_from_row(block.id, row))
}

#[cfg(test)]
mod tests;
