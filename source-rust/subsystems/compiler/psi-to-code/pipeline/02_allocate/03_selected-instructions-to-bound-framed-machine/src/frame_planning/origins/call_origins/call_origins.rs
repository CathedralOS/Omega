//! Project call provenance while physical planning still owns the instruction
//! columns. Encoding and object publication carry these immutable rows forward.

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
        physical_identity: program.identity,
        functions: program
            .functions
            .iter()
            .map(|function| {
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
            })
            .collect(),
    }
}

fn instruction_origin(
    roster: &SelectedInstructionRoster<'_>,
    instruction: SelectedInstructionId,
) -> Option<PhysicalCallInstructionOrigin> {
    let (block, row) = roster.unique(instruction)?;
    Some(PhysicalCallInstructionOrigin {
        target: row.kind.call_target(),
        block: block.id,
        callee: row.kind.machine_callee(),
        operations: row.provenance.operations.clone(),
        edges: row.provenance.edges.clone(),
    })
}

#[cfg(test)]
mod tests;
