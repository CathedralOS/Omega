// Stored-load forwarding and redundant-load reuse over selected instructions.
// `forward_selected_stored_load` delegates legality and dataflow proof to
// `admission::admit` (reusing a per-function `ForwardingIndex` across
// candidates and charging every inspected row to `ForwardingWork`). When every
// incoming path supplies the exact same byte extent from a governing store or
// identical load with no intervening aliasing write, barrier, or clobber of the
// carried register, replace the load with a copy or zero-extension, drop its
// memory row and seal a `ValidatedStoredLoadForwarding` receipt.
//
// Width changes have a separate, stricter same-block proof for private frame
// storage. Only the final definition retains the load ID, destination, and
// provenance. Temporaries append fresh IDs without changing existing ranges.

mod admission;
mod frame;
mod synthesis;
pub(crate) use synthesis::MAX_PREFIX;
mod index;
pub(crate) use admission::ForwardingScratch;
use index::ForwardingIndex;
mod work;
use work::ForwardingWork;

pub(crate) fn forward_selected_stored_load(
    source: &impl ValidatedSelectedAnalysis,
    function_index: usize,
    block_index: usize,
    position: usize,
    environment: &ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
    index: &mut Option<Box<ForwardingScratch>>,
) -> (
    Result<ValidatedStoredLoadForwarding, StoredLoadForwardingError>,
    u64,
) {
    let mut work = ForwardingWork::new(budget);
    let result = admission::admit(
        source,
        function_index,
        block_index,
        position,
        environment,
        &mut work,
        index,
    )
    .and_then(|admitted| {
        let mut transformed = source.selected_plan().clone();
        let function = &mut transformed.functions[function_index];
        let body = &mut function.blocks[block_index];
        let load = admitted.replacement.id;
        let definition = admitted
            .replacement
            .operands
            .last()
            .ok_or(StoredLoadForwardingError::ConstraintMismatch)?;
        let (output, operand) = (definition.virtual_register, definition.operand);
        body.instructions[position] = admitted.replacement;
        if !admitted.prefix.is_empty() {
            let added = admitted.prefix.len() as u32;
            let block = body.id;
            body.instructions
                .splice(position..position, admitted.prefix);
            function.virtual_registers.extend(admitted.scratch);
            for settlement in &mut function.boundary_settlements {
                if settlement.block == block && settlement.instruction_index as usize > position {
                    settlement.instruction_index = settlement
                        .instruction_index
                        .checked_add(added)
                        .ok_or(StoredLoadForwardingError::IdentityOverflow)?;
                }
            }
        }
        if let selected_instructions::VirtualRegisterOrigin::InstructionScratch {
            operand: original,
            ..
        } = &mut function.virtual_registers[output.0 as usize].origin
        {
            *original = operand;
        }
        function.memory_accesses.remove(admitted.load_access);
        seal_stored_load_forwarding(source, function_index, load, transformed)
    });
    (result, work.used())
}

pub(crate) fn seal_stored_load_forwarding(
    source: &impl ValidatedSelectedAnalysis,
    function_index: usize,
    load: SelectedInstructionId,
    proposed: SelectedInstructionPlan,
) -> Result<ValidatedStoredLoadForwarding, StoredLoadForwardingError> {
    Ok(sealed!(ValidatedStoredLoadForwarding,
        StoredLoadForwardingReceipt,
        source,
        proposed,
        function_index: function_index,
        load: load
    ))
}

use crate::selected_rewrites::ValidatedSelectedAnalysis;
use crate::selected_rewrites::rewrites::sealed;
use optimization_core::{OptimizationUnitIdentity, OptimizationWorkBudget};
use register_environment::ValidatedTargetRegisterEnvironment;
use selected_instructions::{SelectedInstructionId, SelectedInstructionPlan};
use semantic_vocabulary::WorkScheduleIdentity;
use std::sync::Arc;

validated_transformed_receipt!(ValidatedStoredLoadForwarding, StoredLoadForwardingReceipt);

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StoredLoadForwardingReceipt {
    function_index: usize,
    load: SelectedInstructionId,
    source_selected: Arc<SelectedInstructionPlan>,
    transformed_selected: Arc<SelectedInstructionPlan>,
    optimization_unit: OptimizationUnitIdentity,
    work_schedule: WorkScheduleIdentity,
}

impl StoredLoadForwardingReceipt {
    receipt_accessor_rows!(ref StoredLoadForwardingReceipt {
        function_index: usize,
        load: SelectedInstructionId,
    });
}

receipt_selected_identities!(StoredLoadForwardingReceipt);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StoredLoadForwardingError {
    SourceMismatch,
    UnsupportedInstruction,
    UnsupportedPair,
    UnsupportedUse,
    AliasingWrite,
    ConstraintMismatch,
    WorkBudgetExceeded,
    IdentityOverflow,
    ReplayMismatch,
}

failed_display!(StoredLoadForwardingError, "invalid stored-load forwarding");
