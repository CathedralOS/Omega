// Stored-load forwarding and redundant-load reuse over selected instructions.
// `forward_selected_stored_load` delegates legality and dataflow proof to
// `admission::admit` (reusing a per-function `ForwardingIndex` across
// candidates and charging every inspected row to `ForwardingWork`). When every
// incoming path supplies the exact same byte extent from a governing store or
// identical load with no intervening aliasing write, barrier, or clobber of the
// carried register, we replace the load with a scalar or packed register copy or
// zero-extension (`ZeroExtendU8`/`U16`/`U32`), drop its `memory_accesses` row,
// invalidate selected value ranges for the machine, and seal a
// `ValidatedStoredLoadForwarding` receipt.
//
// Scope boundary: only `ReadPlace` (scalar, `PackedLoad256`, `PackedLoad512`) and
// `ReadByteSequence` (`Load8Indexed`) loads are eligible. Backing writes,
// unaccounted memory ops, calls, fences, and unmerged conflicting paths fail
// closed.

mod admission;
mod index;
pub(crate) use index::ForwardingIndex;
mod work;
use work::ForwardingWork;

pub(crate) fn forward_selected_stored_load(
    source: &impl ValidatedSelectedAnalysis,
    function_index: usize,
    block_index: usize,
    position: usize,
    environment: &ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
    index: &mut Option<std::sync::Arc<ForwardingIndex>>,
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
        function.blocks[admitted.block_index].instructions[admitted.load_index] =
            admission::forwarded(&admitted);
        function.memory_accesses.remove(admitted.load_access);
        let changed_machine = function.machine;
        crate::selected_rewrites::rewrites::invalidate_selected_value_ranges(
            &mut transformed,
            &[changed_machine],
        );
        seal_stored_load_forwarding(source, function_index, admitted.load_id, transformed)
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
