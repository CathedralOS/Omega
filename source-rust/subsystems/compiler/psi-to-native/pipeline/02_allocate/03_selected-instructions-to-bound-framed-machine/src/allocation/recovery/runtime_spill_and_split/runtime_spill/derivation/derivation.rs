//! Runtime spill derivation orchestrating use scanning, constraint verification,
//! reload-span planning, structural chunk-load matching, and slot assignment.

mod constraints;
mod reload_spans;
mod structural_uses;
mod uses;

pub(crate) use uses::is_foreign_call_return_transport;

use super::{
    BitsConversion, BlockDominance, RuntimeSpillError, RuntimeSpillSpanPolicy, SelfPassBackEdge,
    SpillWidth, StorageDefinition, StructuralArgumentUse, VictimLineage, next_instruction_id,
    next_register_id, require_dominated_uses, slot, unit_effects,
};
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterClassId, RegisterInstructionConstraint};
use selected_instructions::{SelectedInstructionId, VirtualRegister, VirtualRegisterId};
use semantic_vocabulary::{EdgeId, IntegerSign, IntegerType, ScalarType};
use std::collections::BTreeSet;

pub(crate) struct RuntimeSpillDerivation<'env> {
    pub block_count: usize,
    /// Ascending, one entry per block that uses the victim.
    pub use_blocks: Vec<usize>,
    pub shared_reload: Vec<bool>,
    pub dedicated_tie_uses: Vec<BTreeSet<(usize, u16)>>,
    pub span_closes: Vec<Vec<usize>>,
    pub register_instruction_spans: Vec<Option<(usize, usize, bool)>>,
    pub definition_anchors: Vec<Option<usize>>,
    pub crossed_unit_write: bool,
    pub retained_uses: BTreeSet<(SelectedInstructionId, u16)>,
    pub victim: VirtualRegister,
    pub lineage: VictimLineage,
    pub address_scalar_type: ScalarType,
    pub definitions: Vec<StorageDefinition>,
    pub self_pass_edges: Vec<SelfPassBackEdge>,
    pub assignment: slot::Assignment,
    pub structural_uses: Vec<StructuralArgumentUse>,
    pub resident_bindings: BTreeSet<(EdgeId, usize)>,
    pub first_instruction: u32,
    pub first_register: u32,
    pub address: &'env RegisterInstructionConstraint,
    pub load: &'env RegisterInstructionConstraint,
    pub store: &'env RegisterInstructionConstraint,
    pub carrier_class: RegisterClassId,
    pub bits_conversion: Option<BitsConversion<'env>>,
    pub width: SpillWidth,
}

pub(crate) fn derive_runtime_spill<'env>(
    source: &impl crate::allocation::ValidatedSelectedAnalysis,
    function_index: usize,
    register: VirtualRegisterId,
    environment: &'env ValidatedTargetRegisterEnvironment,
    span_policy: RuntimeSpillSpanPolicy,
    budget: optimization_core::OptimizationWorkBudget,
    dominance: &BlockDominance,
) -> Result<RuntimeSpillDerivation<'env>, RuntimeSpillError> {
    derive_runtime_spill_with_excluded_slots(
        source,
        function_index,
        register,
        environment,
        span_policy,
        budget,
        dominance,
        &[],
    )
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn derive_runtime_spill_with_excluded_slots<'env>(
    source: &impl crate::allocation::ValidatedSelectedAnalysis,
    function_index: usize,
    register: VirtualRegisterId,
    environment: &'env ValidatedTargetRegisterEnvironment,
    span_policy: RuntimeSpillSpanPolicy,
    budget: optimization_core::OptimizationWorkBudget,
    dominance: &BlockDominance,
    excluded_slots: &[selected_instructions::LocalStorageSlotId],
) -> Result<RuntimeSpillDerivation<'env>, RuntimeSpillError> {
    let (plan, function) =
        crate::allocation::rewrites::plan_function(source, function_index, environment, || {
            RuntimeSpillError::SourceMismatch
        })?;
    if dominance.function() != function_index {
        return Err(RuntimeSpillError::SourceMismatch);
    }
    let unsigned = IntegerType::new(IntegerSign::Unsigned, 64)
        .map_err(|_| RuntimeSpillError::UnsupportedValue)?;
    let mut scanned = uses::collect_victim_uses(function, register, environment, dominance)?;
    let checked =
        constraints::verify_spill_constraints(environment, scanned.victim, scanned.width)?;
    let packed = scanned.width.is_packed();
    let function_scan = crate::allocation::rewrites::function_scan(function)
        .ok_or(RuntimeSpillError::IdentityOverflow)?;
    let mut steps =
        crate::allocation::rewrites::rewrite_scan(plan, function)
            .and_then(|total| {
                total.checked_add(scanned.uses.checked_mul(
                    if checked.bits_conversion.is_some() {
                        6
                    } else {
                        4
                    },
                )?)
            })
            .and_then(|total| {
                total.checked_add(scanned.structural_uses.len().checked_mul(
                    if checked.bits_conversion.is_some() {
                        6
                    } else {
                        4
                    },
                )?)
            })
            .and_then(|total| {
                total.checked_add(scanned.definitions.len().checked_mul(checked.store_cost)?)
            })
            .and_then(|total| total.checked_add(function.blocks.len().checked_mul(2)?))
            .and_then(|total| total.checked_add(function_scan))
            .and_then(|total| {
                total.checked_add(if checked.has_access_clobbers {
                    function_scan
                } else {
                    0
                })
            })
            .and_then(|total| total.checked_add(function.memory_accesses.len().checked_mul(3)?))
            .ok_or(RuntimeSpillError::IdentityOverflow)?;
    let charged =
        |count: usize| u64::try_from(count).map_err(|_| RuntimeSpillError::IdentityOverflow);
    let ceiling = crate::allocation::rewrites::required_rewrite_budget(plan, function, budget)
        .ok_or(RuntimeSpillError::IdentityOverflow)?
        .validation_steps();
    if charged(steps)? > ceiling {
        return Err(RuntimeSpillError::WorkBudgetExceeded);
    }
    require_dominated_uses(
        dominance,
        function_index,
        function,
        scanned.block_index,
        &scanned.use_blocks,
    )?;
    let first_instruction =
        next_instruction_id(function).ok_or(RuntimeSpillError::IdentityOverflow)?;
    let first_register = next_register_id(function).ok_or(RuntimeSpillError::IdentityOverflow)?;
    let spans =
        reload_spans::plan_reload_spans(function, environment, span_policy, &checked, &scanned);
    structural_uses::resolve_structural_uses(
        function,
        register,
        function_scan,
        ceiling,
        &mut steps,
        &mut scanned.structural_uses,
        &mut scanned.use_positions,
        &spans.shared_reload,
        &spans.span_closes,
    )?;
    unit_effects::preserve_live_units(
        function_index,
        function,
        &scanned.definitions,
        &scanned.use_positions,
        &checked.reload_clobbers,
        &checked.store_clobbers,
    )?;
    // Shared slots hold 8 bytes, so a packed vector keeps a private slot.
    let reuse_slots = !packed
        && function
            .local_storage_slots
            .len()
            .checked_mul(function_scan)
            .and_then(|slot_scan| steps.checked_add(slot_scan))
            .map(charged)
            .transpose()?
            .is_some_and(|total| total <= ceiling);
    let assignment = slot::assign(
        function,
        register,
        &scanned.definitions,
        &scanned.use_positions,
        &spans.shared_reload,
        &spans.span_closes,
        reuse_slots,
        excluded_slots,
    );
    let definition_anchors = scanned
        .definitions
        .iter()
        .map(|definition| match definition.position {
            super::StoragePosition::AfterInstruction(anchor)
            | super::StoragePosition::AfterUseDef {
                instruction: anchor,
                ..
            } => function
                .blocks
                .instruction_index_in_block(definition.block_index, anchor),
            super::StoragePosition::BlockStart => None,
        })
        .collect();
    Ok(RuntimeSpillDerivation {
        block_count: function.blocks.len(),
        use_blocks: scanned.use_blocks,
        shared_reload: spans.shared_reload,
        dedicated_tie_uses: scanned.dedicated_tie_uses,
        span_closes: spans.span_closes,
        register_instruction_spans: scanned.register_instruction_spans,
        definition_anchors,
        crossed_unit_write: spans.crossed_unit_write,
        retained_uses: scanned.retained_uses,
        victim: scanned.victim.clone(),
        lineage: scanned.lineage,
        address_scalar_type: ScalarType::Integer(unsigned),
        definitions: scanned.definitions,
        self_pass_edges: scanned.self_pass_edges,
        assignment,
        structural_uses: scanned.structural_uses,
        resident_bindings: scanned.resident_bindings,
        first_instruction,
        first_register,
        address: checked.address,
        load: checked.load,
        store: checked.store,
        carrier_class: checked.carrier_class,
        bits_conversion: checked.bits_conversion,
        width: scanned.width,
    })
}
