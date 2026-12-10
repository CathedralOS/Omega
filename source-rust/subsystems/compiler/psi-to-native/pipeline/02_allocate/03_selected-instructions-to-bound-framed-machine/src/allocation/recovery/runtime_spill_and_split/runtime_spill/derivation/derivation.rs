//! Runtime spill derivation orchestrating use scanning, constraint verification,
//! reload-span planning, structural chunk-load matching, and slot assignment.

mod constraints;
mod reload_spans;
mod structural_uses;
mod uses;

pub(crate) use constraints::{SpillAccessConstraints, SpillTransferKind, verify_spill_constraints};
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

pub(crate) struct RuntimeSpillDerivation<'env> {
    pub block_count: usize,
    /// Ascending, one entry per block that uses the victim.
    pub use_blocks: Vec<usize>,
    pub shared_reload: Vec<bool>,
    pub dedicated_tie_uses: Vec<Vec<(usize, u16)>>,
    pub span_closes: Vec<Vec<usize>>,
    pub register_instruction_spans: Vec<Option<(usize, usize, bool)>>,
    pub definition_anchors: Vec<Option<usize>>,
    pub crossed_unit_write: bool,
    pub has_established_store_retains: bool,
    pub retained_uses: Vec<(SelectedInstructionId, u16)>,
    pub victim: VirtualRegister,
    pub lineage: VictimLineage,
    pub address_scalar_type: ScalarType,
    pub definitions: Vec<StorageDefinition>,
    pub self_pass_edges: Vec<SelfPassBackEdge>,
    pub assignment: slot::Assignment,
    pub structural_uses: Vec<StructuralArgumentUse>,
    pub resident_bindings: Vec<(EdgeId, usize)>,
    pub first_instruction: u32,
    pub first_register: u32,
    pub address: &'env RegisterInstructionConstraint,
    pub load: &'env RegisterInstructionConstraint,
    pub store: &'env RegisterInstructionConstraint,
    pub direct_frame_load: bool,
    pub direct_frame_store: bool,
    pub direct_float_frame: bool,
    pub transfer_kind: SpillTransferKind,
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
    let checked = constraints::verify_spill_constraints(
        environment,
        scanned.victim,
        scanned.width,
        scanned.scalar_float_scratch_def,
    )?;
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
    let mut definition_anchors: Vec<Option<usize>> = scanned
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
    let has_established_store_retains = !scanned.retained_uses.is_empty();
    let store_writes_victim_class = {
        let physical = environment.physical().model();
        let store_writes = checked
            .store_clobbers
            .iter()
            .chain(&checked.address.clobbers)
            .chain(&checked.store.implicit_defs)
            .chain(&checked.address.implicit_defs);
        physical
            .classes
            .iter()
            .find(|row| row.id == scanned.victim.class)
            .is_none_or(|row| {
                row.views.iter().any(|view_id| {
                    physical
                        .views
                        .get(usize::from(view_id.0))
                        .is_some_and(|view| {
                            view.id == *view_id
                                && view.allocatable
                                && store_writes.clone().any(|unit| {
                                    view.units.contains(unit) || view.write_units.contains(unit)
                                })
                        })
                })
            })
    };
    // Retain immediate post-definition uses before slot assignment and remove
    // them from `use_positions` so `slot::assign` computes emitted reload
    // positions from the exact uses that `rewrite` will actually reload.
    if span_policy != RuntimeSpillSpanPolicy::PerUse && !store_writes_victim_class {
        retain_immediate_post_def_uses(
            function,
            register,
            scanned.victim,
            &scanned.definitions,
            &definition_anchors,
            &scanned.self_pass_edges,
            &scanned.structural_uses,
            &scanned.dedicated_tie_uses,
            &mut scanned.use_positions,
            &spans.shared_reload,
            &spans.span_closes,
            scanned.uses,
            &mut scanned.retained_uses,
        );
    }
    unit_effects::preserve_or_defer_live_units(
        function_index,
        function,
        &mut scanned.definitions,
        &mut definition_anchors,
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
    Ok(RuntimeSpillDerivation {
        block_count: function.blocks.len(),
        use_blocks: scanned.use_blocks,
        shared_reload: spans.shared_reload,
        dedicated_tie_uses: scanned.dedicated_tie_uses,
        span_closes: spans.span_closes,
        register_instruction_spans: scanned.register_instruction_spans,
        definition_anchors,
        crossed_unit_write: spans.crossed_unit_write,
        has_established_store_retains,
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
        direct_frame_load: checked.direct_frame_load,
        direct_frame_store: checked.direct_frame_store,
        direct_float_frame: checked.direct_float_frame,
        transfer_kind: checked.transfer_kind,
        carrier_class: checked.carrier_class,
        bits_conversion: checked.bits_conversion,
        width: scanned.width,
    })
}

/// Retain uses of `register` that immediately follow its definition (with zero
/// intervening instructions), plus any subsequent unpinned uses in the same
/// unbroken `shared_reload` span when the definition is unpinned. Because the
/// spill store has no clobbers and a reload at the very next instruction would
/// occupy the same single register slot back-to-back, retaining the live value
/// avoids emitting a redundant `Store64` followed immediately by `Load64Frame`
/// without increasing register pressure. Always leaves at least one remaining
/// reloaded use so the spill strictly shortens `register`'s live range; the
/// `RuntimeSpillSpanPolicy::PerUse` fallback skips this retention entirely.
#[allow(clippy::too_many_arguments)]
fn retain_immediate_post_def_uses(
    function: &selected_instructions::SelectedFunction,
    register: VirtualRegisterId,
    victim: &VirtualRegister,
    definitions: &[StorageDefinition],
    definition_anchors: &[Option<usize>],
    self_pass_edges: &[SelfPassBackEdge],
    structural_uses: &[StructuralArgumentUse],
    dedicated_tie_uses: &[Vec<(usize, u16)>],
    use_positions: &mut [slot::BlockUsePositions],
    shared_reload: &[bool],
    span_closes: &[Vec<usize>],
    total_reloaded_uses: usize,
    retained_uses: &mut Vec<(SelectedInstructionId, u16)>,
) {
    use register_model::RegisterOperandAccess;

    let mut remaining_reloaded = total_reloaded_uses;
    if remaining_reloaded <= 1 {
        return;
    }

    let insert_sorted_retained =
        |retained: &mut Vec<(SelectedInstructionId, u16)>, key: (SelectedInstructionId, u16)| {
            if let Err(pos) = retained.binary_search(&key) {
                retained.insert(pos, key);
            }
        };

    let collect_retainable_ops = |block_index: usize,
                                  idx: usize,
                                  def_is_fixed: bool,
                                  retained: &[(SelectedInstructionId, u16)]|
     -> Option<(SelectedInstructionId, Vec<u16>)> {
        let block = &function.blocks[block_index];
        let inst = block.instructions.get(idx)?;
        if self_pass_edges.iter().any(|edge| {
            edge.block_index == block_index && edge.removed_instructions.contains(&inst.id)
        }) {
            return None;
        }
        if structural_uses.iter().any(|pending| {
            pending.block == block_index
                && !pending.dedicated_reload
                && pending.loads.contains(&inst.id)
        }) {
            return None;
        }
        if slot::is_compiler_spill_store64(inst).is_some_and(|(val_reg, _)| val_reg == register) {
            return None;
        }
        if def_is_fixed
            && (inst
                .operands
                .iter()
                .any(|o| o.fixed_view.is_some() || o.early_clobber)
                || span_closes[block_index].binary_search(&idx).is_ok())
        {
            return None;
        }
        let mut ops = Vec::new();
        for op in &inst.operands {
            if op.virtual_register != register {
                continue;
            }
            if op.access != RegisterOperandAccess::Use
                || op.fixed_view.is_some()
                || op.tied_to.is_some()
                || op.early_clobber
                || dedicated_tie_uses[block_index]
                    .binary_search(&(idx, op.operand))
                    .is_ok()
                || retained.binary_search(&(inst.id, op.operand)).is_ok()
                || inst
                    .operands
                    .iter()
                    .any(|other| other.tied_to == Some(op.operand))
            {
                return None;
            }
            ops.push(op.operand);
        }
        if ops.is_empty() {
            return None;
        }
        Some((inst.id, ops))
    };

    for (definition, &anchor) in definitions.iter().zip(definition_anchors) {
        if definition.register != register {
            continue;
        }
        let block_index = definition.block_index;
        let block = &function.blocks[block_index];
        let (use_idx, def_is_fixed) = match definition.position {
            super::StoragePosition::AfterInstruction(_) => {
                let Some(def_idx) = anchor else {
                    continue;
                };
                let def_inst = &block.instructions[def_idx];
                let mut def_op = None;
                let mut invalid_def = false;
                for op in &def_inst.operands {
                    if op.virtual_register == register {
                        if op.access != RegisterOperandAccess::Def
                            || op.tied_to.is_some()
                            || op.early_clobber
                        {
                            invalid_def = true;
                            break;
                        }
                        def_op = Some(op);
                    }
                }
                let Some(def_op) = def_op else {
                    continue;
                };
                if invalid_def {
                    continue;
                }
                (def_idx + 1, def_op.fixed_view.is_some())
            }
            super::StoragePosition::BlockStart => (0, victim.entry_fixed_view.is_some()),
            super::StoragePosition::AfterUseDef { .. } => continue,
        };

        let Some((first_id, first_ops)) =
            collect_retainable_ops(block_index, use_idx, def_is_fixed, retained_uses)
        else {
            continue;
        };
        if remaining_reloaded <= first_ops.len() {
            continue;
        }
        let mut retained_indices = vec![use_idx];
        for op in first_ops {
            insert_sorted_retained(retained_uses, (first_id, op));
            remaining_reloaded -= 1;
        }

        if !def_is_fixed && shared_reload[block_index] {
            let closes = &span_closes[block_index];
            let positions = &use_positions[block_index];
            let mut prev_idx = use_idx;
            for &next_idx in &positions.unpinned {
                if next_idx <= prev_idx {
                    continue;
                }
                let has_close = closes[closes.partition_point(|&c| c < prev_idx)..]
                    .first()
                    .is_some_and(|&c| c < next_idx);
                if has_close {
                    break;
                }
                let has_pinned_or_dedicated = positions
                    .pinned
                    .iter()
                    .chain(&positions.dedicated)
                    .any(|&p| p > prev_idx && p <= next_idx);
                if has_pinned_or_dedicated {
                    break;
                }
                let Some((next_id, next_ops)) =
                    collect_retainable_ops(block_index, next_idx, false, retained_uses)
                else {
                    break;
                };
                if remaining_reloaded <= next_ops.len() {
                    break;
                }
                retained_indices.push(next_idx);
                for op in next_ops {
                    insert_sorted_retained(retained_uses, (next_id, op));
                    remaining_reloaded -= 1;
                }
                prev_idx = next_idx;
            }
        }
        use_positions[block_index]
            .unpinned
            .retain(|idx| !retained_indices.contains(idx));
    }
}
