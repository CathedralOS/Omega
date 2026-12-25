// Applies single or batched `RuntimeSpillDerivation`s to a `SelectedInstructionPlan`, remapping settlements and verifying reused spill slots.

use optimization_core::OptimizationWorkBudget;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterOperandAccess, RegisterViewId};
use selected_instructions::{
    LocalStorageSlotId, SelectedCasePayloadTransport, SelectedInstruction,
    SelectedLocalStorageSlot, SelectedStructuralTransport, SelectedValueTransport, VirtualRegister,
    VirtualRegisterId, VirtualRegisterOrigin,
};

use super::{
    BlockDominance, RuntimeSpillDerivation, RuntimeSpillError, RuntimeSpillOptions,
    RuntimeSpillReceipt, RuntimeSpillSpanPolicy, SpillWidth, ValidatedRuntimeSpill, admission,
    derive_runtime_spill_with_excluded_slots,
};
use crate::allocation::ValidatedSelectedAnalysis;
use crate::allocation::rewrites::settlement_gaps::{push_position, remap};

fn reload_for_use(
    admitted: &RuntimeSpillDerivation<'_>,
    slot: LocalStorageSlotId,
    register: VirtualRegisterId,
    share: bool,
    open: &mut Option<VirtualRegisterId>,
    virtual_registers: &mut Vec<VirtualRegister>,
    instructions: &mut Vec<SelectedInstruction>,
    next_instruction: &mut u32,
    next_register: &mut u32,
) -> Result<VirtualRegisterId, RuntimeSpillError> {
    if share && let Some(existing) = *open {
        return Ok(existing);
    }
    let reload = admission::reload(admitted, slot, register, next_instruction, next_register)?;
    let reloaded = reload.reload_register.id;
    let (registers, sequence) = reload.into_streams();
    virtual_registers.extend(registers);
    instructions.extend(sequence);
    if share {
        *open = Some(reloaded);
    }
    Ok(reloaded)
}

#[cfg(test)]
pub fn spill_selected_runtime_value(
    source: &impl ValidatedSelectedAnalysis,
    function_index: usize,
    register: VirtualRegisterId,
    environment: &ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
    dominance: &BlockDominance,
) -> Result<ValidatedRuntimeSpill, RuntimeSpillError> {
    spill_selected_runtime_value_with_crossing_status(
        source,
        function_index,
        register,
        environment,
        budget,
        RuntimeSpillSpanPolicy::UnitWriteBounded,
        dominance,
    )
    .map(|(spill, _)| spill)
}

pub fn spill_selected_runtime_value_with_crossing_status(
    source: &impl ValidatedSelectedAnalysis,
    function_index: usize,
    register: VirtualRegisterId,
    environment: &ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
    span_policy: RuntimeSpillSpanPolicy,
    dominance: &BlockDominance,
) -> Result<(ValidatedRuntimeSpill, bool), RuntimeSpillError> {
    spill_at_pressure(
        source,
        function_index,
        register,
        environment,
        dominance,
        RuntimeSpillOptions {
            span_policy,
            budget,
            pressure_block: None,
            excluded_slots: &[],
            ranges: None,
        },
    )
}

pub(crate) fn spill_at_pressure(
    source: &impl ValidatedSelectedAnalysis,
    function_index: usize,
    register: VirtualRegisterId,
    environment: &ValidatedTargetRegisterEnvironment,
    dominance: &BlockDominance,
    options: RuntimeSpillOptions<'_>,
) -> Result<(ValidatedRuntimeSpill, bool), RuntimeSpillError> {
    let admitted = derive_runtime_spill_with_excluded_slots(
        source,
        function_index,
        register,
        environment,
        dominance,
        options,
    )?;
    let crossed_unit_write = admitted.crossed_unit_write;
    let transformed = apply_runtime_spill(
        source.selected_plan().clone(),
        function_index,
        register,
        admitted,
    )?;
    let sealed = sealed!(
        ValidatedRuntimeSpill,
        RuntimeSpillReceipt,
        source,
        transformed
    );
    Ok((sealed, crossed_unit_write))
}

/// Whether a derived runtime spill can be combined with other independent
/// spills in a single pass over the function's blocks without rebuilding
/// block lookup summaries or cloning block instruction vectors per spill.
pub(crate) fn is_batchable_runtime_spill(
    _function: &selected_instructions::SelectedFunction,
    admitted: &RuntimeSpillDerivation<'_>,
) -> bool {
    if !admitted.self_pass_edges.is_empty()
        || !admitted.structural_uses.is_empty()
        || !admitted.resident_bindings.is_empty()
        || admitted.bits_conversion.is_some()
        || !admitted.assignment.elided_instructions.is_empty()
        || !admitted.assignment.elided_stores.is_empty()
        || !admitted.assignment.binding_rewrites.is_empty()
        || !admitted.retained_end_of_block.is_empty()
        || !admitted.hoisted_loop_reloads.is_empty()
    {
        return false;
    }
    let constraints = [admitted.address, admitted.load, admitted.store];
    let reads_written_unit = constraints.iter().any(|reader| {
        reader.implicit_uses.iter().any(|unit| {
            constraints
                .iter()
                .any(|writer| writer.clobbers.contains(unit) || writer.implicit_defs.contains(unit))
        })
    });
    !reads_written_unit
}

/// Returns true when `store_slot` already holds `stored` because the
/// immediately preceding instruction(s) just loaded `stored` (directly or
/// through a single pure `CopyI64`) from the exact same spill slot.
fn is_redundant_immediate_spill_store(
    admitted: &RuntimeSpillDerivation<'_>,
    store_slot: LocalStorageSlotId,
    stored: VirtualRegisterId,
    instructions: &[selected_instructions::SelectedInstruction],
) -> bool {
    if admitted.bits_conversion.is_some() || admitted.width != SpillWidth::Word {
        return false;
    }
    let Some(last) = instructions.last() else {
        return false;
    };
    let (candidate_load, expected_def) = if matches!(
        last.kind,
        selected_instructions::SelectedInstructionKind::CopyI64
            | selected_instructions::SelectedInstructionKind::CopyFloat64
    ) && last.operands.len() == 2
        && last.operands[0].access == RegisterOperandAccess::Use
        && last.operands[1].access == RegisterOperandAccess::Def
        && last.operands[1].virtual_register == stored
        && instructions.len() >= 2
    {
        (
            &instructions[instructions.len() - 2],
            last.operands[0].virtual_register,
        )
    } else {
        (last, stored)
    };
    matches!(
        candidate_load.kind,
        selected_instructions::SelectedInstructionKind::Load64Frame {
            slot: selected_instructions::FrameStorageSlotId::Local(load_slot),
            byte_offset: 0,
        } | selected_instructions::SelectedInstructionKind::LoadFloat64Frame {
            slot: selected_instructions::FrameStorageSlotId::Local(load_slot),
            byte_offset: 0,
        } | selected_instructions::SelectedInstructionKind::PackedLoad128Frame {
            slot: selected_instructions::FrameStorageSlotId::Local(load_slot),
            byte_offset: 0,
        } | selected_instructions::SelectedInstructionKind::PackedLoad256Frame {
            slot: selected_instructions::FrameStorageSlotId::Local(load_slot),
            byte_offset: 0,
        } | selected_instructions::SelectedInstructionKind::PackedLoad512Frame {
            slot: selected_instructions::FrameStorageSlotId::Local(load_slot),
            byte_offset: 0,
        } if load_slot == store_slot
    ) && candidate_load.operands.first().is_some_and(|operand| {
        operand.access == RegisterOperandAccess::Def && operand.virtual_register == expected_def
    })
}

/// Apply a batch of independent, batchable runtime spills derived against the
/// same `SelectedInstructionPlan` in a single pass over each touched block.
pub(crate) fn apply_runtime_spills_batch(
    mut transformed: selected_instructions::SelectedInstructionPlan,
    function_index: usize,
    mut batch: Vec<(VirtualRegisterId, RuntimeSpillDerivation<'_>)>,
) -> Result<selected_instructions::SelectedInstructionPlan, RuntimeSpillError> {
    if batch.is_empty() {
        return Ok(transformed);
    }
    if batch.len() == 1 {
        let (register, admitted) = batch.pop().expect("single batch item");
        return apply_runtime_spill(transformed, function_index, register, admitted);
    }
    let max_victim_id = batch
        .iter()
        .map(|(reg, _)| reg.0 as usize)
        .max()
        .unwrap_or(0);
    let mut victim_to_spill = vec![u32::MAX; max_victim_id + 1];
    let mut block_spill_pairs: Vec<(usize, usize)> = Vec::new();
    for (spill_idx, (reg, admitted)) in batch.iter().enumerate() {
        victim_to_spill[reg.0 as usize] = spill_idx as u32;
        for &block_index in &admitted.use_blocks {
            block_spill_pairs.push((block_index, spill_idx));
        }
        for def in &admitted.definitions {
            block_spill_pairs.push((def.block_index, spill_idx));
        }
    }
    if block_spill_pairs.len() > 1 {
        block_spill_pairs.sort_unstable();
        block_spill_pairs.dedup();
    }
    let mut next_instruction = batch[0].1.first_instruction;
    let mut next_register = batch[0].1.first_register;
    let mut reused_boundaries: Vec<SlotEntryTable<selected_instructions::SelectedInstructionId>> =
        (0..batch.len()).map(|_| SlotEntryTable::new()).collect();
    let mut reused_block_start_boundaries: Vec<SlotEntryTable<usize>> =
        (0..batch.len()).map(|_| SlotEntryTable::new()).collect();
    let mut reused_reloads: Vec<
        SlotEntryTable<(usize, selected_instructions::SelectedInstructionId)>,
    > = (0..batch.len()).map(|_| SlotEntryTable::new()).collect();
    let mut foreign_inputs = super::super::ForeignInputs::default();
    transformed.functions.function_parts_mut(
        function_index,
        |local_storage_slots,
         virtual_registers,
         boundary_settlements,
         blocks|
         -> Result<(), RuntimeSpillError> {
            for (_, admitted) in &batch {
                if admitted.assignment.declares_private {
                    let (byte_size, alignment) = admitted.width.slot_shape();
                    local_storage_slots.push(SelectedLocalStorageSlot {
                        id: admitted.assignment.private,
                        byte_size,
                        alignment,
                        reason: match admitted.assignment.private {
                            LocalStorageSlotId::Spill { register } => {
                                selected_instructions::StackSlotReason::RegisterSpill(register)
                            }
                            LocalStorageSlotId::InvocationResult { .. }
                            | LocalStorageSlotId::InvocationArgument { .. }
                            | LocalStorageSlotId::StructuralParameter { .. }
                            | LocalStorageSlotId::StructuralBlockParameter { .. }
                            | LocalStorageSlotId::Structural { .. }
                            | LocalStorageSlotId::StructuralCallArgument { .. }
                            | LocalStorageSlotId::EdgeSnapshot { .. }
                            | LocalStorageSlotId::Boundary { .. }
                            | LocalStorageSlotId::BoundaryResult { .. }
                            | LocalStorageSlotId::WideScalar { .. }
                            | LocalStorageSlotId::WideScratch { .. }
                            | LocalStorageSlotId::Inlined { .. } => {
                                return Err(RuntimeSpillError::UnsupportedValue);
                            }
                        },
                    });
                }
            }
            let mut open_reloads: Vec<Option<VirtualRegisterId>> = vec![None; batch.len()];
            let mut after_defs: Vec<(usize, usize, usize)> = Vec::new();
            let mut span_close_events: Vec<(usize, usize)> = Vec::new();
            let mut pair_cursor = 0usize;
            while pair_cursor < block_spill_pairs.len() {
                let block_index = block_spill_pairs[pair_cursor].0;
                let run_start = pair_cursor;
                while pair_cursor < block_spill_pairs.len()
                    && block_spill_pairs[pair_cursor].0 == block_index
                {
                    pair_cursor += 1;
                }
                let active_spills = &block_spill_pairs[run_start..pair_cursor];
                for &(_, s_idx) in active_spills {
                    open_reloads[s_idx] = None;
                }
                let (block_id, old_instructions, mut terminator) =
                    blocks.take_block_contents(block_index);
                let old_len = old_instructions.len();
                let has_settlements = boundary_settlements
                    .iter()
                    .any(|settlement| settlement.block == block_id);
                let mut instructions = Vec::with_capacity(old_len + active_spills.len() * 6);
                let cap = usize::from(has_settlements) * (old_len + 1);
                let (mut boundaries, mut positions) =
                    (Vec::with_capacity(cap), Vec::with_capacity(cap));
                after_defs.clear();
                span_close_events.clear();
                for &(_, s_idx) in active_spills {
                    let admitted = &batch[s_idx].1;
                    for (def_idx, definition) in admitted.definitions.iter().enumerate() {
                        if definition.block_index != block_index {
                            continue;
                        }
                        if matches!(definition.position, super::StoragePosition::BlockStart) {
                            let store_slot = admitted.assignment.store_slot(def_idx);
                            let store = admission::store(
                                admitted,
                                store_slot,
                                definition.register,
                                &mut next_instruction,
                                &mut next_register,
                            )?;
                            let (registers, sequence) = store.into_streams();
                            if store_slot != admitted.assignment.private {
                                let entry = reused_boundaries[s_idx].entry_mut(store_slot);
                                for emitted in &sequence {
                                    entry.push(emitted.id);
                                }
                            }
                            virtual_registers.extend(registers);
                            instructions.extend(sequence);
                        } else if let Some(anchor_idx) =
                            super::derivation::decode_definition_anchor(
                                admitted.definition_anchors[def_idx],
                            )
                        {
                            after_defs.push((anchor_idx, s_idx, def_idx));
                        }
                    }
                    for &close_idx in admitted.span_closes.block_slice(block_index) {
                        span_close_events.push((close_idx, s_idx));
                    }
                }
                after_defs.sort_unstable();
                span_close_events.sort_unstable();
                let mut after_cursor = 0usize;
                let mut close_cursor = 0usize;
                let mut fixed_view_reuses: Vec<(usize, RegisterViewId, VirtualRegisterId)> =
                    Vec::new();
                for (instruction_index, mut rewritten) in old_instructions.into_iter().enumerate() {
                    let original_id = rewritten.id;
                    push_position(&mut boundaries, has_settlements, instructions.len())
                        .ok_or(RuntimeSpillError::IdentityOverflow)?;
                    fixed_view_reuses.clear();
                    for operand in &mut rewritten.operands {
                        let reg_idx = operand.virtual_register.0 as usize;
                        let Some(&s_idx_u32) = victim_to_spill.get(reg_idx) else {
                            continue;
                        };
                        if s_idx_u32 == u32::MAX
                            || !matches!(
                                operand.access,
                                RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                            )
                        {
                            continue;
                        }
                        let s_idx = s_idx_u32 as usize;
                        let (register, admitted) = &batch[s_idx];
                        if !admitted.retained_uses.is_empty()
                            && admitted
                                .retained_uses
                                .binary_search(&(original_id, operand.operand))
                                .is_ok()
                        {
                            continue;
                        }
                        if let Some(view) = operand.fixed_view
                            && let Some(&(_, _, existing)) = fixed_view_reuses.iter().find(
                                |&&(existing_spill, existing_view, _)| {
                                    existing_spill == s_idx && existing_view == view
                                },
                            )
                        {
                            foreign_inputs.rebind(rewritten.kind, operand, existing);
                            continue;
                        }
                        let block_dedicated_ties =
                            admitted.dedicated_tie_uses.block_slice(block_index);
                        let dedicated = !block_dedicated_ties.is_empty()
                            && block_dedicated_ties
                                .binary_search(&(instruction_index, operand.operand))
                                .is_ok();
                        let load_slot = admitted
                            .assignment
                            .load_slot(block_index, instruction_index);
                        let before_len = instructions.len();
                        let reloaded = reload_for_use(
                            admitted,
                            load_slot,
                            *register,
                            admitted.shared_reload[block_index]
                                && operand.fixed_view.is_none()
                                && !dedicated,
                            &mut open_reloads[s_idx],
                            virtual_registers,
                            &mut instructions,
                            &mut next_instruction,
                            &mut next_register,
                        )?;
                        if load_slot != admitted.assignment.private
                            && instructions.len() > before_len
                        {
                            reused_reloads[s_idx]
                                .entry_mut(load_slot)
                                .push((block_index, instructions[before_len].id));
                        }
                        if let Some(view) = operand.fixed_view {
                            fixed_view_reuses.push((s_idx, view, reloaded));
                        }
                        foreign_inputs.rebind(rewritten.kind, operand, reloaded);
                    }
                    let emitted_pos = instructions.len();
                    push_position(&mut positions, has_settlements, emitted_pos)
                        .ok_or(RuntimeSpillError::IdentityOverflow)?;
                    instructions.push(rewritten);
                    while close_cursor < span_close_events.len()
                        && span_close_events[close_cursor].0 == instruction_index
                    {
                        open_reloads[span_close_events[close_cursor].1] = None;
                        close_cursor += 1;
                    }
                    while after_cursor < after_defs.len()
                        && after_defs[after_cursor].0 == instruction_index
                    {
                        let (_, s_idx, def_idx) = after_defs[after_cursor];
                        after_cursor += 1;
                        let admitted = &batch[s_idx].1;
                        let definition = &admitted.definitions[def_idx];
                        let stored = match definition.position {
                            super::StoragePosition::AfterUseDef { operand, .. } => instructions
                                [emitted_pos]
                                .operand(operand)
                                .map(|operand| operand.virtual_register)
                                .ok_or(RuntimeSpillError::SourceMismatch)?,
                            super::StoragePosition::AfterInstruction(_) | super::StoragePosition::BlockStart => definition.register,
                        };
                        let store_slot = admitted.assignment.store_slot(def_idx);
                        if is_redundant_immediate_spill_store(
                            admitted,
                            store_slot,
                            stored,
                            &instructions,
                        ) {
                            if store_slot != admitted.assignment.private {
                                if let Some(last) = instructions.last() {
                                    reused_boundaries[s_idx]
                                        .entry_mut(store_slot)
                                        .push(last.id);
                                } else {
                                    reused_block_start_boundaries[s_idx]
                                        .entry_mut(store_slot)
                                        .push(block_index);
                                }
                            }
                            continue;
                        }
                        let store = admission::store(
                            admitted,
                            store_slot,
                            stored,
                            &mut next_instruction,
                            &mut next_register,
                        )?;
                        let (registers, sequence) = store.into_streams();
                        if store_slot != admitted.assignment.private {
                            let entry = reused_boundaries[s_idx].entry_mut(store_slot);
                            for emitted in &sequence {
                                entry.push(emitted.id);
                            }
                        }
                        virtual_registers.extend(registers);
                        instructions.extend(sequence);
                    }
                }
                // Anchor `ClaimCompletion` settlements at the pre-terminator gap
                // before any end-of-block reloads are inserted.
                push_position(&mut boundaries, has_settlements, instructions.len())
                    .ok_or(RuntimeSpillError::IdentityOverflow)?;
                // Share one unpinned reload per spilled victim across terminator
                // operands and all outgoing successor edges of the block. Emitting
                // separate reloads per outgoing edge makes both reload registers
                // live at the terminator and interfere whenever the two successors
                // later merge into one `SameHomeComponent` (`UnsupportedEdgeTransfer`).
                let mut end_of_block_shared: Vec<Option<VirtualRegisterId>> =
                    vec![None; batch.len()];
                let mut end_of_block_reload =
                    |s_idx: usize, share: bool| -> Result<VirtualRegisterId, RuntimeSpillError> {
                        let (register, admitted) = &batch[s_idx];
                        let load_slot = admitted.assignment.end_of_block_slot(block_index);
                        let before_len = instructions.len();
                        let mut unshared = None;
                        let reload_slot = if share {
                            &mut end_of_block_shared[s_idx]
                        } else {
                            &mut unshared
                        };
                        let reloaded = reload_for_use(
                            admitted,
                            load_slot,
                            *register,
                            share,
                            reload_slot,
                            virtual_registers,
                            &mut instructions,
                            &mut next_instruction,
                            &mut next_register,
                        )?;
                        if load_slot != admitted.assignment.private
                            && instructions.len() > before_len
                        {
                            reused_reloads[s_idx]
                                .entry_mut(load_slot)
                                .push((block_index, instructions[before_len].id));
                        }
                        Ok(reloaded)
                    };
                fixed_view_reuses.clear();
                for operand in &mut super::control_mut(&mut terminator).operands {
                    if operand.access != RegisterOperandAccess::Use {
                        continue;
                    }
                    if let Some(&s_idx_u32) = victim_to_spill.get(operand.virtual_register.0 as usize)
                        && s_idx_u32 != u32::MAX
                    {
                        let s_idx = s_idx_u32 as usize;
                        if let Some(view) = operand.fixed_view {
                            if let Some(&(_, _, existing)) = fixed_view_reuses.iter().find(
                                |&&(existing_spill, existing_view, _)| {
                                    existing_spill == s_idx && existing_view == view
                                },
                            ) {
                                operand.virtual_register = existing;
                                continue;
                            }
                            let reloaded = end_of_block_reload(s_idx, false)?;
                            fixed_view_reuses.push((s_idx, view, reloaded));
                            operand.virtual_register = reloaded;
                        } else {
                            operand.virtual_register = end_of_block_reload(s_idx, true)?;
                        }
                    }
                }
                for successor in super::control_successors_mut(&mut terminator)
                    .into_iter()
                    .flatten()
                {
                    for binding in &mut successor.bindings {
                        if let SelectedValueTransport::Registers { argument, .. } =
                            &mut binding.transport
                            && let Some(&s_idx) = victim_to_spill.get(argument.0 as usize)
                            && s_idx != u32::MAX
                        {
                            *argument = end_of_block_reload(s_idx as usize, true)?;
                        }
                    }
                    for binding in &mut successor.structural_bindings {
                        if let SelectedStructuralTransport::ScalarReference { base, .. }
                        | SelectedStructuralTransport::Address { base, .. } =
                            &mut binding.transport
                            && let selected_instructions::SelectedAddressBase::Register(reg) = *base
                            && let Some(&s_idx) = victim_to_spill.get(reg.0 as usize)
                            && s_idx != u32::MAX
                        {
                            let reloaded = end_of_block_reload(s_idx as usize, true)?;
                            *base = selected_instructions::SelectedAddressBase::Register(reloaded);
                        }
                    }
                    if let Some(case) = &mut successor.structural_case {
                        if let selected_instructions::SelectedCaseDispatchSource::Borrowed {
                            pointer,
                            ..
                        } = &mut case.source
                            && let Some(&s_idx) = victim_to_spill.get(pointer.0 as usize)
                            && s_idx != u32::MAX
                        {
                            *pointer = end_of_block_reload(s_idx as usize, true)?;
                        }
                        for payload in &mut case.payloads {
                            if let SelectedCasePayloadTransport::Registers { argument, .. } =
                                &mut payload.transport
                                && let Some(&s_idx) = victim_to_spill.get(argument.0 as usize)
                                && s_idx != u32::MAX
                            {
                                *argument = end_of_block_reload(s_idx as usize, true)?;
                            }
                        }
                    }
                }
                push_position(&mut positions, has_settlements, instructions.len())
                    .ok_or(RuntimeSpillError::IdentityOverflow)?;
                if has_settlements {
                    remap(boundary_settlements, &boundaries, &positions, block_id)
                        .ok_or(RuntimeSpillError::SourceMismatch)?;
                }
                blocks.replace_block_contents(block_index, instructions, terminator);
            }
            Ok(())
        },
    )?;
    foreign_inputs
        .apply(&mut transformed.functions[function_index])
        .ok_or(RuntimeSpillError::SourceMismatch)?;
    // Verify every reload from a shared (non-private) spill slot against that
    // spill's own write boundaries before returning the batch-rewritten plan.
    let verifier = crate::allocation::invariants::SpillReloadVerifier::new(
        &transformed.functions[function_index],
    );
    for ((spill_reloads, spill_boundaries), spill_block_starts) in reused_reloads
        .iter()
        .zip(&reused_boundaries)
        .zip(&reused_block_start_boundaries)
    {
        for (slot, reloads) in &spill_reloads.entries {
            let boundaries = spill_boundaries.get(*slot);
            let block_start_boundaries = spill_block_starts.get(*slot);
            verifier
                .verify(*slot, boundaries, block_start_boundaries, reloads)
                .map_err(|_| RuntimeSpillError::ClobberedSpillReload)?;
        }
    }
    Ok(transformed)
}

// Stay on a linear scan up to 16 entries before promoting to an open-addressed
// table, avoiding hash-bucket allocation for the common small-block case.
const INLINE_SLOT_ENTRY_LIMIT: usize = 16;
const EMPTY_SLOT: u32 = u32::MAX;

struct SlotEntryTable<T> {
    entries: Vec<(LocalStorageSlotId, Vec<T>)>,
    buckets: Vec<u32>, // Empty while `entries.len() <= INLINE_SLOT_ENTRY_LIMIT`; power-of-two linear-probing index thereafter.
}

impl<T> SlotEntryTable<T> {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
            buckets: Vec::new(),
        }
    }

    fn slot_hash(slot: LocalStorageSlotId) -> usize {
        use std::hash::{Hash, Hasher};

        struct FnvHasher(u64);
        impl Hasher for FnvHasher {
            fn finish(&self) -> u64 {
                self.0
            }
            fn write(&mut self, bytes: &[u8]) {
                for &byte in bytes {
                    self.0 ^= u64::from(byte);
                    self.0 = self.0.wrapping_mul(0x0000_0100_0000_01B3);
                }
            }
        }
        let mut hasher = FnvHasher(0xCBF2_9CE4_8422_2325);
        slot.hash(&mut hasher);
        hasher.finish() as usize
    }

    fn position(&self, slot: LocalStorageSlotId) -> Option<usize> {
        if self.buckets.is_empty() {
            return self
                .entries
                .iter()
                .position(|(existing, _)| *existing == slot);
        }
        let mask = self.buckets.len() - 1;
        let mut probe = Self::slot_hash(slot) & mask;
        loop {
            let entry_slot = self.buckets[probe];
            if entry_slot == EMPTY_SLOT {
                return None;
            }
            let entry_index = entry_slot as usize;
            if self.entries[entry_index].0 == slot {
                return Some(entry_index);
            }
            probe = (probe + 1) & mask;
        }
    }

    fn rebuild_buckets(&mut self, table_size: usize) {
        self.buckets.clear();
        self.buckets.resize(table_size, EMPTY_SLOT);
        let mask = table_size - 1;
        for (entry_index, (slot, _)) in self.entries.iter().enumerate() {
            let entry_slot =
                u32::try_from(entry_index).expect("slot entry table exceeded u32 limit");
            assert!(
                entry_slot != EMPTY_SLOT,
                "slot entry table exceeded u32 limit"
            );
            let mut probe = Self::slot_hash(*slot) & mask;
            while self.buckets[probe] != EMPTY_SLOT {
                probe = (probe + 1) & mask;
            }
            self.buckets[probe] = entry_slot;
        }
    }

    fn entry_mut(&mut self, slot: LocalStorageSlotId) -> &mut Vec<T> {
        if let Some(position) = self.position(slot) {
            return &mut self.entries[position].1;
        }
        let entry_index = self.entries.len();
        self.entries.push((slot, Vec::new()));
        if self.buckets.is_empty() {
            if self.entries.len() > INLINE_SLOT_ENTRY_LIMIT {
                self.rebuild_buckets((self.entries.len() * 2).next_power_of_two());
            }
        } else {
            if self.entries.len() * 2 >= self.buckets.len() {
                self.rebuild_buckets(self.buckets.len() * 2);
            } else {
                let entry_slot =
                    u32::try_from(entry_index).expect("slot entry table exceeded u32 limit");
                assert!(
                    entry_slot != EMPTY_SLOT,
                    "slot entry table exceeded u32 limit"
                );
                let mask = self.buckets.len() - 1;
                let mut probe = Self::slot_hash(slot) & mask;
                while self.buckets[probe] != EMPTY_SLOT {
                    probe = (probe + 1) & mask;
                }
                self.buckets[probe] = entry_slot;
            }
        }
        &mut self.entries[entry_index].1
    }

    fn get(&self, slot: LocalStorageSlotId) -> &[T] {
        self.position(slot)
            .map(|position| self.entries[position].1.as_slice())
            .unwrap_or(&[])
    }
}

struct UseReloadLookup {
    entries: Vec<(
        selected_instructions::SelectedInstructionId,
        VirtualRegisterId,
    )>,
    buckets: Vec<u32>, // Empty while `entries.len() <= INLINE_SLOT_ENTRY_LIMIT`; power-of-two linear-probing index thereafter.
}

impl UseReloadLookup {
    fn new() -> Self {
        Self {
            entries: Vec::new(),
            buckets: Vec::new(),
        }
    }

    fn id_hash(id: selected_instructions::SelectedInstructionId) -> usize {
        (id.0 as usize).wrapping_mul(0x9E37_79B9_7F4A_7C15usize) >> 16
    }

    fn rebuild_buckets(&mut self, table_size: usize) {
        self.buckets.clear();
        self.buckets.resize(table_size, EMPTY_SLOT);
        let mask = table_size - 1;
        for (entry_index, &(id, _)) in self.entries.iter().enumerate() {
            let entry_slot =
                u32::try_from(entry_index).expect("use reload lookup exceeded u32 limit");
            assert!(
                entry_slot != EMPTY_SLOT,
                "use reload lookup exceeded u32 limit"
            );
            let mut probe = Self::id_hash(id) & mask;
            while self.buckets[probe] != EMPTY_SLOT {
                probe = (probe + 1) & mask;
            }
            self.buckets[probe] = entry_slot;
        }
    }

    fn record_if_new(
        &mut self,
        id: selected_instructions::SelectedInstructionId,
        reloaded: VirtualRegisterId,
    ) {
        if self
            .entries
            .last()
            .is_some_and(|&(last_id, _)| last_id == id)
        {
            return;
        }
        let entry_index = self.entries.len();
        self.entries.push((id, reloaded));
        if self.buckets.is_empty() {
            if self.entries.len() > INLINE_SLOT_ENTRY_LIMIT {
                self.rebuild_buckets((self.entries.len() * 2).next_power_of_two());
            }
        } else if self.entries.len() * 2 >= self.buckets.len() {
            self.rebuild_buckets(self.buckets.len() * 2);
        } else {
            let entry_slot =
                u32::try_from(entry_index).expect("use reload lookup exceeded u32 limit");
            assert!(
                entry_slot != EMPTY_SLOT,
                "use reload lookup exceeded u32 limit"
            );
            let mask = self.buckets.len() - 1;
            let mut probe = Self::id_hash(id) & mask;
            while self.buckets[probe] != EMPTY_SLOT {
                probe = (probe + 1) & mask;
            }
            self.buckets[probe] = entry_slot;
        }
    }

    fn get(&self, id: selected_instructions::SelectedInstructionId) -> Option<VirtualRegisterId> {
        if self.buckets.is_empty() {
            return self
                .entries
                .iter()
                .find(|&&(existing, _)| existing == id)
                .map(|&(_, reg)| reg);
        }
        let mask = self.buckets.len() - 1;
        let mut probe = Self::id_hash(id) & mask;
        loop {
            let entry_slot = self.buckets[probe];
            if entry_slot == EMPTY_SLOT {
                return None;
            }
            let (existing, reg) = self.entries[entry_slot as usize];
            if existing == id {
                return Some(reg);
            }
            probe = (probe + 1) & mask;
        }
    }
}

struct BlockStructuralUseIndex {
    offsets: Vec<u32>, // CSR offsets into `indices`, length `block_count + 1` (empty when there are no structural uses).
    indices: Vec<u32>, // Indices into `admitted.structural_uses` grouped by block.
    needs_use_reloads: Vec<bool>, // True for blocks where a non-dedicated structural use reads from `use_reloads`.
}

impl BlockStructuralUseIndex {
    fn build(admitted: &RuntimeSpillDerivation<'_>) -> Self {
        let block_count = admitted.block_count;
        let structural_uses = &admitted.structural_uses;
        if structural_uses.is_empty() {
            return Self {
                offsets: Vec::new(),
                indices: Vec::new(),
                needs_use_reloads: Vec::new(),
            };
        }
        let mut offsets = vec![0u32; block_count + 1];
        let mut needs_use_reloads = vec![false; block_count];
        for pending in structural_uses {
            if pending.block < block_count {
                offsets[pending.block + 1] += 1;
                if !pending.dedicated_reload {
                    needs_use_reloads[pending.block] = true;
                }
            }
        }
        for block_index in 0..block_count {
            offsets[block_index + 1] += offsets[block_index];
        }
        let mut cursors = offsets[..block_count].to_vec();
        let mut indices = vec![0u32; offsets[block_count] as usize];
        for (use_index, pending) in structural_uses.iter().enumerate() {
            if pending.block < block_count {
                let slot = cursors[pending.block] as usize;
                indices[slot] = use_index as u32;
                cursors[pending.block] += 1;
            }
        }
        Self {
            offsets,
            indices,
            needs_use_reloads,
        }
    }

    fn needs_use_reloads(&self, block_index: usize) -> bool {
        self.needs_use_reloads
            .get(block_index)
            .copied()
            .unwrap_or(false)
    }

    fn indices_for_block(&self, block_index: usize) -> &[u32] {
        if self.offsets.is_empty() || block_index + 1 >= self.offsets.len() {
            return &[];
        }
        &self.indices[self.offsets[block_index] as usize..self.offsets[block_index + 1] as usize]
    }
}

/// Apply an already-derived runtime spill in place on an owned
/// `SelectedInstructionPlan`, avoiding `Arc` cloning of `SelectedFunctionContracts`
/// and unchanged `SelectedInstruction`s when the caller holds the unique reference.
pub(crate) fn apply_runtime_spill(
    mut transformed: selected_instructions::SelectedInstructionPlan,
    function_index: usize,
    register: VirtualRegisterId,
    admitted: RuntimeSpillDerivation<'_>,
) -> Result<selected_instructions::SelectedInstructionPlan, RuntimeSpillError> {
    let private_slot = admitted.assignment.private;
    let mut reused_boundaries: SlotEntryTable<selected_instructions::SelectedInstructionId> =
        SlotEntryTable::new();
    let mut reused_block_start_boundaries: SlotEntryTable<usize> = SlotEntryTable::new();
    let mut reused_reloads: SlotEntryTable<(usize, selected_instructions::SelectedInstructionId)> =
        SlotEntryTable::new();
    let mut foreign_inputs = super::super::ForeignInputs::default();
    transformed
        .functions
        .function_parts_mut(
            function_index,
            |local_storage_slots, virtual_registers, boundary_settlements, blocks| -> Result<(), RuntimeSpillError> {
                if admitted.assignment.declares_private {
                    let (byte_size, alignment) = admitted.width.slot_shape();
                    local_storage_slots.push(SelectedLocalStorageSlot {
                        id: admitted.assignment.private,
                        byte_size,
                        alignment,
                        reason: match admitted.assignment.private {
                            LocalStorageSlotId::Spill { register } => {
                                selected_instructions::StackSlotReason::RegisterSpill(register)
                            }
                            LocalStorageSlotId::InvocationResult { .. }
                            | LocalStorageSlotId::InvocationArgument { .. }
                            | LocalStorageSlotId::StructuralParameter { .. }
                            | LocalStorageSlotId::StructuralBlockParameter { .. }
                            | LocalStorageSlotId::Structural { .. }
                            | LocalStorageSlotId::StructuralCallArgument { .. }
                            | LocalStorageSlotId::EdgeSnapshot { .. }
                            | LocalStorageSlotId::Boundary { .. }
                            | LocalStorageSlotId::BoundaryResult { .. }
                            | LocalStorageSlotId::WideScalar { .. }
                            | LocalStorageSlotId::WideScratch { .. }
                            | LocalStorageSlotId::Inlined { .. } => {
                                return Err(RuntimeSpillError::UnsupportedValue);
                            }
                        },
                    });
                }
                let mut next_instruction = admitted.first_instruction;
                let mut next_register = admitted.first_register;
                let allow_same_slot_elision = admitted.bits_conversion.is_none()
                    && admitted.width == SpillWidth::Word
                    && !admitted.has_established_store_retains;
                let mut preheader_reloads: Vec<(
                    usize,
                    LocalStorageSlotId,
                    Vec<SelectedInstruction>,
                )> = Vec::new();
                let mut block_hoisted_vreg: Vec<Option<VirtualRegisterId>> = Vec::new();
                if !admitted.hoisted_loop_reloads.is_empty() {
                    block_hoisted_vreg.resize(admitted.block_count, None);
                    for hoist in &admitted.hoisted_loop_reloads {
                        let load_slot = admitted.assignment.end_of_block_slot(hoist.preheader_block);
                        let reload = admission::reload(
                            &admitted,
                            load_slot,
                            register,
                            &mut next_instruction,
                            &mut next_register,
                        )?;
                        let reloaded_vreg = reload.reload_register.id;
                        let (registers, sequence) = reload.into_streams();
                        virtual_registers.extend(registers);
                        for &member in &hoist.member_blocks {
                            block_hoisted_vreg[member] = Some(reloaded_vreg);
                        }
                        preheader_reloads.push((
                            hoist.preheader_block,
                            load_slot,
                            sequence.into_iter().collect(),
                        ));
                    }
                }
                let self_pass_by_block = if admitted.self_pass_edges.is_empty() {
                    Vec::new()
                } else {
                    let mut table = vec![u32::MAX; admitted.block_count];
                    for (edge_index, edge) in admitted.self_pass_edges.iter().enumerate() {
                        if edge.block_index < table.len() && table[edge.block_index] == u32::MAX {
                            table[edge.block_index] = edge_index as u32;
                        }
                    }
                    table
                };
                let block_has_elision = if allow_same_slot_elision
                    && !admitted.assignment.elided_instructions.is_empty()
                {
                    let mut flags = vec![false; admitted.block_count];
                    for &(block, _) in &admitted.assignment.elided_instructions {
                        if block < flags.len() {
                            flags[block] = true;
                        }
                    }
                    flags
                } else {
                    Vec::new()
                };
                let block_has_preheader = if preheader_reloads.is_empty() {
                    Vec::new()
                } else {
                    let mut flags = vec![false; admitted.block_count];
                    for &(preheader, _, _) in &preheader_reloads {
                        if preheader < flags.len() {
                            flags[preheader] = true;
                        }
                    }
                    flags
                };
                let block_has_definition = if admitted.definitions.is_empty() {
                    Vec::new()
                } else {
                    let mut flags = vec![false; admitted.block_count];
                    for definition in &admitted.definitions {
                        if definition.block_index < flags.len() {
                            flags[definition.block_index] = true;
                        }
                    }
                    flags
                };
                let structural_use_index = BlockStructuralUseIndex::build(&admitted);
                for block_index in 0..admitted.block_count {
                    let self_pass = self_pass_by_block
                        .get(block_index)
                        .copied()
                        .filter(|&edge_index| edge_index != u32::MAX)
                        .map(|edge_index| &admitted.self_pass_edges[edge_index as usize]);
                    let has_block_elision = block_has_elision
                        .get(block_index)
                        .copied()
                        .unwrap_or(false);
                    let has_preheader_hoist = block_has_preheader
                        .get(block_index)
                        .copied()
                        .unwrap_or(false);
                    let has_definition = block_has_definition
                        .get(block_index)
                        .copied()
                        .unwrap_or(false);
                    if self_pass.is_none()
                        && !has_block_elision
                        && !has_preheader_hoist
                        && admitted.use_blocks.binary_search(&block_index).is_err()
                        && !has_definition
                    {
                        continue;
                    }
                    let block_hoist_vreg = block_hoisted_vreg.get(block_index).copied().flatten();
                    let retain_end_of_block = admitted
                        .retained_end_of_block
                        .get(block_index)
                        .copied()
                        .unwrap_or(false);
                    let shared = admitted.shared_reload[block_index];
                    let mut open_reload = None;
                    let needs_use_reloads = structural_use_index.needs_use_reloads(block_index);
                    let mut use_reloads = UseReloadLookup::new();
                    let (block_id, old_instructions, mut terminator) =
                        blocks.take_block_contents(block_index);
                    let terminator_id = super::control(&terminator).0.id;
                    let old_len = old_instructions.len();
                    let has_settlements = boundary_settlements
                        .iter()
                        .any(|settlement| settlement.block == block_id);
                    let mut instructions = Vec::with_capacity(old_len + 8);
                    let cap = usize::from(has_settlements) * (old_len + 1);
                    let (mut boundaries, mut positions) =
                        (Vec::with_capacity(cap), Vec::with_capacity(cap));
                    let block_removed = self_pass
                        .map(|edge| edge.removed_instructions.as_slice())
                        .unwrap_or(&[]);
                    let block_elided: Vec<selected_instructions::SelectedInstructionId> =
                        if allow_same_slot_elision && !has_settlements && has_block_elision {
                            admitted
                                .assignment
                                .elided_instructions
                                .iter()
                                .filter_map(|&(elided_block, id)| (elided_block == block_index).then_some(id))
                                .collect()
                        } else {
                            Vec::new()
                        };
                    let mut block_start_store_id = None;
                    for (definition_index, definition) in
                        admitted
                            .definitions
                            .iter()
                            .enumerate()
                            .filter(|(_, definition)| {
                                definition.block_index == block_index
                                    && matches!(
                                        definition.position,
                                        super::StoragePosition::BlockStart
                                    )
                            })
                    {
                        let store_slot = admitted.assignment.store_slot(definition_index);
                        let store = admission::store(
                            &admitted,
                            store_slot,
                            definition.register,
                            &mut next_instruction,
                            &mut next_register,
                        )?;
                        let emitted_store_id = store.store.id;
                        block_start_store_id.get_or_insert(emitted_store_id);
                        // An indirect result pointer arrives in a fixed ABI register.
                        // Its first copy can disappear when this store takes over
                        // the same spill slot or a self-pass copy chain is removed.
                        // Keep the pointer's place and offset anchored to the store.
                        if definition.register == register
                            && let VirtualRegisterOrigin::AbiTransport { instruction, .. } =
                                &mut virtual_registers[register.0 as usize].origin
                            && ((allow_same_slot_elision
                                && admitted
                                    .assignment
                                    .elided_instructions
                                    .iter()
                                    .any(|&(_, removed)| removed == *instruction))
                                || admitted
                                    .self_pass_edges
                                    .iter()
                                    .any(|edge| edge.removed_instructions.contains(instruction)))
                        {
                            *instruction = emitted_store_id;
                        }
                        let (registers, sequence) = store.into_streams();
                        if store_slot != private_slot {
                            let entry = reused_boundaries.entry_mut(store_slot);
                            for emitted in &sequence {
                                entry.push(emitted.id);
                            }
                        }
                        virtual_registers.extend(registers);
                        instructions.extend(sequence);
                    }
                    let mut window_has_interior = true;
                    let active_window = if has_settlements
                        || !block_removed.is_empty()
                        || !block_elided.is_empty()
                        || old_len == 0
                    {
                        if old_len == 0 {
                            None
                        } else {
                            Some((0usize, old_len - 1))
                        }
                    } else {
                        let mut window = admitted.register_instruction_spans[block_index]
                            .as_tuple()
                            .map(|(span_start, span_end, interior)| {
                                window_has_interior = interior;
                                (span_start, span_end)
                            });
                        for (definition, &anchor_slot) in admitted
                            .definitions
                            .iter()
                            .zip(&admitted.definition_anchors)
                        {
                            if definition.block_index != block_index {
                                continue;
                            }
                            if let Some(anchor_index) =
                                super::derivation::decode_definition_anchor(anchor_slot)
                            {
                                window = Some(match window {
                                    Some((span_start, span_end)) => {
                                        if anchor_index != span_start && anchor_index != span_end {
                                            window_has_interior = true;
                                        }
                                        (span_start.min(anchor_index), span_end.max(anchor_index))
                                    }
                                    None => {
                                        window_has_interior = false;
                                        (anchor_index, anchor_index)
                                    }
                                });
                            }
                        }
                        window
                    };
                    let mut old_iter = old_instructions.into_iter();
                    if let Some((active_start, active_end)) = active_window {
                        if active_start > 0 {
                            instructions.extend(old_iter.by_ref().take(active_start));
                        }
                        let has_retained_uses = !admitted.retained_uses.is_empty();
                        let block_dedicated_ties =
                            admitted.dedicated_tie_uses.block_slice(block_index);
                        let has_dedicated_ties = !block_dedicated_ties.is_empty();
                        let block_span_closes = admitted.span_closes.block_slice(block_index);
                        let has_span_closes = !block_span_closes.is_empty();
                        let mut span_close_cursor = 0usize;
                        let block_after_defs: Vec<(
                            selected_instructions::SelectedInstructionId,
                            usize,
                        )> = admitted
                            .definitions
                            .iter()
                            .enumerate()
                            .filter_map(|(definition_index, definition)| {
                                if definition.block_index != block_index {
                                    return None;
                                }
                                match definition.position {
                                    super::StoragePosition::AfterInstruction(anchor)
                                    | super::StoragePosition::AfterUseDef {
                                        instruction: anchor,
                                        ..
                                    } => Some((anchor, definition_index)),
                                    super::StoragePosition::BlockStart => None,
                                }
                            })
                            .collect();
                        let mut rewrite_instruction =
                            |instruction_index: usize,
                             mut rewritten: selected_instructions::SelectedInstruction,
                             open_reload: &mut Option<VirtualRegisterId>,
                             span_close_cursor: &mut usize,
                             virtual_registers: &mut Vec<VirtualRegister>,
                             instructions: &mut Vec<selected_instructions::SelectedInstruction>,
                             next_instruction: &mut u32,
                             next_register: &mut u32|
                             -> Result<(), RuntimeSpillError> {
                                let original_id = rewritten.id;
                                let closes_at_index = |cursor: &mut usize| -> bool {
                                    while *cursor < block_span_closes.len()
                                        && block_span_closes[*cursor] < instruction_index
                                    {
                                        *cursor += 1;
                                    }
                                    block_span_closes.get(*cursor).copied()
                                        == Some(instruction_index)
                                };
                                if block_removed.contains(&original_id)
                                    || block_elided.contains(&original_id)
                                {
                                    let is_elided = block_elided.contains(&original_id);
                                    if !block_after_defs.is_empty() {
                                        for &(anchor, definition_index) in &block_after_defs {
                                            if anchor != original_id {
                                                continue;
                                            }
                                            if !is_elided
                                                || !admitted
                                                    .assignment
                                                    .elided_stores
                                                    .contains(&definition_index)
                                            {
                                                return Err(RuntimeSpillError::SourceMismatch);
                                            }
                                            let store_slot =
                                                admitted.assignment.store_slot(definition_index);
                                            if store_slot != private_slot {
                                                if let Some(last) = instructions.last() {
                                                    reused_boundaries
                                                        .entry_mut(store_slot)
                                                        .push(last.id);
                                                } else {
                                                    reused_block_start_boundaries
                                                        .entry_mut(store_slot)
                                                        .push(block_index);
                                                }
                                            }
                                        }
                                    }
                                    if has_span_closes
                                        && open_reload.is_some()
                                        && closes_at_index(span_close_cursor)
                                    {
                                        *open_reload = None;
                                    }
                                    return Ok(());
                                }
                                push_position(&mut boundaries, has_settlements, instructions.len())
                                    .ok_or(RuntimeSpillError::IdentityOverflow)?;
                                let mut fixed_view_reuses: Vec<(RegisterViewId, VirtualRegisterId)> =
                                    Vec::new();
                                for operand in &mut rewritten.operands {
                                    if operand.virtual_register != register
                                        || (has_retained_uses
                                            && admitted
                                                .retained_uses
                                                .binary_search(&(original_id, operand.operand))
                                                .is_ok())
                                        || !matches!(
                                            operand.access,
                                            RegisterOperandAccess::Use
                                                | RegisterOperandAccess::UseDef
                                        )
                                    {
                                        continue;
                                    }
                                    if let Some(view) = operand.fixed_view
                                        && let Some(&(_, existing)) = fixed_view_reuses
                                            .iter()
                                            .find(|&&(existing_view, _)| existing_view == view)
                                    {
                                        foreign_inputs.rebind(rewritten.kind, operand, existing);
                                        continue;
                                    }
                                    let dedicated = has_dedicated_ties
                                        && block_dedicated_ties
                                            .binary_search(&(instruction_index, operand.operand))
                                            .is_ok();
                                    if let Some(hoisted_vreg) = block_hoist_vreg
                                        && operand.fixed_view.is_none()
                                        && !dedicated
                                        && operand.access == RegisterOperandAccess::Use
                                    {
                                        foreign_inputs.rebind(rewritten.kind, operand, hoisted_vreg);
                                        continue;
                                    }
                                    let load_slot = admitted
                                        .assignment
                                        .load_slot(block_index, instruction_index);
                                    let before_len = instructions.len();
                                    let reloaded = reload_for_use(
                                        &admitted,
                                        load_slot,
                                        register,
                                        shared && operand.fixed_view.is_none() && !dedicated,
                                        open_reload,
                                        virtual_registers,
                                        instructions,
                                        next_instruction,
                                        next_register,
                                    )?;
                                    if load_slot != private_slot && instructions.len() > before_len
                                    {
                                        reused_reloads
                                            .entry_mut(load_slot)
                                            .push((block_index, instructions[before_len].id));
                                    }
                                    if needs_use_reloads {
                                        use_reloads.record_if_new(original_id, reloaded);
                                    }
                                    if let Some(view) = operand.fixed_view {
                                        fixed_view_reuses.push((view, reloaded));
                                    }
                                    foreign_inputs.rebind(rewritten.kind, operand, reloaded);
                                }
                                push_position(&mut positions, has_settlements, instructions.len())
                                    .ok_or(RuntimeSpillError::IdentityOverflow)?;
                                instructions.push(rewritten);
                                if has_span_closes
                                    && open_reload.is_some()
                                    && closes_at_index(span_close_cursor)
                                {
                                    *open_reload = None;
                                }
                                if !block_after_defs.is_empty() {
                                    for &(anchor, definition_index) in &block_after_defs {
                                        if anchor != original_id {
                                            continue;
                                        }
                                        let definition = &admitted.definitions[definition_index];
                                        let store_slot =
                                            admitted.assignment.store_slot(definition_index);
                                        if allow_same_slot_elision
                                            && !has_settlements
                                            && admitted
                                                .assignment
                                                .elided_stores
                                                .contains(&definition_index)
                                        {
                                            if store_slot != private_slot {
                                                if let Some(last) = instructions.last() {
                                                    reused_boundaries
                                                        .entry_mut(store_slot)
                                                        .push(last.id);
                                                } else {
                                                    reused_block_start_boundaries
                                                        .entry_mut(store_slot)
                                                        .push(block_index);
                                                }
                                            }
                                            continue;
                                        }
                                        let stored = match definition.position {
                                            super::StoragePosition::AfterUseDef {
                                                operand, ..
                                            } => instructions
                                                .last()
                                                .and_then(|emitted| emitted.operand(operand))
                                                .map(|operand| operand.virtual_register)
                                                .ok_or(RuntimeSpillError::SourceMismatch)?,
                                            super::StoragePosition::AfterInstruction(_) | super::StoragePosition::BlockStart => definition.register,
                                        };
                                        if is_redundant_immediate_spill_store(
                                            &admitted,
                                            store_slot,
                                            stored,
                                            instructions,
                                        ) {
                                            if store_slot != private_slot {
                                                if let Some(last) = instructions.last() {
                                                    reused_boundaries
                                                        .entry_mut(store_slot)
                                                        .push(last.id);
                                                } else {
                                                    reused_block_start_boundaries
                                                        .entry_mut(store_slot)
                                                        .push(block_index);
                                                }
                                            }
                                            continue;
                                        }
                                        let store = admission::store(
                                            &admitted,
                                            store_slot,
                                            stored,
                                            next_instruction,
                                            next_register,
                                        )?;
                                        let (registers, sequence) = store.into_streams();
                                        if store_slot != private_slot {
                                            let entry = reused_boundaries.entry_mut(store_slot);
                                            for emitted in &sequence {
                                                entry.push(emitted.id);
                                            }
                                        }
                                        virtual_registers.extend(registers);
                                        instructions.extend(sequence);
                                    }
                                }
                                Ok(())
                            };
                        if !has_settlements && !window_has_interior {
                            let first = old_iter
                                .next()
                                .ok_or(RuntimeSpillError::SourceMismatch)?;
                            rewrite_instruction(
                                active_start,
                                first,
                                &mut open_reload,
                                &mut span_close_cursor,
                                virtual_registers,
                                &mut instructions,
                                &mut next_instruction,
                                &mut next_register,
                            )?;
                            if active_end > active_start {
                                if active_start + 1 < active_end {
                                    instructions
                                        .extend(old_iter.by_ref().take(active_end - active_start - 1));
                                    if has_span_closes && open_reload.is_some() {
                                        while span_close_cursor < block_span_closes.len()
                                            && block_span_closes[span_close_cursor] <= active_start
                                        {
                                            span_close_cursor += 1;
                                        }
                                        if block_span_closes
                                            .get(span_close_cursor)
                                            .is_some_and(|&close_index| close_index < active_end)
                                        {
                                            open_reload = None;
                                        }
                                    }
                                }
                                let last = old_iter
                                    .next()
                                    .ok_or(RuntimeSpillError::SourceMismatch)?;
                                rewrite_instruction(
                                    active_end,
                                    last,
                                    &mut open_reload,
                                    &mut span_close_cursor,
                                    virtual_registers,
                                    &mut instructions,
                                    &mut next_instruction,
                                    &mut next_register,
                                )?;
                            }
                        } else {
                            for instruction_index in active_start..=active_end {
                                let original = old_iter
                                    .next()
                                    .ok_or(RuntimeSpillError::SourceMismatch)?;
                                rewrite_instruction(
                                    instruction_index,
                                    original,
                                    &mut open_reload,
                                    &mut span_close_cursor,
                                    virtual_registers,
                                    &mut instructions,
                                    &mut next_instruction,
                                    &mut next_register,
                                )?;
                            }
                        }
                        instructions.extend(old_iter);
                    } else {
                        instructions.extend(old_iter);
                    }
                    // If any instruction deleted in this block anchored an
                    // entry-live-in `AbiTransport` register (such as an indirect
                    // aggregate-return pointer rebound to `entry_block.instructions[0]`),
                    // re-anchor it to a surviving instruction in this block.
                    if !block_removed.is_empty() || !block_elided.is_empty() {
                        let fallback_anchor = block_start_store_id
                            .or_else(|| instructions.first().map(|inst| inst.id))
                            .unwrap_or(terminator_id);
                        for vreg in virtual_registers.iter_mut() {
                            if vreg.entry_fixed_view.is_some()
                                && let VirtualRegisterOrigin::AbiTransport { instruction, .. } =
                                    &mut vreg.origin
                                && (block_removed.contains(instruction)
                                    || block_elided.contains(instruction))
                            {
                                *instruction = fallback_anchor;
                            }
                        }
                    }
                    // Anchor `ClaimCompletion` settlements at the pre-terminator gap
                    // before any hoisted preheader reloads or end-of-block reloads.
                    push_position(&mut boundaries, has_settlements, instructions.len())
                        .ok_or(RuntimeSpillError::IdentityOverflow)?;
                    if has_preheader_hoist {
                        for (preheader, load_slot, sequence) in &mut preheader_reloads {
                            if *preheader != block_index {
                                continue;
                            }
                            let before_len = instructions.len();
                            instructions.extend(std::mem::take(sequence));
                            if *load_slot != private_slot && instructions.len() > before_len {
                                reused_reloads
                                    .entry_mut(*load_slot)
                                    .push((block_index, instructions[before_len].id));
                            }
                        }
                    }
                    // Share one unpinned end-of-block reload across terminator operands
                    // and all outgoing successor edges of this block so multi-successor
                    // branches feeding a common `SameHomeComponent` diamond never create
                    // two interfering reload registers live at the terminator.
                    let mut end_of_block_shared = None;
                    let mut end_of_block_reload =
                        |register: VirtualRegisterId, share: bool| {
                            let load_slot = admitted.assignment.end_of_block_slot(block_index);
                            let before_len = instructions.len();
                            let mut unshared = None;
                            let reload_slot = if share {
                                &mut end_of_block_shared
                            } else {
                                &mut unshared
                            };
                            let reloaded = reload_for_use(
                                &admitted,
                                load_slot,
                                register,
                                share,
                                reload_slot,
                                virtual_registers,
                                &mut instructions,
                                &mut next_instruction,
                                &mut next_register,
                            )?;
                            if load_slot != private_slot && instructions.len() > before_len {
                                reused_reloads
                                    .entry_mut(load_slot)
                                    .push((block_index, instructions[before_len].id));
                            }
                            Ok(reloaded)
                        };
                    let mut terminator_fixed_view_reuses: Vec<(RegisterViewId, VirtualRegisterId)> =
                        Vec::new();
                    for operand in &mut super::control_mut(&mut terminator).operands {
                        if operand.virtual_register != register
                            || operand.access != RegisterOperandAccess::Use
                        {
                            continue;
                        }
                        if let Some(view) = operand.fixed_view {
                            if let Some(&(_, existing)) = terminator_fixed_view_reuses
                                .iter()
                                .find(|&&(existing_view, _)| existing_view == view)
                            {
                                operand.virtual_register = existing;
                                continue;
                            }
                            let reloaded = end_of_block_reload(register, false)?;
                            terminator_fixed_view_reuses.push((view, reloaded));
                            operand.virtual_register = reloaded;
                            continue;
                        }
                        if retain_end_of_block {
                            continue;
                        }
                        if let Some(hoisted_vreg) = block_hoist_vreg {
                            operand.virtual_register = hoisted_vreg;
                            continue;
                        }
                        operand.virtual_register = end_of_block_reload(register, true)?;
                    }
                    for successor in super::control_successors_mut(&mut terminator)
                        .into_iter()
                        .flatten()
                    {
                        for binding in &mut successor.bindings {
                            if self_pass.is_some()
                                && let SelectedValueTransport::Registers {
                                    argument,
                                    parameter,
                                } = &mut binding.transport
                                && *parameter == register
                            {
                                *argument = register;
                                continue;
                            }
                            if allow_same_slot_elision
                                && !has_settlements
                                && let SelectedValueTransport::Registers {
                                    argument,
                                    parameter,
                                } = &mut binding.transport
                                && let Some(&(_, _, new_arg, _)) = admitted
                                    .assignment
                                    .binding_rewrites
                                    .iter()
                                    .find(|&&(rewrite_block, old_arg, _, param)| {
                                        rewrite_block == block_index
                                            && old_arg == *argument
                                            && param == *parameter
                                    })
                            {
                                *argument = new_arg;
                                continue;
                            }
                            if !matches!(
                                binding.transport,
                                SelectedValueTransport::Registers { argument, .. } if argument == register)
                            {
                                continue;
                            }
                            if retain_end_of_block {
                                continue;
                            }
                            let reloaded = if let Some(hoisted_vreg) = block_hoist_vreg {
                                hoisted_vreg
                            } else {
                                end_of_block_reload(register, true)?
                            };
                            let SelectedValueTransport::Registers { argument, .. } =
                                &mut binding.transport
                            else {
                                unreachable!()
                            };
                            *argument = reloaded;
                        }
                        for (binding_index, binding) in successor.structural_bindings.iter_mut().enumerate() {
                            if let SelectedStructuralTransport::ScalarReference { base, .. }
                            | SelectedStructuralTransport::Address { base, .. } =
                                &mut binding.transport
                                && *base
                                    == selected_instructions::SelectedAddressBase::Register(
                                        register,
                                    )
                            {
                                let reloaded = end_of_block_reload(register, true)?;
                                *base = selected_instructions::SelectedAddressBase::Register(
                                    reloaded,
                                );
                                continue;
                            }
                            let Some(byte_size) =
                                super::stored_transport_size(binding.transport)
                            else {
                                continue;
                            };
                            let SelectedStructuralTransport::WholeValue {
                                argument,
                                source_byte_offset,
                                ..
                            } = &mut binding.transport
                            else {
                                continue;
                            };
                            if *argument != register
                                || successor.psi_edge.is_some_and(|edge| {
                                    admitted
                                        .resident_bindings
                                        .binary_search(&(edge, binding_index))
                                        .is_ok()
                                })
                            {
                                continue;
                            }
                            let Some(pending) = structural_use_index
                                .indices_for_block(block_index)
                                .iter()
                                .map(|&use_index| &admitted.structural_uses[use_index as usize])
                                .find(|pending| {
                                    Some(pending.edge) == successor.psi_edge
                                        && pending.place == binding.semantic.argument.place
                                        && pending.source_byte_offset == *source_byte_offset
                                        && pending.byte_size == byte_size
                                })
                            else {
                                return Err(RuntimeSpillError::SourceMismatch);
                            };
                            let reloaded = if pending.dedicated_reload {
                                end_of_block_reload(register, true)?
                            } else {
                                pending
                                    .loads
                                    .iter()
                                    .try_fold(None, |found: Option<VirtualRegisterId>, load| {
                                        let named = use_reloads
                                            .get(*load)
                                            .ok_or(RuntimeSpillError::SourceMismatch)?;
                                        let Some(existing) = found else {
                                            return Ok(Some(named));
                                        };
                                        if existing == named {
                                            Ok(Some(existing))
                                        } else {
                                            Err(RuntimeSpillError::SourceMismatch)
                                        }
                                    })?
                                    .ok_or(RuntimeSpillError::SourceMismatch)?
                            };
                            *argument = reloaded;
                        }
                        if let Some(case) = &mut successor.structural_case {
                            if let selected_instructions::SelectedCaseDispatchSource::Borrowed {
                                pointer,
                                ..
                            } = &mut case.source
                                && *pointer == register
                            {
                                *pointer = end_of_block_reload(register, true)?;
                            }
                            for payload in &mut case.payloads {
                                if !matches!(
                                    payload.transport,
                                    SelectedCasePayloadTransport::Registers { argument, .. }
                                        if argument == register)
                                {
                                    continue;
                                }
                                let reloaded = end_of_block_reload(register, true)?;
                                let SelectedCasePayloadTransport::Registers { argument, .. } =
                                    &mut payload.transport
                                else {
                                    unreachable!()
                                };
                                *argument = reloaded;
                            }
                        }
                    }
                    push_position(&mut positions, has_settlements, instructions.len())
                        .ok_or(RuntimeSpillError::IdentityOverflow)?;
                    if has_settlements {
                        remap(boundary_settlements, &boundaries, &positions, block_id)
                            .ok_or(RuntimeSpillError::SourceMismatch)?;
                    }
                    blocks.replace_block_contents(block_index, instructions, terminator);
                }
                Ok(())
            },
        )?;
    foreign_inputs
        .apply(&mut transformed.functions[function_index])
        .ok_or(RuntimeSpillError::SourceMismatch)?;
    // Every reload from a shared (non-private) spill slot must be verified not
    // to cross a clobbering write to that slot before we return the plan.
    let verifier = crate::allocation::invariants::SpillReloadVerifier::new(
        &transformed.functions[function_index],
    );
    for (slot, reloads) in &reused_reloads.entries {
        let boundaries = reused_boundaries.get(*slot);
        let block_start_boundaries = reused_block_start_boundaries.get(*slot);
        verifier
            .verify(*slot, boundaries, block_start_boundaries, reloads)
            .map_err(|_| RuntimeSpillError::ClobberedSpillReload)?;
    }
    Ok(transformed)
}

#[cfg(test)]
mod rewrite_lookup_tests {
    use super::{SlotEntryTable, UseReloadLookup};
    use selected_instructions::{LocalStorageSlotId, SelectedInstructionId, VirtualRegisterId};

    #[test]
    fn slot_entry_table_promotes_past_inline_threshold_and_preserves_entries() {
        let mut table: SlotEntryTable<u32> = SlotEntryTable::new();
        for slot_raw in 0u32..40 {
            let slot = LocalStorageSlotId::Spill {
                register: VirtualRegisterId(slot_raw * 3 + 1),
            };
            table.entry_mut(slot).push(slot_raw);
            table.entry_mut(slot).push(slot_raw + 100);
        }
        assert!(!table.buckets.is_empty());
        for slot_raw in 0u32..40 {
            let slot = LocalStorageSlotId::Spill {
                register: VirtualRegisterId(slot_raw * 3 + 1),
            };
            assert_eq!(table.get(slot), &[slot_raw, slot_raw + 100]);
        }
        assert!(
            table
                .get(LocalStorageSlotId::Spill {
                    register: VirtualRegisterId(9999),
                })
                .is_empty()
        );
    }

    #[test]
    fn use_reload_lookup_promotes_and_dedups_consecutive_instruction_ids() {
        let mut lookup = UseReloadLookup::new();
        for raw in 0u32..36 {
            let inst_id = SelectedInstructionId(raw * 5 + 2);
            let reg = VirtualRegisterId(raw + 10);
            lookup.record_if_new(inst_id, reg);
            lookup.record_if_new(inst_id, VirtualRegisterId(raw + 999));
        }
        assert!(!lookup.buckets.is_empty());
        for raw in 0u32..36 {
            assert_eq!(
                lookup.get(SelectedInstructionId(raw * 5 + 2)),
                Some(VirtualRegisterId(raw + 10))
            );
        }
        assert_eq!(lookup.get(SelectedInstructionId(8888)), None);
    }
}
