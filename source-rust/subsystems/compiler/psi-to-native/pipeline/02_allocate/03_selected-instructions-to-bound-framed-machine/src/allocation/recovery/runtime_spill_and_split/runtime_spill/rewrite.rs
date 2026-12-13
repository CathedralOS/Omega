use optimization_core::OptimizationWorkBudget;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::RegisterOperandAccess;
use selected_instructions::{
    LocalStorageSlotId, SelectedCasePayloadTransport, SelectedInstruction,
    SelectedLocalStorageSlot, SelectedStructuralTransport, SelectedValueTransport, VirtualRegister,
    VirtualRegisterId, VirtualRegisterOrigin,
};

use super::{
    BlockDominance, RuntimeSpillDerivation, RuntimeSpillError, RuntimeSpillReceipt,
    RuntimeSpillSpanPolicy, SpillWidth, ValidatedRuntimeSpill, admission, derive_runtime_spill,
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
    let admitted = derive_runtime_spill(
        source,
        function_index,
        register,
        environment,
        span_policy,
        budget,
        dominance,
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
        } if load_slot == store_slot
    ) && candidate_load.operands.first().is_some_and(|op| {
        op.access == RegisterOperandAccess::Def && op.virtual_register == expected_def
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
                            let store = admission::store(
                                admitted,
                                admitted.assignment.store_slot(def_idx),
                                definition.register,
                                &mut next_instruction,
                                &mut next_register,
                            )?;
                            let (registers, sequence) = store.into_streams();
                            virtual_registers.extend(registers);
                            instructions.extend(sequence);
                        } else if let Some(anchor_idx) = admitted.definition_anchors[def_idx] {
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
                for (instruction_index, mut rewritten) in old_instructions.into_iter().enumerate() {
                    let original_id = rewritten.id;
                    push_position(&mut boundaries, has_settlements, instructions.len())
                        .ok_or(RuntimeSpillError::IdentityOverflow)?;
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
                        let block_dedicated_ties =
                            admitted.dedicated_tie_uses.block_slice(block_index);
                        let dedicated = !block_dedicated_ties.is_empty()
                            && block_dedicated_ties
                                .binary_search(&(instruction_index, operand.operand))
                                .is_ok();
                        let reloaded = reload_for_use(
                            admitted,
                            admitted
                                .assignment
                                .load_slot(block_index, instruction_index),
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
                        operand.virtual_register = reloaded;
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
                            _ => definition.register,
                        };
                        let store_slot = admitted.assignment.store_slot(def_idx);
                        if is_redundant_immediate_spill_store(
                            admitted,
                            store_slot,
                            stored,
                            &instructions,
                        ) {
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
                        virtual_registers.extend(registers);
                        instructions.extend(sequence);
                    }
                }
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
                        let mut unshared = None;
                        let reload_slot = if share {
                            &mut end_of_block_shared[s_idx]
                        } else {
                            &mut unshared
                        };
                        reload_for_use(
                            admitted,
                            admitted.assignment.end_of_block_slot(block_index),
                            *register,
                            share,
                            reload_slot,
                            virtual_registers,
                            &mut instructions,
                            &mut next_instruction,
                            &mut next_register,
                        )
                    };
                for operand in &mut super::control_mut(&mut terminator).operands {
                    if operand.access != RegisterOperandAccess::Use {
                        continue;
                    }
                    if let Some(&s_idx) = victim_to_spill.get(operand.virtual_register.0 as usize)
                        && s_idx != u32::MAX
                    {
                        operand.virtual_register =
                            end_of_block_reload(s_idx as usize, operand.fixed_view.is_none())?;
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
                push_position(&mut boundaries, has_settlements, instructions.len())
                    .ok_or(RuntimeSpillError::IdentityOverflow)?;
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
    Ok(transformed)
}

fn slot_entries_mut<T>(
    entries: &mut Vec<(LocalStorageSlotId, Vec<T>)>,
    slot: LocalStorageSlotId,
) -> &mut Vec<T> {
    if let Some(pos) = entries.iter().position(|(existing, _)| *existing == slot) {
        return &mut entries[pos].1;
    }
    entries.push((slot, Vec::new()));
    &mut entries.last_mut().unwrap().1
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
    let mut reused_boundaries: Vec<(
        LocalStorageSlotId,
        Vec<selected_instructions::SelectedInstructionId>,
    )> = Vec::new();
    let mut reused_reloads: Vec<(
        LocalStorageSlotId,
        Vec<(usize, selected_instructions::SelectedInstructionId)>,
    )> = Vec::new();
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
                for block_index in 0..admitted.block_count {
                    let self_pass = admitted
                        .self_pass_edges
                        .iter()
                        .find(|edge| edge.block_index == block_index);
                    let has_block_elision = allow_same_slot_elision
                        && admitted
                            .assignment
                            .elided_instructions
                            .iter()
                            .any(|&(b, _)| b == block_index);
                    let has_preheader_hoist = preheader_reloads
                        .iter()
                        .any(|(preheader, _, _)| *preheader == block_index);
                    if self_pass.is_none()
                        && !has_block_elision
                        && !has_preheader_hoist
                        && admitted.use_blocks.binary_search(&block_index).is_err()
                        && !admitted
                            .definitions
                            .iter()
                            .any(|definition| definition.block_index == block_index)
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
                    let needs_use_reloads = admitted
                        .structural_uses
                        .iter()
                        .any(|pending| pending.block == block_index && !pending.dedicated_reload);
                    let mut use_reloads: Vec<(
                        selected_instructions::SelectedInstructionId,
                        VirtualRegisterId,
                    )> = Vec::new();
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
                        // An indirect result pointer arrives in a fixed ABI register.
                        // Its first copy can disappear when this store takes over
                        // the same spill slot. Keep the pointer's place and offset
                        // anchored to the instruction that now reads it.
                        if allow_same_slot_elision
                            && definition.register == register
                            && let VirtualRegisterOrigin::AbiTransport { instruction, .. } =
                                &mut virtual_registers[register.0 as usize].origin
                            && admitted.assignment.elided_instructions.iter()
                                .any(|&(_, removed)| removed == *instruction)
                        {
                            *instruction = store.store.id;
                        }
                        let (registers, sequence) = store.into_streams();
                        if store_slot != private_slot {
                            let entry = slot_entries_mut(&mut reused_boundaries, store_slot);
                            for emitted in &sequence {
                                entry.push(emitted.id);
                            }
                        }
                        virtual_registers.extend(registers);
                        instructions.extend(sequence);
                    }
                    let block_removed = self_pass
                        .map(|edge| edge.removed_instructions.as_slice())
                        .unwrap_or(&[]);
                    let block_elided: Vec<selected_instructions::SelectedInstructionId> =
                        if allow_same_slot_elision && !has_settlements && has_block_elision {
                            admitted
                                .assignment
                                .elided_instructions
                                .iter()
                                .filter_map(|&(b, id)| (b == block_index).then_some(id))
                                .collect()
                        } else {
                            Vec::new()
                        };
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
                        let mut window = admitted.register_instruction_spans[block_index].map(
                            |(s, e, interior)| {
                                window_has_interior = interior;
                                (s, e)
                            },
                        );
                        for (definition, &anchor_idx) in admitted
                            .definitions
                            .iter()
                            .zip(&admitted.definition_anchors)
                        {
                            if definition.block_index != block_index {
                                continue;
                            }
                            if let Some(idx) = anchor_idx {
                                window = Some(match window {
                                    Some((s, e)) => {
                                        if idx != s && idx != e {
                                            window_has_interior = true;
                                        }
                                        (s.min(idx), e.max(idx))
                                    }
                                    None => {
                                        window_has_interior = false;
                                        (idx, idx)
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
                                    if block_elided.contains(&original_id)
                                        && !block_after_defs.is_empty()
                                    {
                                        for &(anchor, definition_index) in &block_after_defs {
                                            if anchor != original_id {
                                                continue;
                                            }
                                            let store_slot =
                                                admitted.assignment.store_slot(definition_index);
                                            if store_slot != private_slot
                                                && admitted
                                                    .assignment
                                                    .elided_stores
                                                    .contains(&definition_index)
                                            {
                                                let boundary_id = instructions
                                                    .last()
                                                    .map(|inst| inst.id)
                                                    .unwrap_or(terminator_id);
                                                slot_entries_mut(
                                                    &mut reused_boundaries,
                                                    store_slot,
                                                )
                                                .push(boundary_id);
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
                                    let dedicated = has_dedicated_ties
                                        && block_dedicated_ties
                                            .binary_search(&(instruction_index, operand.operand))
                                            .is_ok();
                                    if let Some(hoisted_vreg) = block_hoist_vreg
                                        && operand.fixed_view.is_none()
                                        && !dedicated
                                        && operand.access == RegisterOperandAccess::Use
                                    {
                                        operand.virtual_register = hoisted_vreg;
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
                                        slot_entries_mut(&mut reused_reloads, load_slot)
                                            .push((block_index, instructions[before_len].id));
                                    }
                                    if needs_use_reloads
                                        && use_reloads
                                            .last()
                                            .is_none_or(|&(id, _)| id != original_id)
                                    {
                                        use_reloads.push((original_id, reloaded));
                                    }
                                    operand.virtual_register = reloaded;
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
                                                let boundary_id = instructions
                                                    .last()
                                                    .map(|inst| inst.id)
                                                    .unwrap_or(terminator_id);
                                                slot_entries_mut(
                                                    &mut reused_boundaries,
                                                    store_slot,
                                                )
                                                .push(boundary_id);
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
                                            _ => definition.register,
                                        };
                                        if is_redundant_immediate_spill_store(
                                            &admitted,
                                            store_slot,
                                            stored,
                                            instructions,
                                        ) {
                                            if store_slot != private_slot {
                                                let boundary_id = instructions
                                                    .last()
                                                    .map(|inst| inst.id)
                                                    .unwrap_or(terminator_id);
                                                slot_entries_mut(
                                                    &mut reused_boundaries,
                                                    store_slot,
                                                )
                                                .push(boundary_id);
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
                                            let entry = slot_entries_mut(
                                                &mut reused_boundaries,
                                                store_slot,
                                            );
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
                                            .is_some_and(|&idx| idx < active_end)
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
                    if has_preheader_hoist {
                        for (preheader, load_slot, sequence) in &mut preheader_reloads {
                            if *preheader != block_index {
                                continue;
                            }
                            let before_len = instructions.len();
                            instructions.extend(std::mem::take(sequence));
                            if *load_slot != private_slot && instructions.len() > before_len {
                                slot_entries_mut(&mut reused_reloads, *load_slot)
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
                                slot_entries_mut(&mut reused_reloads, load_slot)
                                    .push((block_index, instructions[before_len].id));
                            }
                            Ok(reloaded)
                        };
                    for operand in &mut super::control_mut(&mut terminator).operands {
                        if operand.virtual_register != register
                            || operand.access != RegisterOperandAccess::Use
                        {
                            continue;
                        }
                        if operand.fixed_view.is_none() {
                            if retain_end_of_block {
                                continue;
                            }
                            if let Some(hoisted_vreg) = block_hoist_vreg {
                                operand.virtual_register = hoisted_vreg;
                                continue;
                            }
                        }
                        operand.virtual_register =
                            end_of_block_reload(register, operand.fixed_view.is_none())?;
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
                                    .find(|&&(b, old_arg, _, param)| {
                                        b == block_index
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
                            let Some(pending) = admitted.structural_uses.iter().find(|pending| {
                                pending.block == block_index
                                    && Some(pending.edge) == successor.psi_edge
                                    && pending.place == binding.semantic.argument.place
                                    && pending.source_byte_offset == *source_byte_offset
                                    && pending.byte_size == byte_size
                            }) else {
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
                                            .iter()
                                            .find(|&&(id, _)| id == *load)
                                            .map(|&(_, reg)| reg)
                                            .ok_or(RuntimeSpillError::SourceMismatch)?;
                                        match found {
                                            None => Ok(Some(named)),
                                            Some(existing) if existing == named => Ok(found),
                                            _ => Err(RuntimeSpillError::SourceMismatch),
                                        }
                                    })?
                                    .ok_or(RuntimeSpillError::SourceMismatch)?
                            };
                            *argument = reloaded;
                        }
                        if let Some(case) = &mut successor.structural_case {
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
                    push_position(&mut boundaries, has_settlements, instructions.len())
                        .ok_or(RuntimeSpillError::IdentityOverflow)?;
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
    for (slot, reloads) in &reused_reloads {
        let boundaries = reused_boundaries
            .iter()
            .find(|(existing, _)| existing == slot)
            .map(|(_, entries)| entries.as_slice())
            .unwrap_or(&[]);
        crate::allocation::verify_spill_reload_not_clobbered(
            &transformed.functions[function_index],
            *slot,
            boundaries,
            reloads,
        )
        .map_err(|_| RuntimeSpillError::ClobberedSpillReload)?;
    }
    Ok(transformed)
}
