use optimization_core::OptimizationWorkBudget;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::RegisterOperandAccess;
use selected_instructions::{
    LocalStorageSlotId, SelectedCasePayloadTransport, SelectedInstruction,
    SelectedLocalStorageSlot, SelectedStructuralTransport, SelectedValueTransport, VirtualRegister,
    VirtualRegisterId,
};

use super::{
    BlockDominance, RuntimeSpillDerivation, RuntimeSpillError, RuntimeSpillReceipt,
    RuntimeSpillSpanPolicy, ValidatedRuntimeSpill, admission, derive_runtime_spill,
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

/// Apply an already-derived runtime spill in place on an owned
/// `SelectedInstructionPlan`, avoiding `Arc` cloning of `SelectedFunctionContracts`
/// and unchanged `SelectedInstruction`s when the caller holds the unique reference.
pub(crate) fn apply_runtime_spill(
    mut transformed: selected_instructions::SelectedInstructionPlan,
    function_index: usize,
    register: VirtualRegisterId,
    admitted: RuntimeSpillDerivation<'_>,
) -> Result<selected_instructions::SelectedInstructionPlan, RuntimeSpillError> {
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
                for block_index in 0..admitted.block_count {
                    let self_pass = admitted
                        .self_pass_edges
                        .iter()
                        .find(|edge| edge.block_index == block_index);
                    if self_pass.is_none()
                        && admitted.use_blocks.binary_search(&block_index).is_err()
                        && !admitted
                            .definitions
                            .iter()
                            .any(|definition| definition.block_index == block_index)
                    {
                        continue;
                    }
                    let shared = admitted.shared_reload[block_index];
                    let mut open_reload = None;
                    let mut use_reloads = std::collections::BTreeMap::new();
                    let (block_id, old_instructions, mut terminator) =
                        blocks.take_block_contents(block_index);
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
                        let store = admission::store(
                            &admitted,
                            admitted.assignment.store_slot(definition_index),
                            definition.register,
                            &mut next_instruction,
                            &mut next_register,
                        )?;
                        let (registers, sequence) = store.into_streams();
                        virtual_registers.extend(registers);
                        instructions.extend(sequence);
                    }
                    let block_removed = self_pass
                        .map(|edge| edge.removed_instructions.as_slice())
                        .unwrap_or(&[]);
                    let mut window_has_interior = true;
                    let active_window = if has_settlements || !block_removed.is_empty() || old_len == 0 {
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
                        let block_dedicated_ties = &admitted.dedicated_tie_uses[block_index];
                        let has_dedicated_ties = !block_dedicated_ties.is_empty();
                        let block_span_closes = &admitted.span_closes[block_index];
                        let has_span_closes = !block_span_closes.is_empty();
                        let has_after_defs = admitted.definitions.iter().any(|definition| {
                            definition.block_index == block_index
                                && !matches!(definition.position, super::StoragePosition::BlockStart)
                        });
                        let mut rewrite_instruction =
                            |instruction_index: usize,
                             mut rewritten: selected_instructions::SelectedInstruction,
                             open_reload: &mut Option<VirtualRegisterId>,
                             virtual_registers: &mut Vec<VirtualRegister>,
                             instructions: &mut Vec<selected_instructions::SelectedInstruction>,
                             next_instruction: &mut u32,
                             next_register: &mut u32|
                             -> Result<(), RuntimeSpillError> {
                                let original_id = rewritten.id;
                                if block_removed.contains(&original_id) {
                                    return Ok(());
                                }
                                push_position(&mut boundaries, has_settlements, instructions.len())
                                    .ok_or(RuntimeSpillError::IdentityOverflow)?;
                                for operand in &mut rewritten.operands {
                                    if operand.virtual_register != register
                                        || (has_retained_uses
                                            && admitted
                                                .retained_uses
                                                .contains(&(original_id, operand.operand)))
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
                                            .contains(&(instruction_index, operand.operand));
                                    let reloaded = reload_for_use(
                                        &admitted,
                                        admitted
                                            .assignment
                                            .load_slot(block_index, instruction_index),
                                        register,
                                        shared && operand.fixed_view.is_none() && !dedicated,
                                        open_reload,
                                        virtual_registers,
                                        instructions,
                                        next_instruction,
                                        next_register,
                                    )?;
                                    use_reloads.entry(original_id).or_insert(reloaded);
                                    operand.virtual_register = reloaded;
                                }
                                push_position(&mut positions, has_settlements, instructions.len())
                                    .ok_or(RuntimeSpillError::IdentityOverflow)?;
                                instructions.push(rewritten);
                                if has_span_closes
                                    && open_reload.is_some()
                                    && block_span_closes.binary_search(&instruction_index).is_ok()
                                {
                                    *open_reload = None;
                                }
                                if has_after_defs {
                                    for (definition_index, definition) in
                                        admitted
                                            .definitions
                                            .iter()
                                            .enumerate()
                                            .filter(|(_, definition)| {
                                                definition.block_index == block_index
                                                    && match definition.position {
                                                        super::StoragePosition::AfterInstruction(
                                                            anchor,
                                                        )
                                                        | super::StoragePosition::AfterUseDef {
                                                            instruction: anchor,
                                                            ..
                                                        } => anchor == original_id,
                                                        super::StoragePosition::BlockStart => false,
                                                    }
                                            })
                                    {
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
                                        let store = admission::store(
                                            &admitted,
                                            admitted.assignment.store_slot(definition_index),
                                            stored,
                                            next_instruction,
                                            next_register,
                                        )?;
                                        let (registers, sequence) = store.into_streams();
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
                                virtual_registers,
                                &mut instructions,
                                &mut next_instruction,
                                &mut next_register,
                            )?;
                            if active_end > active_start {
                                if active_start + 1 < active_end {
                                    instructions
                                        .extend(old_iter.by_ref().take(active_end - active_start - 1));
                                    if has_span_closes
                                        && open_reload.is_some()
                                        && block_span_closes[block_span_closes
                                            .partition_point(|&idx| idx <= active_start)..]
                                            .first()
                                            .is_some_and(|&idx| idx < active_end)
                                    {
                                        open_reload = None;
                                    }
                                }
                                let last = old_iter
                                    .next()
                                    .ok_or(RuntimeSpillError::SourceMismatch)?;
                                rewrite_instruction(
                                    active_end,
                                    last,
                                    &mut open_reload,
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
                    let mut unshared = None;
                    let mut end_of_block_reload = |register: VirtualRegisterId| {
                        reload_for_use(
                            &admitted,
                            admitted.assignment.end_of_block_slot(block_index),
                            register,
                            false,
                            &mut unshared,
                            virtual_registers,
                            &mut instructions,
                            &mut next_instruction,
                            &mut next_register,
                        )
                    };
                    for operand in &mut super::control_mut(&mut terminator).operands {
                        if operand.virtual_register != register
                            || operand.access != RegisterOperandAccess::Use
                        {
                            continue;
                        }
                        operand.virtual_register = end_of_block_reload(register)?;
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
                            if !matches!(
                                binding.transport,
                                SelectedValueTransport::Registers { argument, .. } if argument == register)
                            {
                                continue;
                            }
                            let reloaded = end_of_block_reload(register)?;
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
                                let reloaded = end_of_block_reload(register)?;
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
                                    admitted.resident_bindings.contains(&(edge, binding_index))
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
                                end_of_block_reload(register)?
                            } else {
                                pending
                                    .loads
                                    .iter()
                                    .try_fold(None, |found: Option<VirtualRegisterId>, load| {
                                        let named = use_reloads
                                            .get(load)
                                            .copied()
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
                                let reloaded = end_of_block_reload(register)?;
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
    Ok(transformed)
}
