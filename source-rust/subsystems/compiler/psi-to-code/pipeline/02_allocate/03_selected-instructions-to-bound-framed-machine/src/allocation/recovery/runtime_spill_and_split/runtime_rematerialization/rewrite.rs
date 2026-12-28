// Rewrites admitted runtime-rematerialization victims in single-victim or local-batch mode while preserving boundary settlements.

use optimization_core::OptimizationWorkBudget;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterOperandAccess, RegisterViewId};
use selected_instructions::{
    SelectedCasePayloadTransport, SelectedInstruction, SelectedOperand, SelectedValueTransport,
    VirtualRegisterId,
};

use super::{
    RuntimeRematerializationError, RuntimeRematerializationReceipt,
    ValidatedRuntimeRematerialization, admission,
};
use crate::allocation::ValidatedSelectedAnalysis;
use crate::allocation::rewrites::runtime_spill::{
    BlockDominance, control_mut, control_successors_mut,
};
use crate::allocation::rewrites::settlement_gaps::{gap_tables, push_position, remap};

pub fn rematerialize_selected_runtime_value(
    source: &impl ValidatedSelectedAnalysis,
    function_index: usize,
    register: VirtualRegisterId,
    environment: &ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
    dominance: &BlockDominance,
) -> Result<ValidatedRuntimeRematerialization, RuntimeRematerializationError> {
    let admitted = admission::admit(
        source,
        function_index,
        register,
        environment,
        budget,
        dominance,
        0,
    )?;
    rematerialize_admitted(source, function_index, admitted)
}

#[derive(Default)]
pub(crate) struct PendingRematBatch {
    function: Option<usize>,
    templates: selected_instructions::scratch::StampMap<admission::OwnedRematTemplate>,
    template_count: u32,
    added_uses: usize,
}

impl PendingRematBatch {
    pub(crate) fn clear_for_next_function(&mut self) {
        self.function = None;
        self.templates.clear();
        self.template_count = 0;
        self.added_uses = 0;
    }

    pub(crate) fn is_empty(&self) -> bool {
        self.template_count == 0
    }

    pub(crate) fn function(&self) -> Option<usize> {
        self.function
    }

    pub(crate) fn added_uses(&self) -> usize {
        self.added_uses
    }

    pub(crate) fn push(&mut self, function: usize, template: admission::OwnedRematTemplate) {
        debug_assert!(self.function.is_none() || self.function == Some(function));
        self.function = Some(function);
        self.added_uses = self.added_uses.saturating_add(template.uses);
        let slot = self.template_count;
        self.template_count += 1;
        self.templates.insert(slot, template);
    }

    pub(crate) fn flush_into_plan(
        &mut self,
        mut plan: selected_instructions::SelectedInstructionPlan,
    ) -> Result<selected_instructions::SelectedInstructionPlan, RuntimeRematerializationError> {
        let Some(function_index) = self.function.take() else {
            return Ok(plan);
        };
        let count = std::mem::take(&mut self.template_count);
        self.added_uses = 0;
        if count == 0 {
            return Ok(plan);
        }
        let mut templates = Vec::with_capacity(count as usize);
        for slot in 0..count {
            if let Some(template) = self.templates.remove(slot) {
                templates.push(template);
            }
        }
        self.templates.clear();
        let first_instruction = plan
            .functions
            .get(function_index)
            .and_then(crate::allocation::rewrites::runtime_spill::next_instruction_id)
            .ok_or(RuntimeRematerializationError::IdentityOverflow)?;
        let first_register = plan
            .functions
            .get(function_index)
            .and_then(crate::allocation::rewrites::runtime_spill::next_register_id)
            .ok_or(RuntimeRematerializationError::IdentityOverflow)?;
        plan.functions.function_parts_mut(
            function_index,
            |_local_storage_slots,
             virtual_registers,
             _boundary_settlements,
             blocks|
             -> Result<(), RuntimeRematerializationError> {
                let mut next_instruction = first_instruction;
                let mut next_register = first_register;
                for template in &templates {
                    apply_owned_remat_template(
                        template,
                        virtual_registers,
                        blocks,
                        &mut next_instruction,
                        &mut next_register,
                    )?;
                }
                Ok(())
            },
        )?;
        Ok(plan)
    }
}

fn apply_owned_remat_template(
    template: &admission::OwnedRematTemplate,
    virtual_registers: &mut Vec<selected_instructions::VirtualRegister>,
    blocks: &mut selected_instructions::SelectedBlocks,
    next_instruction: &mut u32,
    next_register: &mut u32,
) -> Result<(), RuntimeRematerializationError> {
    let register = template.register;
    let mut fixed_view_reuses: Vec<(RegisterViewId, VirtualRegisterId)> = Vec::new();
    for &block_index in &template.use_blocks {
        let (block_id, orig_instructions, mut terminator) = blocks.take_block_contents(block_index);
        debug_assert_eq!(block_id, blocks[block_index].id);
        let mut instructions = Vec::with_capacity(orig_instructions.len() + 8);
        for mut rewritten in orig_instructions {
            fixed_view_reuses.clear();
            for operand in &mut rewritten.operands {
                if operand.virtual_register != register
                    || operand.access != RegisterOperandAccess::Use
                {
                    continue;
                }
                if let Some(view) = operand.fixed_view
                    && let Some(&(_, existing)) = fixed_view_reuses
                        .iter()
                        .find(|&&(reused_view, _)| reused_view == view)
                {
                    operand.virtual_register = existing;
                    continue;
                }
                let materialization = template.materialize(next_instruction, next_register)?;
                let regenerated = materialization.register.id;
                virtual_registers.push(materialization.register);
                instructions.push(materialization.instruction);
                if let Some(view) = operand.fixed_view {
                    fixed_view_reuses.push((view, regenerated));
                }
                operand.virtual_register = regenerated;
            }
            instructions.push(rewritten);
        }
        let mut end_of_block_shared: Option<VirtualRegisterId> = None;
        let mut end_of_block_remat =
            |instructions: &mut Vec<SelectedInstruction>,
             virtual_registers: &mut Vec<selected_instructions::VirtualRegister>,
             next_instruction: &mut u32,
             next_register: &mut u32|
             -> Result<VirtualRegisterId, RuntimeRematerializationError> {
                if let Some(existing) = end_of_block_shared {
                    return Ok(existing);
                }
                let materialization = template.materialize(next_instruction, next_register)?;
                let regenerated = materialization.register.id;
                virtual_registers.push(materialization.register);
                instructions.push(materialization.instruction);
                end_of_block_shared = Some(regenerated);
                Ok(regenerated)
            };
        {
            fixed_view_reuses.clear();
            for operand in &mut control_mut(&mut terminator).operands {
                if operand.virtual_register != register
                    || operand.access != RegisterOperandAccess::Use
                {
                    continue;
                }
                if let Some(view) = operand.fixed_view {
                    if let Some(&(_, existing)) = fixed_view_reuses
                        .iter()
                        .find(|&&(reused_view, _)| reused_view == view)
                    {
                        operand.virtual_register = existing;
                        continue;
                    }
                    let materialization = template.materialize(next_instruction, next_register)?;
                    let regenerated = materialization.register.id;
                    virtual_registers.push(materialization.register);
                    instructions.push(materialization.instruction);
                    fixed_view_reuses.push((view, regenerated));
                    operand.virtual_register = regenerated;
                } else {
                    operand.virtual_register = end_of_block_remat(
                        &mut instructions,
                        virtual_registers,
                        next_instruction,
                        next_register,
                    )?;
                }
            }
        }
        for successor in control_successors_mut(&mut terminator)
            .into_iter()
            .flatten()
        {
            for binding in &mut successor.bindings {
                let SelectedValueTransport::Registers { argument, .. } = &mut binding.transport
                else {
                    continue;
                };
                if *argument != register {
                    continue;
                }
                *argument = end_of_block_remat(
                    &mut instructions,
                    virtual_registers,
                    next_instruction,
                    next_register,
                )?;
            }
            if let Some(case) = &mut successor.structural_case {
                for payload in &mut case.payloads {
                    let SelectedCasePayloadTransport::Registers { argument, .. } =
                        &mut payload.transport
                    else {
                        continue;
                    };
                    if *argument != register {
                        continue;
                    }
                    *argument = end_of_block_remat(
                        &mut instructions,
                        virtual_registers,
                        next_instruction,
                        next_register,
                    )?;
                }
            }
        }
        blocks.replace_block_contents(block_index, instructions, terminator);
    }
    Ok(())
}

pub(crate) fn rematerialize_admitted(
    source: &impl ValidatedSelectedAnalysis,
    function_index: usize,
    admitted: admission::Admission<'_>,
) -> Result<ValidatedRuntimeRematerialization, RuntimeRematerializationError> {
    let plan = source.selected_plan();
    if !plan
        .functions
        .get(function_index)
        .is_some_and(|function| std::ptr::eq(function, admitted.function))
    {
        return Err(RuntimeRematerializationError::SourceMismatch);
    }
    let register = admitted.victim.id;
    let mut transformed = plan.clone();
    transformed.functions.function_parts_mut(
        function_index,
        |_local_storage_slots,
         virtual_registers,
         boundary_settlements,
         blocks|
         -> Result<(), RuntimeRematerializationError> {
            let mut next_instruction = admitted.first_instruction;
            let mut next_register = admitted.first_register;
            let mut fixed_view_reuses: Vec<(RegisterViewId, VirtualRegisterId)> = Vec::new();
            let mut rematerialize =
                |operands: &mut [SelectedOperand],
                 instructions: &mut Vec<SelectedInstruction>,
                 virtual_registers: &mut Vec<selected_instructions::VirtualRegister>,
                 next_instruction: &mut u32,
                 next_register: &mut u32|
                 -> Result<(), RuntimeRematerializationError> {
                    fixed_view_reuses.clear();
                    let mut shared_unpinned = None;
                    for operand in operands {
                        if operand.virtual_register != register
                            || operand.access != RegisterOperandAccess::Use
                        {
                            continue;
                        }
                        // Repeated reads of a derived value need only one computation.
                        // Distinct fixed views still require independent copies.
                        let existing = match operand.fixed_view {
                            Some(view) => fixed_view_reuses
                                .iter()
                                .find(|&&(reused_view, _)| reused_view == view)
                                .map(|&(_, register)| register),
                            None => shared_unpinned,
                        };
                        if let Some(existing) = existing {
                            operand.virtual_register = existing;
                            continue;
                        }
                        let materialization =
                            admission::materialization(&admitted, next_instruction, next_register)?;
                        let regenerated = materialization.register.id;
                        virtual_registers.push(materialization.register);
                        instructions.push(materialization.instruction);
                        if let Some(view) = operand.fixed_view {
                            fixed_view_reuses.push((view, regenerated));
                        } else if admitted.operands.len() > 1 {
                            shared_unpinned = Some(regenerated);
                        }
                        operand.virtual_register = regenerated;
                    }
                    Ok(())
                };
            for &block_index in &admitted.use_blocks {
                let block = &admitted.function.blocks[block_index];
                let has_settlements = !boundary_settlements.is_empty()
                    && boundary_settlements
                        .iter()
                        .any(|settlement| settlement.block == block.id);
                let mut instructions = Vec::with_capacity(block.instructions.len() + 8);
                let (mut boundaries, mut positions) = gap_tables(has_settlements, block);
                let active_window = if has_settlements || block.instructions.is_empty() {
                    if block.instructions.is_empty() {
                        None
                    } else {
                        Some((0usize, block.instructions.len() - 1))
                    }
                } else {
                    admitted
                        .function
                        .blocks
                        .block_register_instruction_span(block_index, register)
                };
                if let Some((active_start, active_end)) = active_window {
                    if active_start > 0 {
                        instructions.extend_from_slice(&block.instructions[..active_start]);
                    }
                    for original in &block.instructions[active_start..=active_end] {
                        push_position(&mut boundaries, has_settlements, instructions.len())
                            .ok_or(RuntimeRematerializationError::IdentityOverflow)?;
                        let mut rewritten = original.clone();
                        rematerialize(
                            &mut rewritten.operands,
                            &mut instructions,
                            virtual_registers,
                            &mut next_instruction,
                            &mut next_register,
                        )?;
                        push_position(&mut positions, has_settlements, instructions.len())
                            .ok_or(RuntimeRematerializationError::IdentityOverflow)?;
                        instructions.push(rewritten);
                    }
                    if active_end + 1 < block.instructions.len() {
                        instructions.extend_from_slice(&block.instructions[active_end + 1..]);
                    }
                } else if !block.instructions.is_empty() {
                    instructions.extend_from_slice(&block.instructions);
                }
                // Anchor `ClaimCompletion` settlements at the pre-terminator gap
                // before any terminator or edge rematerializations are inserted.
                push_position(&mut boundaries, has_settlements, instructions.len())
                    .ok_or(RuntimeRematerializationError::IdentityOverflow)?;
                // Share one unpinned rematerialization across terminator operands and
                // all outgoing successor edges of this block so multi-successor branches
                // feeding a common `SameHomeComponent` diamond never create two
                // interfering rematerialization registers live at the terminator.
                let mut terminator = block.terminator.clone();
                let mut end_of_block_shared: Option<VirtualRegisterId> = None;
                let mut end_of_block_remat = |instructions: &mut Vec<SelectedInstruction>,
                                              virtual_registers: &mut Vec<
                    selected_instructions::VirtualRegister,
                >,
                                              next_instruction: &mut u32,
                                              next_register: &mut u32|
                 -> Result<
                    VirtualRegisterId,
                    RuntimeRematerializationError,
                > {
                    if let Some(existing) = end_of_block_shared {
                        return Ok(existing);
                    }
                    let materialization =
                        admission::materialization(&admitted, next_instruction, next_register)?;
                    let regenerated = materialization.register.id;
                    virtual_registers.push(materialization.register);
                    instructions.push(materialization.instruction);
                    end_of_block_shared = Some(regenerated);
                    Ok(regenerated)
                };
                {
                    let mut fixed_view_reuses: Vec<(RegisterViewId, VirtualRegisterId)> =
                        Vec::new();
                    for operand in &mut control_mut(&mut terminator).operands {
                        if operand.virtual_register != register
                            || operand.access != RegisterOperandAccess::Use
                        {
                            continue;
                        }
                        // If one instruction pins two uses of the same victim to the
                        // same fixed physical view, reuse one copy so the two
                        // regenerated registers do not interfere on that view.
                        if let Some(view) = operand.fixed_view {
                            if let Some(&(_, existing)) = fixed_view_reuses
                                .iter()
                                .find(|&&(reused_view, _)| reused_view == view)
                            {
                                operand.virtual_register = existing;
                                continue;
                            }
                            let materialization = admission::materialization(
                                &admitted,
                                &mut next_instruction,
                                &mut next_register,
                            )?;
                            let regenerated = materialization.register.id;
                            virtual_registers.push(materialization.register);
                            instructions.push(materialization.instruction);
                            fixed_view_reuses.push((view, regenerated));
                            operand.virtual_register = regenerated;
                        } else {
                            operand.virtual_register = end_of_block_remat(
                                &mut instructions,
                                virtual_registers,
                                &mut next_instruction,
                                &mut next_register,
                            )?;
                        }
                    }
                }
                for successor in control_successors_mut(&mut terminator)
                    .into_iter()
                    .flatten()
                {
                    for binding in &mut successor.bindings {
                        let SelectedValueTransport::Registers { argument, .. } =
                            &mut binding.transport
                        else {
                            continue;
                        };
                        if *argument != register {
                            continue;
                        }
                        *argument = end_of_block_remat(
                            &mut instructions,
                            virtual_registers,
                            &mut next_instruction,
                            &mut next_register,
                        )?;
                    }
                    if let Some(case) = &mut successor.structural_case {
                        for payload in &mut case.payloads {
                            let SelectedCasePayloadTransport::Registers { argument, .. } =
                                &mut payload.transport
                            else {
                                continue;
                            };
                            if *argument != register {
                                continue;
                            }
                            *argument = end_of_block_remat(
                                &mut instructions,
                                virtual_registers,
                                &mut next_instruction,
                                &mut next_register,
                            )?;
                        }
                    }
                }
                push_position(&mut positions, has_settlements, instructions.len())
                    .ok_or(RuntimeRematerializationError::IdentityOverflow)?;
                if has_settlements {
                    remap(boundary_settlements, &boundaries, &positions, block.id)
                        .ok_or(RuntimeRematerializationError::SourceMismatch)?;
                }
                blocks.replace_block_contents(block_index, instructions, terminator);
            }
            Ok(())
        },
    )?;
    Ok(sealed!(
        ValidatedRuntimeRematerialization,
        RuntimeRematerializationReceipt,
        source,
        transformed
    ))
}

/// Shorten independent, operation-backed local addresses together. Each copy
/// uses the same fixed frame base and cannot clobber an input to another copy.
/// Admission keeps address establishment and its initializing store intact.
#[cfg(test)]
pub(crate) fn rematerialize_local_batch(
    source: &impl ValidatedSelectedAnalysis,
    function_index: usize,
    candidates: impl Iterator<Item = VirtualRegisterId>,
    environment: &ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
    dominance: &BlockDominance,
) -> Option<(ValidatedRuntimeRematerialization, Vec<VirtualRegisterId>)> {
    rematerialize_local_batch_with_headroom(
        source,
        function_index,
        candidates,
        std::iter::empty(),
        0,
        environment,
        budget,
        dominance,
    )
}

/// Like `rematerialize_local_batch`, but when at least two primary failing
/// candidates are admitted, also admits up to `max_headroom` cold interfering
/// operation-backed local addresses in the same pass so surviving locals do not
/// fill every physical register and trigger follow-up reanalysis rounds.
pub(crate) fn rematerialize_local_batch_with_headroom(
    source: &impl ValidatedSelectedAnalysis,
    function_index: usize,
    candidates: impl Iterator<Item = VirtualRegisterId>,
    headroom: impl Iterator<Item = VirtualRegisterId>,
    max_headroom: usize,
    environment: &ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
    dominance: &BlockDominance,
) -> Option<(ValidatedRuntimeRematerialization, Vec<VirtualRegisterId>)> {
    let plan = source.selected_plan();
    let function = plan.functions.get(function_index)?;
    let batch_ctx = admission::BatchAdmitContext::build(plan, function, budget)?;
    let mut by_register = vec![None; function.virtual_registers.len()];
    let mut admissions = Vec::new();
    let mut batch_uses: Vec<_> = (0..function.blocks.len())
        .map(|_| crate::allocation::rewrites::runtime_spill::slot::BlockUsePositions::default())
        .collect();
    let mut affected = vec![false; function.blocks.len()];
    let mut uses = 0usize;
    for register in candidates {
        let index = by_register.get_mut(register.0 as usize)?;
        if index.is_some() {
            continue;
        }
        let Ok(admitted) = admission::admit_in_batch(
            source,
            function_index,
            register,
            environment,
            budget,
            dominance,
            admission::BatchAdmitState {
                context: &batch_ctx,
                uses: &mut batch_uses,
            },
        ) else {
            continue;
        };
        *index = Some(admissions.len());
        uses = uses.checked_add(admitted.uses)?;
        for &block in &admitted.use_blocks {
            affected[block] = true;
        }
        admissions.push(admitted);
    }
    // Batch local rematerialization only pays off when at least two primary
    // candidates qualify; a single candidate falls back to the single-victim path.
    if admissions.len() < 2 {
        return None;
    }
    if max_headroom > 0 {
        let mut headroom_admitted = 0usize;
        for register in headroom {
            if headroom_admitted >= max_headroom {
                break;
            }
            let Some(index) = by_register.get_mut(register.0 as usize) else {
                continue;
            };
            if index.is_some() {
                continue;
            }
            let Ok(admitted) = admission::admit_in_batch(
                source,
                function_index,
                register,
                environment,
                budget,
                dominance,
                admission::BatchAdmitState {
                    context: &batch_ctx,
                    uses: &mut batch_uses,
                },
            ) else {
                continue;
            };
            *index = Some(admissions.len());
            uses = uses.checked_add(admitted.uses)?;
            for &block in &admitted.use_blocks {
                affected[block] = true;
            }
            admissions.push(admitted);
            headroom_admitted += 1;
        }
    }
    let steps = crate::allocation::rewrites::rewrite_scan(plan, function)?
        .checked_add(uses.checked_mul(2)?)?
        .checked_add(function.blocks.len().checked_mul(2)?)?;
    crate::allocation::rewrites::charge_steps(
        steps,
        crate::allocation::rewrites::required_rewrite_budget(plan, function, budget)?,
        || (),
        || (),
    )
    .ok()?;
    // Every copy uses the same target frame-address row. Check insertion points
    // against physical-unit liveness when at least one admitted candidate has
    // `alignment_bytes != 1` (or other live-unit clobbers).
    if admissions
        .iter()
        .any(|admitted| admitted.clobbers_live_units)
    {
        crate::allocation::rewrites::runtime_spill::unit_effects::preserve_live_units(
            function_index,
            function,
            &[],
            &batch_uses,
            &admissions[0].row.clobbers,
            &[],
        )
        .ok()?;
    }
    let mut next_instruction = admissions[0].first_instruction;
    let mut next_register = admissions[0].first_register;
    let mut transformed = plan.clone();
    transformed.functions.function_parts_mut(
        function_index,
        |_, registers, settlements, blocks| -> Option<()> {
            for (block_index, active) in affected.into_iter().enumerate() {
                if !active {
                    continue;
                }
                let block = &function.blocks[block_index];
                let has_settlements =
                    !settlements.is_empty() && settlements.iter().any(|row| row.block == block.id);
                let (mut boundaries, mut positions) = gap_tables(has_settlements, block);
                let extra_uses =
                    batch_uses[block_index].unpinned.len() + batch_uses[block_index].pinned.len();
                let mut instructions = Vec::with_capacity(block.instructions.len() + extra_uses);
                for original in &block.instructions {
                    push_position(&mut boundaries, has_settlements, instructions.len())?;
                    let mut rewritten = original.clone();
                    for operand in &mut rewritten.operands {
                        if operand.access != RegisterOperandAccess::Use {
                            continue;
                        }
                        let Some(index) = by_register
                            .get(operand.virtual_register.0 as usize)
                            .copied()
                            .flatten()
                        else {
                            continue;
                        };
                        let admitted = &admissions[index];
                        if admitted.initializer == Some(original.id) {
                            continue;
                        }
                        let copy = admission::materialization(
                            admitted,
                            &mut next_instruction,
                            &mut next_register,
                        )
                        .ok()?;
                        operand.virtual_register = copy.register.id;
                        registers.push(copy.register);
                        instructions.push(copy.instruction);
                    }
                    push_position(&mut positions, has_settlements, instructions.len())?;
                    instructions.push(rewritten);
                }
                push_position(&mut boundaries, has_settlements, instructions.len())?;
                push_position(&mut positions, has_settlements, instructions.len())?;
                if has_settlements {
                    remap(settlements, &boundaries, &positions, block.id)?;
                }
                blocks.replace_block_contents(block_index, instructions, block.terminator.clone());
            }
            Some(())
        },
    )?;
    let victims = admissions
        .iter()
        .map(|admitted| admitted.victim.id)
        .collect();
    Some((
        sealed!(
            ValidatedRuntimeRematerialization,
            RuntimeRematerializationReceipt,
            source,
            transformed
        ),
        victims,
    ))
}
