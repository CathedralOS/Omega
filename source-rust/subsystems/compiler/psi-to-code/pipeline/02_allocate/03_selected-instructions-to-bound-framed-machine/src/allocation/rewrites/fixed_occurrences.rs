// We materialize short-lived temporary registers around fixed-view operands
// (and any operands transitively tied to them) so long-lived virtual registers
// do not stay pinned to fixed physical views across surrounding code.
// For each function we:
// 1. Close fixed-view operands across `tied_to` chains per instruction using a
//    union-find (`append_fixed_component`) so tied groups move together.
// 2. Build an `OccurrencePlan` roster of constrained registers, marking a
//    register `instruction_local` when it never escapes via entry views or
//    successor bindings, has at most 3 references all in one block, and has no
//    non-transport instruction between its first and last reference.
// 3. Rewrite only non-local occurrences (`materialize`), inserting width-matched
//    before/after copies (`CopyI64`, `CopyFloat64`, `PackedCopy{128,256,512}Reg`)
//    and remapping `boundary_settlements` through per-block `BlockSettlements`.

// Keep instruction-local scratch operands on their owner and refuse
// to copy `ActivationOwner` (a suspension crossing must read the worker pointer
// directly in its incoming register). Registers already `instruction_local` are
// skipped without cloning their block.

// Unit tests for tied-component closure live in `component_tests` below, and
// carrier-width and sparse-settlement tests live in `fixed_occurrences/width_tests.rs`.

use std::sync::Arc;

use optimization_core::{OptimizationUnitIdentity, OptimizationWorkBudget};
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterClassId, RegisterInstructionConstraint, RegisterOperandAccess};
use selected_instructions::{
    SelectedFunction, SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionPlan, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
};
use semantic_vocabulary::{ScalarType, WorkScheduleIdentity};

use crate::allocation::ValidatedSelectedAnalysis;
use crate::allocation::rewrites::runtime_spill::control_mut;
use crate::allocation::rewrites::selected_operands::copy_shaped;

validated_transformed_receipt!(ValidatedFixedOccurrences, FixedOccurrencesReceipt);

rewrite_receipt!(FixedOccurrencesReceipt);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum FixedOccurrencesError {
    SourceMismatch,
    UnsupportedCarrier,
    ConstraintMismatch,
    CopyConstraintMismatch {
        register: VirtualRegisterId,
        class: RegisterClassId,
    },
    IdentityOverflow,
    WorkBudgetExceeded {
        function: usize,
        required: usize,
        limit: u64,
        registers: usize,
        operands: usize,
        transports: usize,
        tie_steps: usize,
        settlement_steps: usize,
    },
}

failed_display!(
    FixedOccurrencesError,
    "fixed-occurrence materialization failed"
);

#[derive(Clone, Copy)]
struct CopyRows<'a> {
    i64_row: &'a RegisterInstructionConstraint, // Mandatory GPR copy constraint.
    float64: Option<&'a RegisterInstructionConstraint>, // Optional scalar float copy.
    packed128: Option<&'a RegisterInstructionConstraint>, // Optional 128-bit vector copy.
    packed256: Option<&'a RegisterInstructionConstraint>, // Optional 256-bit vector copy.
    packed512: Option<&'a RegisterInstructionConstraint>, // Optional 512-bit vector copy.
}

pub fn materialize_selected_fixed_occurrences(
    source: &impl ValidatedSelectedAnalysis,
    environment: &ValidatedTargetRegisterEnvironment,
    budget: OptimizationWorkBudget,
) -> Result<ValidatedFixedOccurrences, FixedOccurrencesError> {
    if source.selected_plan().target != environment.target()
        || source.selected_plan().work_schedule != source.work_schedule_identity()
    {
        return Err(FixedOccurrencesError::SourceMismatch);
    }
    let keys = environment.selected_keys_ref();
    let row = environment
        .constraint(keys.copy_i64)
        .ok_or(FixedOccurrencesError::ConstraintMismatch)?;
    let copy_rows = CopyRows {
        i64_row: row,
        float64: keys
            .copy_float64
            .and_then(|key| environment.constraint(key)),
        packed128: keys
            .packed_copy_128_reg
            .and_then(|key| environment.constraint(key)),
        packed256: keys
            .packed_copy_256_reg
            .and_then(|key| environment.constraint(key)),
        packed512: keys
            .packed_copy_512_reg
            .and_then(|key| environment.constraint(key)),
    };
    let base_plan = source.selected_plan();
    let function_count = base_plan.functions.len();
    let mut scratch = FixedOccurrenceScratch::default();
    let process_function = |function_index: usize,
                            scratch: &mut FixedOccurrenceScratch|
     -> Result<Option<Arc<SelectedFunction>>, FixedOccurrencesError> {
        let function = &base_plan.functions[function_index];
        let mut operand_count = 0usize;
        let mut transport_count = 0usize;
        let mut scan_count = 0usize;
        let mut constrained_operand_bound = 0usize;
        let mut tie_steps = 0usize;
        let mut any_tied = false;
        for block in &function.blocks {
            scan_count = scan_count
                .checked_add(block.instructions.len())
                .and_then(|total| total.checked_add(1))
                .ok_or(FixedOccurrencesError::IdentityOverflow)?;
            for successor in selected_instructions::terminator_successors(&block.terminator) {
                transport_count = transport_count
                    .checked_add(successor.bindings.len())
                    .ok_or(FixedOccurrencesError::IdentityOverflow)?;
                if let Some(case) = &successor.structural_case {
                    transport_count = transport_count
                        .checked_add(case.payloads.len())
                        .ok_or(FixedOccurrencesError::IdentityOverflow)?;
                }
            }
            let term = selected_instructions::terminator_instruction(&block.terminator);
            for instruction in block.instructions.iter().chain(std::iter::once(term)) {
                let arity = instruction.operands.len();
                operand_count = operand_count
                    .checked_add(arity)
                    .ok_or(FixedOccurrencesError::IdentityOverflow)?;
                let mut has_fixed = false;
                let mut ties = 0usize;
                for operand in &instruction.operands {
                    has_fixed |= operand.fixed_view.is_some();
                    if operand.tied_to.is_some() {
                        ties += 1;
                    }
                }
                if has_fixed {
                    constrained_operand_bound = constrained_operand_bound
                        .checked_add(arity)
                        .ok_or(FixedOccurrencesError::IdentityOverflow)?;
                }
                if ties > 0 {
                    any_tied = true;
                }
                let step = arity
                    .checked_mul(2)
                    .and_then(|base| {
                        if ties == 0 {
                            Some(base)
                        } else {
                            base.checked_add(
                                ties.checked_mul(arity)?
                                    .checked_mul(arity.checked_add(1)?)?
                                    .checked_mul(2)?,
                            )
                        }
                    })
                    .ok_or(FixedOccurrencesError::IdentityOverflow)?;
                tie_steps = tie_steps
                    .checked_add(step)
                    .ok_or(FixedOccurrencesError::IdentityOverflow)?;
            }
        }
        let register_depth =
            usize::BITS as usize - constrained_operand_bound.max(1).leading_zeros() as usize;
        let settlement_steps = function
            .blocks
            .len()
            .checked_mul(function.boundary_settlements.len())
            .ok_or(FixedOccurrencesError::IdentityOverflow)?;
        let steps = scan_count
            .checked_mul(10)
            .and_then(|steps| {
                steps.checked_add(operand_count.checked_mul(register_depth.checked_add(16)?)?)
            })
            .and_then(|steps| {
                steps.checked_add(
                    transport_count.checked_mul(register_depth.checked_mul(2)?.checked_add(4)?)?,
                )
            })
            .and_then(|steps| {
                steps.checked_add(
                    function
                        .virtual_registers
                        .len()
                        .checked_mul(register_depth.checked_add(4)?)?,
                )
            })
            .and_then(|steps| {
                steps.checked_add(
                    constrained_operand_bound
                        .checked_mul(register_depth.checked_mul(4)?.checked_add(12)?)?,
                )
            })
            .and_then(|steps| steps.checked_add(tie_steps))
            .and_then(|steps| steps.checked_add(settlement_steps))
            .and_then(|steps| steps.checked_add(function_count))
            .ok_or(FixedOccurrencesError::IdentityOverflow)?;
        let required_budget = super::required_rewrite_budget(base_plan, function, budget)
            .ok_or(FixedOccurrencesError::IdentityOverflow)?;
        let registers_len = function.virtual_registers.len();
        super::charge_steps(
            steps,
            required_budget,
            || FixedOccurrencesError::IdentityOverflow,
            || FixedOccurrencesError::WorkBudgetExceeded {
                function: function_index,
                required: steps,
                limit: required_budget.validation_steps(),
                registers: registers_len,
                operands: operand_count,
                transports: transport_count,
                tie_steps,
                settlement_steps,
            },
        )?;
        rewrite_function_with_counts(
            function,
            copy_rows,
            constrained_operand_bound,
            any_tied,
            scan_count,
            operand_count,
            scratch,
        )
    };
    let mut changed_updates: Vec<(usize, Arc<SelectedFunction>)> = Vec::new();
    for function_index in 0..function_count {
        if let Some(updated) = process_function(function_index, &mut scratch)? {
            changed_updates.push((function_index, updated));
        }
    }
    let mut transformed = base_plan.clone();
    for (function_index, updated) in changed_updates {
        transformed
            .functions
            .replace_shared(function_index, updated);
    }
    Ok(super::sealed!(
        ValidatedFixedOccurrences,
        FixedOccurrencesReceipt,
        source,
        transformed
    ))
}

fn block_index_by_id(
    blocks: &selected_instructions::SelectedBlocks,
    block_id: selected_instructions::SelectedBlockId,
) -> Option<usize> {
    let direct = block_id.0 as usize;
    if direct < blocks.len() && blocks[direct].id == block_id {
        return Some(direct);
    }
    blocks.iter().position(|block| block.id == block_id)
}

// CSR index mapping each block index to its slice of `boundary_settlements`
// indices so untouched blocks can validate bounds without rescanning all settlements.
struct BlockSettlements<'a> {
    offsets: &'a [u32], // Length `block_count + 1` (or empty when there are no settlements).
    indices: &'a [u32], // Settlement indices into `function.boundary_settlements`.
}

impl<'a> BlockSettlements<'a> {
    fn build(
        function: &SelectedFunction,
        offsets: &'a mut Vec<u32>,
        indices: &'a mut Vec<u32>,
        block_indices: &mut Vec<usize>,
    ) -> Self {
        offsets.clear();
        indices.clear();
        if function.boundary_settlements.is_empty() {
            return Self { offsets, indices };
        }
        let block_count = function.blocks.len();
        offsets.resize(block_count + 1, 0);
        block_indices.clear();
        block_indices.reserve(function.boundary_settlements.len());
        for settlement in &function.boundary_settlements {
            let block_index = block_index_by_id(&function.blocks, settlement.block);
            block_indices.push(block_index.unwrap_or(usize::MAX));
            if let Some(block_index) = block_index {
                offsets[block_index + 1] += 1;
            }
        }
        for block_index in 0..block_count {
            offsets[block_index + 1] += offsets[block_index];
        }
        indices.resize(offsets[block_count] as usize, 0);
        for (settlement_index, &block_index) in block_indices.iter().enumerate() {
            if block_index != usize::MAX {
                let slot = offsets[block_index] as usize;
                indices[slot] = settlement_index as u32;
                offsets[block_index] += 1;
            }
        }
        offsets.copy_within(0..block_count, 1);
        offsets[0] = 0;
        Self { offsets, indices }
    }

    fn for_block(&self, block_index: usize) -> &[u32] {
        if self.offsets.is_empty() {
            return &[];
        }
        &self.indices[self.offsets[block_index] as usize..self.offsets[block_index + 1] as usize]
    }
}

fn bounded_settlements(function: &SelectedFunction) -> Result<(), FixedOccurrencesError> {
    for block in &function.blocks {
        if u32::try_from(block.instructions.len()).is_err() {
            return Err(FixedOccurrencesError::IdentityOverflow);
        }
    }
    if function.boundary_settlements.is_empty() {
        return Ok(());
    }
    for settlement in &function.boundary_settlements {
        if let Some(block_index) = block_index_by_id(&function.blocks, settlement.block)
            && (settlement.instruction_index as usize)
                > function.blocks[block_index].instructions.len()
        {
            return Err(FixedOccurrencesError::SourceMismatch);
        }
    }
    Ok(())
}

#[derive(Default)]
struct FixedCopies {
    next_register: u32,
    next_instruction: u32,
    // A fixed argument copy replaces the selected register producer only
    // for this call. Other uses still refer to the original definition.
    foreign_inputs: Vec<(u32, SelectedInstructionId, SelectedInstructionId)>,
}

#[cfg(test)]
fn rewrite_function(
    function: &SelectedFunction,
    copy_rows: CopyRows<'_>,
    constrained_operand_bound: usize,
    any_tied: bool,
) -> Result<Option<Arc<SelectedFunction>>, FixedOccurrencesError> {
    let total_instructions: usize = function
        .blocks
        .iter()
        .map(|block| block.instructions.len() + 1)
        .sum();
    let total_operands = function.blocks.total_operand_count().unwrap_or(0);
    let mut scratch = FixedOccurrenceScratch::default();
    rewrite_function_with_counts(
        function,
        copy_rows,
        constrained_operand_bound,
        any_tied,
        total_instructions,
        total_operands,
        &mut scratch,
    )
}

fn rewrite_function_with_counts(
    function: &SelectedFunction,
    copy_rows: CopyRows<'_>,
    constrained_operand_bound: usize,
    any_tied: bool,
    total_instructions: usize,
    total_operands: usize,
    scratch: &mut FixedOccurrenceScratch,
) -> Result<Option<Arc<SelectedFunction>>, FixedOccurrencesError> {
    if constrained_operand_bound == 0 {
        if any_tied {
            for instruction in function.instructions().chain(
                function
                    .blocks
                    .iter()
                    .map(|block| selected_instructions::terminator_instruction(&block.terminator)),
            ) {
                validate_tied_operands(instruction)?;
            }
        }
        bounded_settlements(function)?;
        return Ok(None);
    }
    let (occurrences, rewrite_scratch) =
        local_occurrence_registers(function, total_instructions, total_operands, scratch)?;
    if occurrences
        .registers
        .iter()
        .all(|register| register.instruction_local)
    {
        bounded_settlements(function)?;
        return Ok(None);
    }
    let mut copies = FixedCopies {
        next_register: super::runtime_spill::next_register_id(function)
            .ok_or(FixedOccurrencesError::IdentityOverflow)?,
        next_instruction: super::runtime_spill::next_instruction_id(function)
            .ok_or(FixedOccurrencesError::IdentityOverflow)?,
        foreign_inputs: Vec::new(),
    };
    let block_settlements = BlockSettlements::build(
        function,
        rewrite_scratch.settlement_offsets,
        rewrite_scratch.settlement_indices,
        rewrite_scratch.settlement_block_indices,
    );
    let mut prepared_instructions = occurrences.instructions.iter();
    let mut registers: Option<Vec<VirtualRegister>> = None;
    let mut block_updates = Vec::new();
    let mut settlement_updates = Vec::new();
    for (block_index, block) in function.blocks.iter().enumerate() {
        let block_inst_count = block.instructions.len();
        let slice = prepared_instructions.as_slice();
        if slice.len() < block_inst_count + 1 {
            return Err(FixedOccurrencesError::SourceMismatch);
        }
        let block_prepared = &slice[..block_inst_count + 1];
        let block_has_candidate = block_prepared.iter().any(|prepared| {
            occurrences
                .instruction_operands(prepared)
                .iter()
                .any(|&slot| {
                    slot != NO_ROSTER_INDEX
                        && occurrences
                            .registers
                            .get(slot as usize)
                            .is_none_or(|occ| !occ.instruction_local)
                })
        });
        if !block_has_candidate {
            if u32::try_from(block_inst_count).is_err() {
                return Err(FixedOccurrencesError::IdentityOverflow);
            }
            for (original, prepared) in block
                .instructions
                .iter()
                .chain(std::iter::once(
                    selected_instructions::terminator_instruction(&block.terminator),
                ))
                .zip(block_prepared)
            {
                if original.id != prepared.id
                    || original.operands.len() != prepared.operand_len as usize
                {
                    return Err(FixedOccurrencesError::SourceMismatch);
                }
            }
            for _ in 0..=block_inst_count {
                prepared_instructions.next();
            }
            for &settlement_idx in block_settlements.for_block(block_index) {
                let settlement = &function.boundary_settlements[settlement_idx as usize];
                if (settlement.instruction_index as usize) > block_inst_count {
                    return Err(FixedOccurrencesError::SourceMismatch);
                }
            }
            continue;
        }
        let mut new_instructions: Option<Vec<SelectedInstruction>> = None;
        let carries_settlements = !block_settlements.for_block(block_index).is_empty();
        let (mut boundaries, mut positions) =
            super::settlement_gaps::gap_tables(carries_settlements, block);
        let mut block_changed = false;
        let mut new_terminator: Option<selected_instructions::SelectedTerminator> = None;
        for (inst_index, original_inst) in block.instructions.iter().enumerate() {
            let current_pos = new_instructions.as_ref().map_or(inst_index, Vec::len);
            super::settlement_gaps::push_position(
                &mut boundaries,
                carries_settlements,
                current_pos,
            )
            .ok_or(FixedOccurrencesError::IdentityOverflow)?;
            let prepared = prepared_instructions
                .next()
                .ok_or(FixedOccurrencesError::SourceMismatch)?;
            let inst_has_non_local =
                occurrences
                    .instruction_operands(prepared)
                    .iter()
                    .any(|&slot| {
                        slot != NO_ROSTER_INDEX
                            && occurrences
                                .registers
                                .get(slot as usize)
                                .is_none_or(|occ| !occ.instruction_local)
                    });
            if !inst_has_non_local {
                if original_inst.id != prepared.id
                    || original_inst.operands.len() != prepared.operand_len as usize
                {
                    return Err(FixedOccurrencesError::SourceMismatch);
                }
                super::settlement_gaps::push_position(
                    &mut positions,
                    carries_settlements,
                    current_pos,
                )
                .ok_or(FixedOccurrencesError::IdentityOverflow)?;
                if let Some(vec) = new_instructions.as_mut() {
                    vec.push(original_inst.clone());
                }
                continue;
            }
            let mut instruction = original_inst.clone();
            let inst_changed = materialize(
                &mut instruction,
                &function.virtual_registers,
                &mut registers,
                &occurrences,
                prepared,
                copy_rows,
                &mut copies,
                rewrite_scratch.before_buf,
                rewrite_scratch.after_buf,
            )?;
            let inst_changed = inst_changed
                || !rewrite_scratch.before_buf.is_empty()
                || !rewrite_scratch.after_buf.is_empty();
            if inst_changed {
                block_changed = true;
                let vec = new_instructions.get_or_insert_with(|| {
                    let mut vec = Vec::with_capacity(block_inst_count + 4);
                    vec.extend_from_slice(&block.instructions[..inst_index]);
                    vec
                });
                vec.append(rewrite_scratch.before_buf);
                super::settlement_gaps::push_position(
                    &mut positions,
                    carries_settlements,
                    vec.len(),
                )
                .ok_or(FixedOccurrencesError::IdentityOverflow)?;
                vec.push(instruction);
                vec.append(rewrite_scratch.after_buf);
            } else {
                super::settlement_gaps::push_position(
                    &mut positions,
                    carries_settlements,
                    current_pos,
                )
                .ok_or(FixedOccurrencesError::IdentityOverflow)?;
                if let Some(vec) = new_instructions.as_mut() {
                    vec.push(instruction);
                }
            }
        }
        let end_pos = new_instructions.as_ref().map_or(block_inst_count, Vec::len);
        super::settlement_gaps::push_position(&mut boundaries, carries_settlements, end_pos)
            .ok_or(FixedOccurrencesError::IdentityOverflow)?;
        let term_prepared = prepared_instructions
            .next()
            .ok_or(FixedOccurrencesError::SourceMismatch)?;
        let term_has_non_local =
            occurrences
                .instruction_operands(term_prepared)
                .iter()
                .any(|&slot| {
                    slot != NO_ROSTER_INDEX
                        && occurrences
                            .registers
                            .get(slot as usize)
                            .is_none_or(|occ| !occ.instruction_local)
                });
        if term_has_non_local {
            let mut candidate_terminator = block.terminator.clone();
            let term_changed = materialize(
                control_mut(&mut candidate_terminator),
                &function.virtual_registers,
                &mut registers,
                &occurrences,
                term_prepared,
                copy_rows,
                &mut copies,
                rewrite_scratch.before_buf,
                rewrite_scratch.after_buf,
            )?;
            if !rewrite_scratch.after_buf.is_empty() {
                return Err(FixedOccurrencesError::ConstraintMismatch);
            }
            if term_changed || !rewrite_scratch.before_buf.is_empty() {
                block_changed = true;
                let vec = new_instructions.get_or_insert_with(|| {
                    let mut vec = Vec::with_capacity(block_inst_count + 4);
                    vec.extend_from_slice(&block.instructions);
                    vec
                });
                vec.append(rewrite_scratch.before_buf);
                new_terminator = Some(candidate_terminator);
            }
        } else {
            let original_term = selected_instructions::terminator_instruction(&block.terminator);
            if original_term.id != term_prepared.id
                || original_term.operands.len() != term_prepared.operand_len as usize
            {
                return Err(FixedOccurrencesError::SourceMismatch);
            }
        }
        let final_pos = new_instructions.as_ref().map_or(block_inst_count, Vec::len);
        super::settlement_gaps::push_position(&mut positions, carries_settlements, final_pos)
            .ok_or(FixedOccurrencesError::IdentityOverflow)?;
        for &settlement_idx in block_settlements.for_block(block_index) {
            let settlement_idx = settlement_idx as usize;
            let settlement = &function.boundary_settlements[settlement_idx];
            let table = match settlement.settlement {
                selected_instructions::SelectedBoundarySettlementPayload::ClaimCompletion(_) => {
                    &boundaries
                }
                selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                    ..
                }
                | selected_instructions::SelectedBoundarySettlementPayload::HostedWriteByteI32 {
                    ..
                } => &positions,
            };
            let new_pos = *table
                .get(settlement.instruction_index as usize)
                .ok_or(FixedOccurrencesError::SourceMismatch)?;
            if new_pos != settlement.instruction_index {
                settlement_updates.push((settlement_idx, new_pos));
            }
        }
        if block_changed {
            block_updates.push((
                block_index,
                new_instructions.unwrap_or_else(|| block.instructions.clone()),
                new_terminator.unwrap_or_else(|| block.terminator.clone()),
            ));
        }
    }
    if prepared_instructions.next().is_some() {
        return Err(FixedOccurrencesError::SourceMismatch);
    }
    if !block_updates.is_empty() || !settlement_updates.is_empty() {
        let mut updated = match registers {
            Some(registers) => function.with_virtual_registers(registers),
            None => function.clone(),
        };
        for (ordinal, producer, copy) in copies.foreign_inputs {
            use selected_instructions::calls::normalized_foreign::ScalarArgumentTransport;
            let call = updated
                .normalized_foreign_calls
                .get_mut(ordinal as usize)
                .ok_or(FixedOccurrencesError::SourceMismatch)?;
            for argument in &mut call.transport.scalar_arguments {
                if *argument == ScalarArgumentTransport::Register(producer) {
                    *argument = ScalarArgumentTransport::Register(copy);
                }
            }
        }
        for (settlement_idx, new_pos) in settlement_updates {
            updated.boundary_settlements[settlement_idx].instruction_index = new_pos;
        }
        for (block_index, new_instructions, new_terminator) in block_updates {
            updated
                .blocks
                .replace_block_contents(block_index, new_instructions, new_terminator);
        }
        return Ok(Some(Arc::new(updated)));
    }
    Ok(None)
}

fn materialize(
    instruction: &mut SelectedInstruction,
    base_registers: &[VirtualRegister],
    registers: &mut Option<Vec<VirtualRegister>>,
    occurrences: &OccurrencePlan,
    prepared: &PreparedInstruction,
    copy_rows: CopyRows<'_>,
    copies: &mut FixedCopies,
    before: &mut Vec<SelectedInstruction>,
    after: &mut Vec<SelectedInstruction>,
) -> Result<bool, FixedOccurrencesError> {
    let prepared_operands = occurrences.instruction_operands(prepared);
    if instruction.id != prepared.id || instruction.operands.len() != prepared_operands.len() {
        return Err(FixedOccurrencesError::SourceMismatch);
    }
    before.clear();
    after.clear();
    let mut changed = false;
    let instruction_id = instruction.id;
    let operations = &instruction.provenance.operations;
    for (operand, &roster_index) in instruction.operands.iter_mut().zip(prepared_operands) {
        if roster_index == NO_ROSTER_INDEX {
            continue;
        }
        let occurrence = occurrences
            .registers
            .get(roster_index as usize)
            .ok_or(FixedOccurrencesError::SourceMismatch)?;
        if occurrence.id != operand.virtual_register {
            return Err(FixedOccurrencesError::SourceMismatch);
        }
        if occurrence.instruction_local {
            continue;
        }
        let original_index = occurrence.source_index;
        let original_ref = &registers.as_deref().unwrap_or(base_registers)[original_index];
        // Selection can reuse an intermediate value in several argument slots.
        // Keep the defining instruction's scratch intact, but give each later
        // fixed read its own transport, just as for a named result.
        if let VirtualRegisterOrigin::InstructionScratch { instruction, .. } = original_ref.origin
            && (instruction == instruction_id
                || operand.access != RegisterOperandAccess::Use
                || operand.fixed_view.is_none())
        {
            continue;
        }
        if operand.class != original_ref.class {
            return Err(FixedOccurrencesError::SourceMismatch);
        }
        if original_ref.origin == VirtualRegisterOrigin::ActivationOwner {
            // A suspension crossing reads the worker pointer in its incoming
            // register. A copy would no longer identify that execution owner.
            if original_ref.entry_fixed_view.is_none()
                || operand.fixed_view != original_ref.entry_fixed_view
                || operand.access != RegisterOperandAccess::Use
                || operand.tied_to.is_some()
                || operand.early_clobber
            {
                return Err(FixedOccurrencesError::ConstraintMismatch);
            }
            continue;
        }
        if copy_rows.i64_row.operands.is_empty() {
            return Err(FixedOccurrencesError::ConstraintMismatch);
        }
        let Some((copy_kind, copy_row)) = select_copy_row(copy_rows, original_ref) else {
            continue;
        };
        admit_copy_kind(copy_kind, copy_row, original_ref)?;
        let regs = registers.get_or_insert_with(|| base_registers.to_vec());
        let original = regs[original_index].clone();
        let fresh = VirtualRegisterId(take_identity(&mut copies.next_register)?);
        let mut temporary = original.clone();
        temporary.id = fresh;
        temporary.entry_fixed_view = None;
        let reads = matches!(
            operand.access,
            RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
        );
        let writes = matches!(
            operand.access,
            RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
        );
        if reads {
            let id = SelectedInstructionId(take_identity(&mut copies.next_instruction)?);
            if let SelectedInstructionKind::NormalizedForeignCall { ordinal, .. } = instruction.kind
                && let VirtualRegisterOrigin::InstructionResult {
                    instruction: producer,
                    ..
                } = original.origin
            {
                copies.foreign_inputs.push((ordinal, producer, id));
            }
            before.push(copy(
                copy_kind,
                copy_row,
                id,
                original.id,
                fresh,
                &original,
                operations,
            ));
            temporary.origin =
                if let VirtualRegisterOrigin::InstructionScratch { .. } = original.origin {
                    VirtualRegisterOrigin::InstructionScratch {
                        instruction: id,
                        operand: copy_row.operands[1].operand,
                    }
                } else {
                    origin_at(original.origin, id)?
                };
        } else {
            temporary.origin = origin_at(original.origin, instruction_id)?;
        }
        if writes {
            let id = SelectedInstructionId(take_identity(&mut copies.next_instruction)?);
            after.push(copy(
                copy_kind,
                copy_row,
                id,
                fresh,
                original.id,
                &original,
                &[],
            ));
            regs[original_index].origin = origin_at(original.origin, id)?;
        }
        regs.push(temporary);
        operand.virtual_register = fresh;
        changed = true;
    }
    Ok(changed)
}

// Resolves non-identity `tied_to` operand slot IDs: uses a dense flat table
// when slot IDs are compact (<= 4096 and <= 4 * len + 32), falling back to a
// sorted table with binary search for sparse slot numbers.
enum OperandSlotLookup {
    Dense(Vec<u32>),
    Sorted(Vec<(u16, usize)>),
}

impl OperandSlotLookup {
    fn build(operands: &[selected_instructions::SelectedOperand]) -> Self {
        let max_slot = operands
            .iter()
            .map(|operand| operand.operand as usize)
            .max()
            .unwrap_or(0);
        if max_slot <= 4096 && max_slot <= operands.len().saturating_mul(4).saturating_add(32) {
            let mut slot_positions = vec![u32::MAX; max_slot + 1];
            for (operand_index, operand) in operands.iter().enumerate() {
                let slot = operand.operand as usize;
                if slot_positions[slot] == u32::MAX {
                    slot_positions[slot] = operand_index as u32;
                }
            }
            Self::Dense(slot_positions)
        } else {
            let mut entries: Vec<(u16, usize)> = operands
                .iter()
                .enumerate()
                .map(|(operand_index, operand)| (operand.operand, operand_index))
                .collect();
            entries.sort_unstable();
            Self::Sorted(entries)
        }
    }

    fn find(&self, target_slot: u16) -> Option<usize> {
        match self {
            Self::Dense(slot_positions) => slot_positions
                .get(target_slot as usize)
                .copied()
                .filter(|&position| position != u32::MAX)
                .map(|position| position as usize),
            Self::Sorted(entries) => {
                let position = entries.partition_point(|&(slot, _)| slot < target_slot);
                entries
                    .get(position)
                    .filter(|&&(slot, _)| slot == target_slot)
                    .map(|&(_, operand_index)| operand_index)
            }
        }
    }
}

fn resolve_tied_operand_index(
    operands: &[selected_instructions::SelectedOperand],
    slots_are_identity: bool,
    slot_lookup: &mut Option<OperandSlotLookup>,
    target_slot: u16,
) -> Result<usize, FixedOccurrencesError> {
    if slots_are_identity {
        let direct_index = target_slot as usize;
        if direct_index < operands.len() {
            return Ok(direct_index);
        }
        return Err(FixedOccurrencesError::ConstraintMismatch);
    }
    let lookup = slot_lookup.get_or_insert_with(|| OperandSlotLookup::build(operands));
    lookup
        .find(target_slot)
        .ok_or(FixedOccurrencesError::ConstraintMismatch)
}

fn validate_tied_operands(instruction: &SelectedInstruction) -> Result<(), FixedOccurrencesError> {
    let operands = &instruction.operands;
    let mut has_tied = false;
    let mut slots_are_identity = true;
    for (operand_index, operand) in operands.iter().enumerate() {
        has_tied |= operand.tied_to.is_some();
        slots_are_identity &= operand.operand as usize == operand_index;
    }
    if !has_tied {
        return Ok(());
    }
    let mut slot_lookup: Option<OperandSlotLookup> = None;
    for operand in operands {
        if let Some(tied_slot) = operand.tied_to {
            resolve_tied_operand_index(operands, slots_are_identity, &mut slot_lookup, tied_slot)?;
        }
    }
    Ok(())
}

fn find_component_root(parent_links: &mut [usize], mut operand_index: usize) -> usize {
    while parent_links[operand_index] != operand_index {
        let grandparent = parent_links[parent_links[operand_index]];
        parent_links[operand_index] = grandparent;
        operand_index = grandparent;
    }
    operand_index
}

fn close_tied_fixed_components(
    operands: &[selected_instructions::SelectedOperand],
    local_selected: &mut [bool],
    slots_are_identity: bool,
    parent_links: &mut [usize],
    component_fixed: &mut [bool],
) -> Result<(), FixedOccurrencesError> {
    let operand_count = operands.len();
    for operand_index in 0..operand_count {
        parent_links[operand_index] = operand_index;
        component_fixed[operand_index] = local_selected[operand_index];
    }
    let mut slot_lookup: Option<OperandSlotLookup> = None;
    for (operand_index, operand) in operands.iter().enumerate() {
        let Some(tied_slot) = operand.tied_to else {
            continue;
        };
        let other_index =
            resolve_tied_operand_index(operands, slots_are_identity, &mut slot_lookup, tied_slot)?;
        let root_left = find_component_root(parent_links, operand_index);
        let root_right = find_component_root(parent_links, other_index);
        if root_left != root_right {
            parent_links[root_right] = root_left;
            component_fixed[root_left] |= component_fixed[root_right];
        }
    }
    for (operand_index, selected_slot) in local_selected.iter_mut().enumerate() {
        let root = find_component_root(parent_links, operand_index);
        *selected_slot = component_fixed[root];
    }
    Ok(())
}

fn append_fixed_component(
    instruction: &SelectedInstruction,
    operand_selected: &mut Vec<bool>,
) -> Result<usize, FixedOccurrencesError> {
    let operands = &instruction.operands;
    let start = operand_selected.len();
    let mut has_fixed = false;
    let mut has_tied = false;
    let mut slots_are_identity = true;
    for (operand_index, operand) in operands.iter().enumerate() {
        let fixed = operand.fixed_view.is_some();
        has_fixed |= fixed;
        has_tied |= operand.tied_to.is_some();
        slots_are_identity &= operand.operand as usize == operand_index;
        operand_selected.push(fixed);
    }
    if !has_tied {
        return Ok(start);
    }
    if !has_fixed {
        let mut slot_lookup: Option<OperandSlotLookup> = None;
        for operand in operands {
            if let Some(tied_slot) = operand.tied_to {
                resolve_tied_operand_index(
                    operands,
                    slots_are_identity,
                    &mut slot_lookup,
                    tied_slot,
                )?;
            }
        }
        return Ok(start);
    }
    let local_selected = &mut operand_selected[start..];
    let operand_count = operands.len();
    // Common instructions have <= 32 operands, so keep the union-find scratch
    // on the stack and only heap-allocate for unusually wide instructions.
    if operand_count <= 32 {
        let mut parent_links = [0usize; 32];
        let mut component_fixed = [false; 32];
        close_tied_fixed_components(
            operands,
            local_selected,
            slots_are_identity,
            &mut parent_links[..operand_count],
            &mut component_fixed[..operand_count],
        )?;
    } else {
        let mut parent_links = vec![0usize; operand_count];
        let mut component_fixed = vec![false; operand_count];
        close_tied_fixed_components(
            operands,
            local_selected,
            slots_are_identity,
            &mut parent_links,
            &mut component_fixed,
        )?;
    }
    Ok(start)
}

fn take_identity(next: &mut u32) -> Result<u32, FixedOccurrencesError> {
    let identity = *next;
    *next = next
        .checked_add(1)
        .ok_or(FixedOccurrencesError::IdentityOverflow)?;
    Ok(identity)
}

const NO_ROSTER_INDEX: u32 = u32::MAX;

#[derive(Default)]
struct FixedOccurrenceScratch {
    selected_registers: Vec<VirtualRegisterId>,
    operand_selected: Vec<bool>,
    instruction_spans: Vec<(SelectedInstructionId, usize, usize)>,
    dense_roster: Vec<u32>,
    registers: Vec<PreparedOccurrenceRegister>,
    instructions: Vec<PreparedInstruction>,
    prepared_operands: Vec<u32>,
    roster: Vec<(VirtualRegisterId, bool, OccurrenceReferences, Option<usize>)>,
    settlement_offsets: Vec<u32>,
    settlement_indices: Vec<u32>,
    settlement_block_indices: Vec<usize>,
    before_buf: Vec<SelectedInstruction>,
    after_buf: Vec<SelectedInstruction>,
}

struct OccurrencePlan<'a> {
    registers: &'a [PreparedOccurrenceRegister], // Sorted by `VirtualRegisterId`, indexed by roster slot.
    instructions: &'a [PreparedInstruction], // One entry per body instruction + block terminator in CFG order.
    prepared_operands: &'a [u32], // Flat operand-to-roster-slot table (`NO_ROSTER_INDEX` when unconstrained).
}

impl OccurrencePlan<'_> {
    fn instruction_operands(&self, instruction: &PreparedInstruction) -> &[u32] {
        let start = instruction.operand_start as usize;
        &self.prepared_operands[start..start + instruction.operand_len as usize]
    }
}

struct PreparedInstruction {
    id: SelectedInstructionId,
    operand_start: u32,
    operand_len: u32,
}

struct PreparedOccurrenceRegister {
    id: VirtualRegisterId,
    source_index: usize,
    instruction_local: bool,
}

#[derive(Clone, Copy)]
struct OccurrenceReference {
    block_index: usize,
    position: usize,
    is_transport: bool,
    access: RegisterOperandAccess,
    is_def_unconstrained: bool,
    constrained: bool,
    destructive_prefix: usize,
}

// Fixed-capacity buffer of at most 4 references: we only consider a register
// `instruction_local` when it has <= 3 references, so recording a 4th entry is
// enough to disqualify it without heap allocation.
#[derive(Clone, Copy)]
struct OccurrenceReferences {
    len: u8,
    entries: [Option<OccurrenceReference>; 4],
}

impl OccurrenceReferences {
    fn new() -> Self {
        Self {
            len: 0,
            entries: [None; 4],
        }
    }

    fn len(&self) -> usize {
        self.len as usize
    }

    fn is_empty(&self) -> bool {
        self.len == 0
    }

    fn push(&mut self, entry: OccurrenceReference) {
        if (self.len as usize) < self.entries.len() {
            self.entries[self.len as usize] = Some(entry);
            self.len += 1;
        }
    }

    fn iter(&self) -> impl Iterator<Item = &OccurrenceReference> {
        self.entries[..self.len as usize]
            .iter()
            .filter_map(Option::as_ref)
    }

    fn first(&self) -> Option<&OccurrenceReference> {
        self.entries[0].as_ref()
    }

    fn last(&self) -> Option<&OccurrenceReference> {
        let count = self.len as usize;
        if count == 0 {
            None
        } else {
            self.entries[count - 1].as_ref()
        }
    }
}

fn lookup_roster(
    roster: &[(VirtualRegisterId, bool, OccurrenceReferences, Option<usize>)],
    dense_roster: Option<&[u32]>,
    register: VirtualRegisterId,
) -> Option<usize> {
    if let Some(dense) = dense_roster {
        dense
            .get(register.0 as usize)
            .copied()
            .filter(|&index| index != u32::MAX)
            .map(|index| index as usize)
    } else {
        roster.binary_search_by_key(&register, |entry| entry.0).ok()
    }
}

struct RewriteScratch<'a> {
    settlement_offsets: &'a mut Vec<u32>,
    settlement_indices: &'a mut Vec<u32>,
    settlement_block_indices: &'a mut Vec<usize>,
    before_buf: &'a mut Vec<SelectedInstruction>,
    after_buf: &'a mut Vec<SelectedInstruction>,
}

fn local_occurrence_registers<'a>(
    function: &SelectedFunction,
    total_instructions: usize,
    total_operands: usize,
    scratch: &'a mut FixedOccurrenceScratch,
) -> Result<(OccurrencePlan<'a>, RewriteScratch<'a>), FixedOccurrencesError> {
    scratch.selected_registers.clear();
    scratch.operand_selected.clear();
    scratch.operand_selected.reserve(total_operands);
    scratch.instruction_spans.clear();
    scratch.instruction_spans.reserve(total_instructions);
    scratch.registers.clear();
    scratch.instructions.clear();
    scratch.prepared_operands.clear();
    for instruction in function.blocks.iter().flat_map(|block| {
        block.instructions.iter().chain(std::iter::once(
            selected_instructions::terminator_instruction(&block.terminator),
        ))
    }) {
        let start = append_fixed_component(instruction, &mut scratch.operand_selected)?;
        let components = &scratch.operand_selected[start..];
        scratch.selected_registers.extend(
            instruction
                .operands
                .iter()
                .zip(components)
                .filter_map(|(operand, &selected)| selected.then_some(operand.virtual_register)),
        );
        scratch
            .instruction_spans
            .push((instruction.id, start, instruction.operands.len()));
    }
    if scratch.selected_registers.is_empty() {
        return Ok((
            OccurrencePlan {
                registers: &scratch.registers,
                instructions: &scratch.instructions,
                prepared_operands: &scratch.prepared_operands,
            },
            RewriteScratch {
                settlement_offsets: &mut scratch.settlement_offsets,
                settlement_indices: &mut scratch.settlement_indices,
                settlement_block_indices: &mut scratch.settlement_block_indices,
                before_buf: &mut scratch.before_buf,
                after_buf: &mut scratch.after_buf,
            },
        ));
    }
    if scratch.selected_registers.len() > 1 {
        scratch.selected_registers.sort_unstable();
        scratch.selected_registers.dedup();
    }
    scratch.roster.clear();
    scratch.roster.extend(
        scratch
            .selected_registers
            .iter()
            .copied()
            .map(|identity| (identity, false, OccurrenceReferences::new(), None)),
    );
    let roster = &mut scratch.roster;
    let dense_limit = function
        .virtual_registers
        .len()
        .saturating_mul(4)
        .saturating_add(256);
    let dense_roster = if let Some(&max_id) = roster
        .last()
        .map(|entry| &entry.0.0)
        .filter(|&&max_id| (max_id as usize) <= dense_limit && roster.len() < u32::MAX as usize)
    {
        scratch.dense_roster.clear();
        scratch.dense_roster.resize(max_id as usize + 1, u32::MAX);
        for (index, entry) in roster.iter().enumerate() {
            scratch.dense_roster[entry.0.0 as usize] = index as u32;
        }
        Some(scratch.dense_roster.as_slice())
    } else {
        None
    };
    for (source_index, register) in function.virtual_registers.iter().enumerate() {
        if let Some(position) = lookup_roster(roster, dense_roster, register.id) {
            if roster[position].3.replace(source_index).is_some() {
                return Err(FixedOccurrencesError::SourceMismatch);
            }
            roster[position].1 = register.entry_fixed_view.is_some();
        }
    }
    let mut instruction_spans = scratch.instruction_spans.iter().copied();
    scratch.instructions.reserve(total_instructions);
    scratch.prepared_operands.reserve(total_operands);
    for (block_index, block) in function.blocks.iter().enumerate() {
        for successor in selected_instructions::terminator_successors(&block.terminator) {
            let mut escape = |register| {
                if let Some(index) = lookup_roster(roster, dense_roster, register) {
                    roster[index].1 = true;
                }
            };
            super::runtime_split::visit_structural_registers(successor, &mut escape);
            for binding in &successor.bindings {
                if let selected_instructions::SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                {
                    escape(argument);
                    escape(parameter);
                }
            }
        }
        // Prefix sum of non-transport instructions in this block so we can test
        // in O(1) whether any real instruction sits between a register's first
        // and last reference.
        let mut destructive_prefix = 0usize;
        for (position, instruction) in block
            .instructions
            .iter()
            .chain(std::iter::once(
                selected_instructions::terminator_instruction(&block.terminator),
            ))
            .enumerate()
        {
            let (identity, comp_start, comp_len) = instruction_spans
                .next()
                .ok_or(FixedOccurrencesError::SourceMismatch)?;
            if identity != instruction.id || comp_len != instruction.operands.len() {
                return Err(FixedOccurrencesError::SourceMismatch);
            }
            let components = &scratch.operand_selected[comp_start..comp_start + comp_len];
            let operand_start = u32::try_from(scratch.prepared_operands.len())
                .map_err(|_| FixedOccurrencesError::IdentityOverflow)?;
            let operand_len =
                u32::try_from(comp_len).map_err(|_| FixedOccurrencesError::IdentityOverflow)?;
            let is_transport = transport_kind(instruction.kind);
            for (operand_index, operand) in instruction.operands.iter().enumerate() {
                let Some(index) = lookup_roster(roster, dense_roster, operand.virtual_register)
                else {
                    scratch.prepared_operands.push(NO_ROSTER_INDEX);
                    continue;
                };
                let encoded = if components[operand_index] {
                    u32::try_from(index)
                        .ok()
                        .filter(|&slot| slot != NO_ROSTER_INDEX)
                        .ok_or(FixedOccurrencesError::IdentityOverflow)?
                } else {
                    NO_ROSTER_INDEX
                };
                scratch.prepared_operands.push(encoded);
                roster[index].2.push(OccurrenceReference {
                    block_index,
                    position,
                    is_transport,
                    access: operand.access,
                    is_def_unconstrained: operand.access == RegisterOperandAccess::Def
                        && operand.fixed_view.is_none()
                        && operand.tied_to.is_none()
                        && !operand.early_clobber,
                    constrained: components[operand_index],
                    destructive_prefix,
                });
            }
            scratch.instructions.push(PreparedInstruction {
                id: instruction.id,
                operand_start,
                operand_len,
            });
            destructive_prefix += usize::from(!is_transport);
        }
    }
    if instruction_spans.next().is_some() {
        return Err(FixedOccurrencesError::SourceMismatch);
    }
    scratch.registers.reserve(roster.len());
    for &(register, escapes, ref references, index) in roster.iter() {
        scratch.registers.push(PreparedOccurrenceRegister {
            id: register,
            source_index: index.ok_or(FixedOccurrencesError::SourceMismatch)?,
            instruction_local: false,
        });
        if escapes || references.is_empty() || references.len() > 3 {
            continue;
        }
        let mut constrained = references.iter().filter(|reference| reference.constrained);
        let Some(occurrence) = constrained.next() else {
            continue;
        };
        if constrained.next().is_some()
            || references
                .iter()
                .any(|reference| reference.block_index != occurrence.block_index)
        {
            continue;
        }
        let Some(first) = references.first() else {
            continue;
        };
        let Some(last) = references.last() else {
            continue;
        };
        if first.position < last.position {
            let between = last.destructive_prefix
                - first.destructive_prefix
                - usize::from(!first.is_transport);
            let occurrence_inside = usize::from(
                occurrence.position > first.position
                    && occurrence.position < last.position
                    && !occurrence.is_transport,
            );
            if between != occurrence_inside {
                continue;
            }
        }
        let compatible = references.iter().all(|reference| {
            reference.constrained
                || reference.is_transport
                || (occurrence.access == RegisterOperandAccess::Use
                    && reference.position < occurrence.position
                    && reference.is_def_unconstrained)
        });
        if compatible && (references.len() > 1 || occurrence.access == RegisterOperandAccess::Def) {
            scratch
                .registers
                .last_mut()
                .ok_or(FixedOccurrencesError::SourceMismatch)?
                .instruction_local = true;
        }
    }
    Ok((
        OccurrencePlan {
            registers: &scratch.registers,
            instructions: &scratch.instructions,
            prepared_operands: &scratch.prepared_operands,
        },
        RewriteScratch {
            settlement_offsets: &mut scratch.settlement_offsets,
            settlement_indices: &mut scratch.settlement_indices,
            settlement_block_indices: &mut scratch.settlement_block_indices,
            before_buf: &mut scratch.before_buf,
            after_buf: &mut scratch.after_buf,
        },
    ))
}

fn transport_kind(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::CopyI64
            | SelectedInstructionKind::CopyFloat64
            | SelectedInstructionKind::PackedCopy128Reg
            | SelectedInstructionKind::PackedCopy256Reg
            | SelectedInstructionKind::PackedCopy512Reg
            | SelectedInstructionKind::Float32ToBits
            | SelectedInstructionKind::Float64ToBits
            | SelectedInstructionKind::BitsToFloat32
            | SelectedInstructionKind::BitsToFloat64
            | SelectedInstructionKind::ZeroExtendU8
            | SelectedInstructionKind::ZeroExtendU16
            | SelectedInstructionKind::ZeroExtendU32
            | SelectedInstructionKind::ExtendIntegerWord(_)
            | SelectedInstructionKind::SignExtendI8
            | SelectedInstructionKind::SignExtendI16
            | SelectedInstructionKind::SignExtendI32
    )
}

fn select_copy_row<'a>(
    copy_rows: CopyRows<'a>,
    register: &VirtualRegister,
) -> Option<(SelectedInstructionKind, &'a RegisterInstructionConstraint)> {
    let copy_class = copy_rows.i64_row.operands.first()?.class;
    if register.class == copy_class {
        return Some((SelectedInstructionKind::CopyI64, copy_rows.i64_row));
    }
    if matches!(register.scalar_type, ScalarType::IeeeFloat(_))
        && let Some(f64_row) = copy_rows.float64
        && f64_row
            .operands
            .first()
            .is_some_and(|operand| operand.class == register.class)
    {
        return Some((SelectedInstructionKind::CopyFloat64, f64_row));
    }
    if matches!(register.scalar_type, ScalarType::Integer(integer) if integer.bits() == Some(128))
        && let Some(p128_row) = copy_rows.packed128
        && p128_row
            .operands
            .first()
            .is_some_and(|operand| operand.class == register.class)
    {
        return Some((SelectedInstructionKind::PackedCopy128Reg, p128_row));
    }
    if matches!(register.scalar_type, ScalarType::Integer(integer) if integer.bits() == Some(256))
        && let Some(p256_row) = copy_rows.packed256
        && p256_row
            .operands
            .first()
            .is_some_and(|operand| operand.class == register.class)
    {
        return Some((SelectedInstructionKind::PackedCopy256Reg, p256_row));
    }
    if matches!(register.scalar_type, ScalarType::Integer(integer) if integer.bits() == Some(512))
        && let Some(vector_row) = copy_rows.packed512
        && vector_row
            .operands
            .first()
            .is_some_and(|operand| operand.class == register.class)
    {
        return Some((SelectedInstructionKind::PackedCopy512Reg, vector_row));
    }
    None
}

#[cfg(test)]
fn admit_copy(
    row: &RegisterInstructionConstraint,
    register: &VirtualRegister,
) -> Result<(), FixedOccurrencesError> {
    admit_copy_kind(SelectedInstructionKind::CopyI64, row, register)
}

fn admit_copy_kind(
    kind: SelectedInstructionKind,
    row: &RegisterInstructionConstraint,
    register: &VirtualRegister,
) -> Result<(), FixedOccurrencesError> {
    let payload = match (kind, register.scalar_type) {
        (
            SelectedInstructionKind::CopyI64 | SelectedInstructionKind::CopyFloat64,
            ScalarType::Callable(_) | ScalarType::Boolean | ScalarType::IeeeFloat(_),
        ) => true,
        (
            SelectedInstructionKind::CopyI64 | SelectedInstructionKind::CopyFloat64,
            ScalarType::Integer(integer),
        ) => matches!(integer.bits(), Some(1..=64)),
        (SelectedInstructionKind::PackedCopy128Reg, ScalarType::Integer(integer)) => {
            integer.bits() == Some(128)
        }
        (SelectedInstructionKind::PackedCopy256Reg, ScalarType::Integer(integer)) => {
            integer.bits() == Some(256)
        }
        (SelectedInstructionKind::PackedCopy512Reg, ScalarType::Integer(integer)) => {
            integer.bits() == Some(512)
        }
        _ => false,
    };
    if !payload {
        return Err(FixedOccurrencesError::UnsupportedCarrier);
    }
    let flexible = |operand: &register_model::RegisterOperandConstraint, access| {
        operand.class == register.class
            && operand.access == access
            && operand.fixed_view.is_none()
            && operand.tied_to.is_none()
            && !operand.early_clobber
    };
    if row.operands.len() != 2
        || !flexible(&row.operands[0], RegisterOperandAccess::Use)
        || !flexible(&row.operands[1], RegisterOperandAccess::Def)
        || !row.implicit_uses.is_empty()
        || !row.implicit_defs.is_empty()
        || !row.clobbers.is_empty()
    {
        return Err(FixedOccurrencesError::CopyConstraintMismatch {
            register: register.id,
            class: register.class,
        });
    }
    Ok(())
}

fn origin_at(
    origin: VirtualRegisterOrigin,
    instruction: SelectedInstructionId,
) -> Result<VirtualRegisterOrigin, FixedOccurrencesError> {
    Ok(match origin {
        VirtualRegisterOrigin::InstructionResult { source_value, .. }
        | VirtualRegisterOrigin::EntryParameter { source_value, .. }
        | VirtualRegisterOrigin::BlockParameter { source_value, .. } => {
            VirtualRegisterOrigin::InstructionResult {
                instruction,
                source_value,
            }
        }
        VirtualRegisterOrigin::StructuralObservation {
            place, byte_offset, ..
        }
        | VirtualRegisterOrigin::AbiTransport {
            place, byte_offset, ..
        } => VirtualRegisterOrigin::AbiTransport {
            instruction,
            place,
            byte_offset,
        },
        VirtualRegisterOrigin::ActivationOwner
        | VirtualRegisterOrigin::InstructionScratch { .. }
        | VirtualRegisterOrigin::ScalarAbiAddress { .. }
        | VirtualRegisterOrigin::SpillAddress { .. }
        | VirtualRegisterOrigin::StructuralParameter { .. } => {
            return Err(FixedOccurrencesError::UnsupportedCarrier);
        }
    })
}

fn copy(
    kind: SelectedInstructionKind,
    row: &RegisterInstructionConstraint,
    id: SelectedInstructionId,
    input: VirtualRegisterId,
    output: VirtualRegisterId,
    register: &VirtualRegister,
    operations: &[semantic_vocabulary::OperationId],
) -> SelectedInstruction {
    let mut instruction = copy_shaped(
        id,
        kind,
        row,
        input,
        output,
        selected_instructions::SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: operations.to_vec(),
                ..Default::default()
            },
        ),
    );
    match register.origin {
        VirtualRegisterOrigin::InstructionResult { source_value, .. }
        | VirtualRegisterOrigin::EntryParameter { source_value, .. }
        | VirtualRegisterOrigin::BlockParameter { source_value, .. } => {
            instruction.provenance.values.push(source_value)
        }
        VirtualRegisterOrigin::ActivationOwner
        | VirtualRegisterOrigin::InstructionScratch { .. }
        | VirtualRegisterOrigin::StructuralObservation { .. }
        | VirtualRegisterOrigin::ScalarAbiAddress { .. }
        | VirtualRegisterOrigin::SpillAddress { .. }
        | VirtualRegisterOrigin::StructuralParameter { .. }
        | VirtualRegisterOrigin::AbiTransport { .. } => {}
    }
    instruction
}
#[cfg(test)]
mod component_tests {
    use super::*;
    use register_model::{RegisterConstraintKey, RegisterViewId};
    use selected_instructions::{SelectedInstructionProvenance, SelectedOperand};

    fn make_operand(
        operand: u16,
        fixed_view: Option<u16>,
        tied_to: Option<u16>,
    ) -> SelectedOperand {
        SelectedOperand {
            operand,
            virtual_register: VirtualRegisterId(operand as u32),
            access: RegisterOperandAccess::Use,
            class: RegisterClassId(0),
            fixed_view: fixed_view.map(RegisterViewId),
            tied_to,
            early_clobber: false,
        }
    }

    fn make_instruction(operands: Vec<SelectedOperand>) -> SelectedInstruction {
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::CopyI64,
            constraint: RegisterConstraintKey::instruction(0),
            operands: operands.into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        }
    }

    #[test]
    fn append_fixed_component_closes_chained_and_non_identity_ties() {
        // Non-identity operand slot ids: 100 -> 200 -> 300 (fixed), while 400 -> 500 stays unfixed.
        let instruction = make_instruction(vec![
            make_operand(100, None, Some(200)),
            make_operand(200, None, Some(300)),
            make_operand(300, Some(7), None),
            make_operand(400, None, Some(500)),
            make_operand(500, None, None),
        ]);
        let mut selected = Vec::new();
        let start = append_fixed_component(&instruction, &mut selected).expect("valid ties");
        assert_eq!(start, 0);
        assert_eq!(selected, vec![true, true, true, false, false]);
    }

    #[test]
    fn append_fixed_component_handles_heap_path_over_32_operands() {
        let mut operands = Vec::new();
        for slot in 0u16..40u16 {
            let tied_to = if slot < 38 { Some(slot + 1) } else { None };
            let fixed = (slot == 38).then_some(3);
            operands.push(make_operand(slot, fixed, tied_to));
        }
        let instruction = make_instruction(operands);
        let mut selected = Vec::new();
        append_fixed_component(&instruction, &mut selected).expect("valid long chain");
        assert_eq!(selected.len(), 40);
        assert!(selected[..39].iter().all(|&flag| flag));
        assert!(!selected[39]);
    }

    #[test]
    fn append_fixed_component_rejects_dangling_tie_with_or_without_fixed() {
        let unfixed = make_instruction(vec![make_operand(0, None, Some(99))]);
        let mut selected = Vec::new();
        assert_eq!(
            append_fixed_component(&unfixed, &mut selected),
            Err(FixedOccurrencesError::ConstraintMismatch)
        );
        assert_eq!(
            validate_tied_operands(&unfixed),
            Err(FixedOccurrencesError::ConstraintMismatch)
        );

        let fixed = make_instruction(vec![
            make_operand(0, Some(1), None),
            make_operand(1, None, Some(77)),
        ]);
        selected.clear();
        assert_eq!(
            append_fixed_component(&fixed, &mut selected),
            Err(FixedOccurrencesError::ConstraintMismatch)
        );
    }
}

#[cfg(test)]
mod width_tests;
