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
    i64_row: &'a RegisterInstructionConstraint,
    float64: Option<&'a RegisterInstructionConstraint>,
    packed128: Option<&'a RegisterInstructionConstraint>,
    packed256: Option<&'a RegisterInstructionConstraint>,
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
    let keys = environment.selected_keys();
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
    };
    let base_plan = source.selected_plan();
    let function_count = base_plan.functions.len();
    let process_function =
        |function_index: usize| -> Result<Option<Arc<SelectedFunction>>, FixedOccurrencesError> {
            let function = &base_plan.functions[function_index];
            let operand_count = function
                .blocks
                .total_operand_count()
                .ok_or(FixedOccurrencesError::IdentityOverflow)?;
            let transport_count = super::function_transports(function)
                .ok_or(FixedOccurrencesError::IdentityOverflow)?;
            let mut constrained_operand_bound = 0usize;
            let mut tie_steps = 0usize;
            for instruction in function.instructions().chain(
                function
                    .blocks
                    .iter()
                    .map(|block| selected_instructions::terminator_instruction(&block.terminator)),
            ) {
                let arity = instruction.operands.len();
                if instruction
                    .operands
                    .iter()
                    .any(|operand| operand.fixed_view.is_some())
                {
                    constrained_operand_bound = constrained_operand_bound
                        .checked_add(arity)
                        .ok_or(FixedOccurrencesError::IdentityOverflow)?;
                }
                let ties = instruction
                    .operands
                    .iter()
                    .filter(|operand| operand.tied_to.is_some())
                    .count();
                let step = arity
                    .checked_mul(2)
                    .and_then(|base| {
                        base.checked_add(
                            ties.checked_mul(arity)?
                                .checked_mul(arity.checked_add(1)?)?
                                .checked_mul(2)?,
                        )
                    })
                    .ok_or(FixedOccurrencesError::IdentityOverflow)?;
                tie_steps = tie_steps
                    .checked_add(step)
                    .ok_or(FixedOccurrencesError::IdentityOverflow)?;
            }
            let register_depth =
                usize::BITS as usize - constrained_operand_bound.max(1).leading_zeros() as usize;
            let settlement_steps = function
                .blocks
                .len()
                .checked_mul(function.boundary_settlements.len())
                .ok_or(FixedOccurrencesError::IdentityOverflow)?;
            let steps = super::function_scan(function)
                .and_then(|scan| scan.checked_mul(10))
                .and_then(|steps| {
                    steps.checked_add(operand_count.checked_mul(register_depth.checked_add(16)?)?)
                })
                .and_then(|steps| {
                    steps.checked_add(
                        transport_count
                            .checked_mul(register_depth.checked_mul(2)?.checked_add(4)?)?,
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
            rewrite_function(function, copy_rows, constrained_operand_bound)
        };
    let updates: Vec<Result<Option<Arc<SelectedFunction>>, FixedOccurrencesError>> =
        if function_count > 1 && worker_budget::current_workers() > 1 {
            use worker_budget::prelude::*;
            (0..function_count)
                .into_par_iter()
                .map(process_function)
                .collect()
        } else {
            (0..function_count).map(process_function).collect()
        };
    let mut transformed = base_plan.clone();
    for (function_index, update) in updates.into_iter().enumerate() {
        if let Some(updated) = update? {
            transformed
                .functions
                .replace_shared(function_index, updated);
        }
    }
    Ok(super::sealed!(
        ValidatedFixedOccurrences,
        FixedOccurrencesReceipt,
        source,
        transformed
    ))
}

fn bounded_settlements(function: &SelectedFunction) -> Result<(), FixedOccurrencesError> {
    for block in &function.blocks {
        if u32::try_from(block.instructions.len()).is_err() {
            return Err(FixedOccurrencesError::IdentityOverflow);
        }
        for settlement in &function.boundary_settlements {
            if settlement.block == block.id
                && (settlement.instruction_index as usize) > block.instructions.len()
            {
                return Err(FixedOccurrencesError::SourceMismatch);
            }
        }
    }
    Ok(())
}

fn rewrite_function(
    function: &SelectedFunction,
    copy_rows: CopyRows<'_>,
    constrained_operand_bound: usize,
) -> Result<Option<Arc<SelectedFunction>>, FixedOccurrencesError> {
    let mut next_register = super::runtime_spill::next_register_id(function)
        .ok_or(FixedOccurrencesError::IdentityOverflow)?;
    let mut next_instruction = super::runtime_spill::next_instruction_id(function)
        .ok_or(FixedOccurrencesError::IdentityOverflow)?;
    if constrained_operand_bound == 0 {
        for instruction in function.instructions().chain(
            function
                .blocks
                .iter()
                .map(|block| selected_instructions::terminator_instruction(&block.terminator)),
        ) {
            for operand in &instruction.operands {
                if let Some(tied) = operand.tied_to
                    && !instruction
                        .operands
                        .iter()
                        .any(|candidate| candidate.operand == tied)
                {
                    return Err(FixedOccurrencesError::ConstraintMismatch);
                }
            }
        }
        bounded_settlements(function)?;
        return Ok(None);
    }
    let occurrences = local_occurrence_registers(function)?;
    if occurrences
        .registers
        .iter()
        .all(|register| register.instruction_local)
    {
        bounded_settlements(function)?;
        return Ok(None);
    }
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
            prepared.operands.iter().any(|slot| {
                slot.is_some_and(|roster_index| {
                    occurrences
                        .registers
                        .get(roster_index)
                        .is_none_or(|occ| !occ.instruction_local)
                })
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
                if original.id != prepared.id || original.operands.len() != prepared.operands.len()
                {
                    return Err(FixedOccurrencesError::SourceMismatch);
                }
            }
            for _ in 0..=block_inst_count {
                prepared_instructions.next();
            }
            for settlement in &function.boundary_settlements {
                if settlement.block == block.id
                    && (settlement.instruction_index as usize) > block_inst_count
                {
                    return Err(FixedOccurrencesError::SourceMismatch);
                }
            }
            continue;
        }
        let regs = registers.get_or_insert_with(|| function.virtual_registers.clone());
        let mut new_instructions = Vec::with_capacity(block_inst_count + 4);
        let mut positions = Vec::with_capacity(block_inst_count + 1);
        let mut block_changed = false;
        for original_inst in &block.instructions {
            positions.push(
                u32::try_from(new_instructions.len())
                    .map_err(|_| FixedOccurrencesError::IdentityOverflow)?,
            );
            let mut instruction = original_inst.clone();
            let (before, after) = materialize(
                &mut instruction,
                regs,
                &occurrences,
                prepared_instructions
                    .next()
                    .ok_or(FixedOccurrencesError::SourceMismatch)?,
                copy_rows,
                &mut next_register,
                &mut next_instruction,
            )?;
            if !before.is_empty()
                || !after.is_empty()
                || instruction.operands != original_inst.operands
            {
                block_changed = true;
            }
            new_instructions.extend(before);
            new_instructions.push(instruction);
            new_instructions.extend(after);
        }
        positions.push(
            u32::try_from(new_instructions.len())
                .map_err(|_| FixedOccurrencesError::IdentityOverflow)?,
        );
        for (settlement_idx, settlement) in function.boundary_settlements.iter().enumerate() {
            if settlement.block == block.id {
                let new_pos = *positions
                    .get(settlement.instruction_index as usize)
                    .ok_or(FixedOccurrencesError::SourceMismatch)?;
                if new_pos != settlement.instruction_index {
                    settlement_updates.push((settlement_idx, new_pos));
                }
            }
        }
        let mut new_terminator = block.terminator.clone();
        let (before, after) = materialize(
            control_mut(&mut new_terminator),
            regs,
            &occurrences,
            prepared_instructions
                .next()
                .ok_or(FixedOccurrencesError::SourceMismatch)?,
            copy_rows,
            &mut next_register,
            &mut next_instruction,
        )?;
        if !after.is_empty() {
            return Err(FixedOccurrencesError::ConstraintMismatch);
        }
        if !before.is_empty()
            || control_mut(&mut new_terminator).operands
                != selected_instructions::terminator_instruction(&block.terminator).operands
        {
            block_changed = true;
        }
        new_instructions.extend(before);
        if block_changed {
            block_updates.push((block_index, new_instructions, new_terminator));
        }
    }
    if prepared_instructions.next().is_some() {
        return Err(FixedOccurrencesError::SourceMismatch);
    }
    if !block_updates.is_empty() || !settlement_updates.is_empty() {
        let mut updated = function.clone();
        if let Some(regs) = registers {
            updated.virtual_registers = regs;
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
    registers: &mut Vec<VirtualRegister>,
    occurrences: &OccurrencePlan,
    prepared: &PreparedInstruction,
    copy_rows: CopyRows<'_>,
    next_register: &mut u32,
    next_instruction: &mut u32,
) -> Result<(Vec<SelectedInstruction>, Vec<SelectedInstruction>), FixedOccurrencesError> {
    if instruction.id != prepared.id || instruction.operands.len() != prepared.operands.len() {
        return Err(FixedOccurrencesError::SourceMismatch);
    }
    let mut before = Vec::new();
    let mut after = Vec::new();
    let operations = instruction.provenance.operations.clone();
    for (operand, roster_index) in instruction.operands.iter_mut().zip(&prepared.operands) {
        let Some(roster_index) = *roster_index else {
            continue;
        };
        let occurrence = occurrences
            .registers
            .get(roster_index)
            .ok_or(FixedOccurrencesError::SourceMismatch)?;
        if occurrence.id != operand.virtual_register {
            return Err(FixedOccurrencesError::SourceMismatch);
        }
        if occurrence.instruction_local {
            continue;
        }
        let original_index = occurrence.source_index;
        let original = registers[original_index].clone();
        if matches!(
            original.origin,
            VirtualRegisterOrigin::InstructionScratch { .. }
        ) {
            continue;
        }
        if operand.class != original.class {
            return Err(FixedOccurrencesError::SourceMismatch);
        }
        if original.origin == VirtualRegisterOrigin::ActivationOwner {
            // A suspension crossing reads the worker pointer in its incoming
            // register. A copy would no longer identify that execution owner.
            if original.entry_fixed_view.is_none()
                || operand.fixed_view != original.entry_fixed_view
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
        let Some((copy_kind, copy_row)) = select_copy_row(copy_rows, &original) else {
            continue;
        };
        admit_copy_kind(copy_kind, copy_row, &original)?;
        let fresh = VirtualRegisterId(take_identity(next_register)?);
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
            let id = SelectedInstructionId(take_identity(next_instruction)?);
            before.push(copy(
                copy_kind,
                copy_row,
                id,
                original.id,
                fresh,
                &original,
                &operations,
            ));
            temporary.origin = origin_at(original.origin, id)?;
        } else {
            temporary.origin = origin_at(original.origin, instruction.id)?;
        }
        if writes {
            let id = SelectedInstructionId(take_identity(next_instruction)?);
            after.push(copy(
                copy_kind,
                copy_row,
                id,
                fresh,
                original.id,
                &original,
                &[],
            ));
            registers[original_index].origin = origin_at(original.origin, id)?;
        }
        registers.push(temporary);
        operand.virtual_register = fresh;
    }
    Ok((before, after))
}

fn fixed_component(instruction: &SelectedInstruction) -> Result<Vec<bool>, FixedOccurrencesError> {
    let mut local: Vec<bool> = instruction
        .operands
        .iter()
        .map(|operand| operand.fixed_view.is_some())
        .collect();
    loop {
        let mut changed = false;
        for (index, operand) in instruction.operands.iter().enumerate() {
            if let Some(tied) = operand.tied_to {
                let other = instruction
                    .operands
                    .iter()
                    .position(|candidate| candidate.operand == tied)
                    .ok_or(FixedOccurrencesError::ConstraintMismatch)?;
                if local[index] != local[other] {
                    local[index] = true;
                    local[other] = true;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    Ok(local)
}

fn take_identity(next: &mut u32) -> Result<u32, FixedOccurrencesError> {
    let identity = *next;
    *next = next
        .checked_add(1)
        .ok_or(FixedOccurrencesError::IdentityOverflow)?;
    Ok(identity)
}

struct OccurrencePlan {
    registers: Vec<PreparedOccurrenceRegister>,
    instructions: Vec<PreparedInstruction>,
}

struct PreparedInstruction {
    id: SelectedInstructionId,
    operands: Vec<Option<usize>>,
}

struct PreparedOccurrenceRegister {
    id: VirtualRegisterId,
    source_index: usize,
    instruction_local: bool,
}

fn local_occurrence_registers(
    function: &SelectedFunction,
) -> Result<OccurrencePlan, FixedOccurrencesError> {
    let mut selected_registers = Vec::new();
    let mut instruction_components = Vec::new();
    for instruction in function.blocks.iter().flat_map(|block| {
        block.instructions.iter().chain(std::iter::once(
            selected_instructions::terminator_instruction(&block.terminator),
        ))
    }) {
        let components = fixed_component(instruction)?;
        selected_registers.extend(
            instruction
                .operands
                .iter()
                .zip(&components)
                .filter_map(|(operand, selected)| selected.then_some(operand.virtual_register)),
        );
        instruction_components.push((instruction.id, components));
    }
    selected_registers.sort_unstable();
    selected_registers.dedup();
    let mut roster: Vec<_> = selected_registers
        .into_iter()
        .map(|identity| (identity, false, Vec::new(), None))
        .collect();
    for (source_index, register) in function.virtual_registers.iter().enumerate() {
        if let Ok(position) = roster.binary_search_by_key(&register.id, |entry| entry.0) {
            if roster[position].3.replace(source_index).is_some() {
                return Err(FixedOccurrencesError::SourceMismatch);
            }
            roster[position].1 = register.entry_fixed_view.is_some();
        }
    }
    let mut instruction_components = instruction_components.into_iter();
    let mut instructions = Vec::new();
    for (block_index, block) in function.blocks.iter().enumerate() {
        for successor in selected_instructions::terminator_successors(&block.terminator) {
            let mut escape = |register| {
                if let Ok(index) = roster.binary_search_by_key(&register, |entry| entry.0) {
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
        let mut destructive_prefix = 0usize;
        for (position, instruction) in block
            .instructions
            .iter()
            .chain(std::iter::once(
                selected_instructions::terminator_instruction(&block.terminator),
            ))
            .enumerate()
        {
            let (identity, components) = instruction_components
                .next()
                .ok_or(FixedOccurrencesError::SourceMismatch)?;
            if identity != instruction.id {
                return Err(FixedOccurrencesError::SourceMismatch);
            }
            let mut prepared_operands = Vec::with_capacity(instruction.operands.len());
            for (operand_index, operand) in instruction.operands.iter().enumerate() {
                let Ok(index) =
                    roster.binary_search_by_key(&operand.virtual_register, |entry| entry.0)
                else {
                    prepared_operands.push(None);
                    continue;
                };
                prepared_operands.push(components[operand_index].then_some(index));
                if roster[index].2.len() < 4 {
                    roster[index].2.push((
                        block_index,
                        position,
                        instruction,
                        operand,
                        components[operand_index],
                        destructive_prefix,
                    ));
                }
            }
            instructions.push(PreparedInstruction {
                id: instruction.id,
                operands: prepared_operands,
            });
            destructive_prefix += usize::from(!transport_kind(instruction.kind));
        }
    }
    if instruction_components.next().is_some() {
        return Err(FixedOccurrencesError::SourceMismatch);
    }
    let mut registers = Vec::with_capacity(roster.len());
    for (register, escapes, references, index) in roster {
        registers.push(PreparedOccurrenceRegister {
            id: register,
            source_index: index.ok_or(FixedOccurrencesError::SourceMismatch)?,
            instruction_local: false,
        });
        if escapes || references.is_empty() || references.len() > 3 {
            continue;
        }
        let mut constrained = references.iter().filter(|reference| reference.4);
        let Some(occurrence) = constrained.next() else {
            continue;
        };
        if constrained.next().is_some()
            || references
                .iter()
                .any(|reference| reference.0 != occurrence.0)
        {
            continue;
        }
        let first = &references[0];
        let last = &references[references.len() - 1];
        if first.1 < last.1 {
            let between = last.5 - first.5 - usize::from(!transport_kind(first.2.kind));
            let occurrence_inside = usize::from(
                occurrence.1 > first.1
                    && occurrence.1 < last.1
                    && !transport_kind(occurrence.2.kind),
            );
            if between != occurrence_inside {
                continue;
            }
        }
        let compatible = references.iter().all(|reference| {
            reference.4
                || transport_kind(reference.2.kind)
                || (occurrence.3.access == RegisterOperandAccess::Use
                    && reference.3.access == RegisterOperandAccess::Def
                    && reference.1 < occurrence.1
                    && reference.3.fixed_view.is_none()
                    && reference.3.tied_to.is_none()
                    && !reference.3.early_clobber)
        });
        if compatible && (references.len() > 1 || occurrence.3.access == RegisterOperandAccess::Def)
        {
            registers
                .last_mut()
                .ok_or(FixedOccurrencesError::SourceMismatch)?
                .instruction_local = true;
        }
    }
    Ok(OccurrencePlan {
        registers,
        instructions,
    })
}

fn transport_kind(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::CopyI64
            | SelectedInstructionKind::CopyFloat64
            | SelectedInstructionKind::PackedCopy128Reg
            | SelectedInstructionKind::PackedCopy256Reg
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
            .is_some_and(|op| op.class == register.class)
    {
        return Some((SelectedInstructionKind::CopyFloat64, f64_row));
    }
    if matches!(register.scalar_type, ScalarType::Integer(integer) if integer.bits() == Some(128))
        && let Some(p128_row) = copy_rows.packed128
        && p128_row
            .operands
            .first()
            .is_some_and(|op| op.class == register.class)
    {
        return Some((SelectedInstructionKind::PackedCopy128Reg, p128_row));
    }
    if matches!(register.scalar_type, ScalarType::Integer(integer) if integer.bits() == Some(256))
        && let Some(p256_row) = copy_rows.packed256
        && p256_row
            .operands
            .first()
            .is_some_and(|op| op.class == register.class)
    {
        return Some((SelectedInstructionKind::PackedCopy256Reg, p256_row));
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
        _ => return Err(FixedOccurrencesError::UnsupportedCarrier),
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
        _ => {}
    }
    instruction
}
#[cfg(test)]
mod width_tests;
