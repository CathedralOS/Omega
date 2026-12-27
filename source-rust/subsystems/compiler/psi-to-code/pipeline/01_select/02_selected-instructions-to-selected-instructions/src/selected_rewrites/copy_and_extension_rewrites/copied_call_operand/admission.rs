// Support module for `copied_call_operand`: validates that a `CopyI64`
// producer can be folded into a subsequent call operand without violating
// constraint rows, fixed-view pinning, intervening clobbers, or post-call uses.

use crate::selected_rewrites::rewrites::operand_probes::{
    effect_declaration, last_definition_before,
};
use crate::selected_rewrites::successors::terminator_successors;
use optimization_core::OptimizationWorkBudget;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::RegisterOperandAccess;
use selected_instructions::{
    MachineSemanticKind, PreparedMachineEffectCatalog, SelectedFunction, SelectedInstruction,
    SelectedInstructionId, SelectedInstructionKind, VirtualRegisterId,
};

use super::CopiedCallOperandError;
use super::pair::{copied_call_operand_for, declared_consumer};
use crate::selected_rewrites::ValidatedSelectedAnalysis;
use crate::selected_rewrites::analyses::machine_effects::machine_semantic_kind;
use crate::selected_rewrites::rewrites::block_edges::{block_instructions, successor_mentions};

pub(crate) struct AdmittedPair<'source> {
    pub(crate) function: &'source SelectedFunction,
    pub(crate) block_index: usize, // Block containing both the `CopyI64` producer and the call consumer.
    pub(crate) position: usize,    // Instruction index of the call consumer within `block_index`.
    pub(crate) source: VirtualRegisterId, // Original source register of the `CopyI64` producer.
    pub(crate) destination: VirtualRegisterId, // Copied register currently referenced by the call's `Use` operand(s).
}

pub(crate) fn admit<'source>(
    source: &'source impl ValidatedSelectedAnalysis,
    function_index: usize,
    producer: SelectedInstructionId,
    call: SelectedInstructionId,
    environment: &'source ValidatedTargetRegisterEnvironment,
    effect_catalog: &PreparedMachineEffectCatalog,
    budget: OptimizationWorkBudget,
) -> Result<AdmittedPair<'source>, CopiedCallOperandError> {
    let plan = source.selected_plan();
    if plan.target != environment.target() {
        return Err(CopiedCallOperandError::SourceMismatch);
    }
    let catalog = effect_catalog.catalog();
    if catalog.target != plan.target
        || catalog.register_constraints != environment.constraints().identity()
        || catalog.selected_keys != environment.selected_keys()
    {
        return Err(CopiedCallOperandError::EffectSurfaceMismatch);
    }
    let function = function_at(plan, function_index, CopiedCallOperandError::SourceMismatch)?;
    let (block_index, position, consumer) = function
        .blocks
        .iter()
        .enumerate()
        .find_map(|(block_index, block)| {
            block
                .instructions
                .iter()
                .enumerate()
                .find(|(_, instruction)| instruction.id == call)
                .map(|(position, instruction)| (block_index, position, instruction))
        })
        .ok_or(CopiedCallOperandError::UnsupportedConsumer)?;
    if !declared_consumer(consumer.kind) {
        return Err(CopiedCallOperandError::UnsupportedConsumer);
    }
    let consumer_kind = machine_semantic_kind(consumer.kind);
    let rule = copied_call_operand_for(MachineSemanticKind::CopyI64, consumer_kind)
        .ok_or(CopiedCallOperandError::UnsupportedConsumer)?;
    debug_assert_eq!(
        rule.rewritten(),
        consumer_kind,
        "every declared copied-call-operand pair rewrites to the consumer's own semantic"
    );
    if !rule.admits_consumer_operands(&consumer.operands) {
        return Err(CopiedCallOperandError::UnsupportedConsumer);
    }
    let find_register = |register| function.virtual_register(register);
    if consumer
        .operands
        .iter()
        .any(|operand| find_register(operand.virtual_register).is_none())
    {
        return Err(CopiedCallOperandError::UnsupportedUse);
    }
    let row = environment
        .constraint(consumer.constraint)
        .ok_or(CopiedCallOperandError::ConstraintMismatch)?;
    if row.operands.len() != consumer.operands.len()
        || !rule.admits_consumer_row(row)
        || row
            .operands
            .iter()
            .zip(&consumer.operands)
            .any(|(row_operand, operand)| {
                row_operand.operand != operand.operand
                    || row_operand.access != operand.access
                    || row_operand.class != operand.class
                    || row_operand.fixed_view != operand.fixed_view
                    || row_operand.tied_to != operand.tied_to
                    || row_operand.early_clobber != operand.early_clobber
            })
        || row.implicit_uses != consumer.implicit_uses
        || row.implicit_defs != consumer.implicit_defs
        || row.clobbers != consumer.clobbers
        || consumer.operands.iter().any(|operand| {
            find_register(operand.virtual_register)
                .is_some_and(|register| register.class != operand.class)
        })
    {
        return Err(CopiedCallOperandError::ConstraintMismatch);
    }
    let producer_index = function.blocks[block_index].instructions[..position]
        .iter()
        .position(|instruction| instruction.id == producer)
        .ok_or(CopiedCallOperandError::UnsupportedProducer)?;
    let producer_instruction = &function.blocks[block_index].instructions[producer_index];
    if !rule.matches_producer(producer_instruction.kind)
        || !rule.admits_producer_record(producer_instruction)
    {
        return Err(CopiedCallOperandError::UnsupportedProducer);
    }
    let SelectedInstructionKind::CopyI64 = producer_instruction.kind else {
        return Err(CopiedCallOperandError::UnsupportedProducer);
    };
    let [source_operand, destination_operand] = producer_instruction.operands.as_slice() else {
        return Err(CopiedCallOperandError::UnsupportedProducer);
    };
    use crate::selected_rewrites::rewrites::block_edges::function_at;
    if source_operand.operand != 0
        || source_operand.access != RegisterOperandAccess::Use
        || destination_operand.operand != 1
        || destination_operand.access != RegisterOperandAccess::Def
    {
        return Err(CopiedCallOperandError::UnsupportedProducer);
    }
    let copied_source = source_operand.virtual_register;
    let destination = destination_operand.virtual_register;
    if copied_source == destination {
        return Err(CopiedCallOperandError::UnsupportedProducer);
    }
    if last_definition_before(
        &function.blocks[block_index].instructions,
        position,
        destination,
    ) != Some(producer_index)
    {
        return Err(CopiedCallOperandError::UnsupportedProducer);
    }
    if !consumer.operands.iter().any(|operand| {
        operand.access == RegisterOperandAccess::Use && operand.virtual_register == destination
    }) {
        return Err(CopiedCallOperandError::UnsupportedUse);
    }
    let source_register =
        find_register(copied_source).ok_or(CopiedCallOperandError::UnsupportedUse)?;
    let producer_row = environment
        .constraint(producer_instruction.constraint)
        .ok_or(CopiedCallOperandError::ConstraintMismatch)?;
    if !crate::selected_rewrites::rewrites::declares_pair(
        producer_row,
        RegisterOperandAccess::Use,
        RegisterOperandAccess::Def,
    ) || producer_row.operands[0].class != source_operand.class
        || producer_row.operands[0].class != source_register.class
        || producer_row.operands[1].class != destination_operand.class
        || producer_row.operands[0].class != producer_row.operands[1].class
        || !rule.admits_producer_row(producer_row)
    {
        return Err(CopiedCallOperandError::ConstraintMismatch);
    }
    if consumer.operands.iter().any(|operand| {
        operand.access == RegisterOperandAccess::Use
            && operand.virtual_register == destination
            && operand.class != source_register.class
    }) {
        return Err(CopiedCallOperandError::UnsupportedUse);
    }
    let mut single_view = source_register.entry_fixed_view;
    let mut observe_view = |view: Option<_>| -> bool {
        let Some(view) = view else {
            return true;
        };
        match single_view {
            None => {
                single_view = Some(view);
                true
            }
            Some(existing) => existing == view,
        }
    };
    for operand in consumer.operands.iter().filter(|operand| {
        operand.access == RegisterOperandAccess::Use && operand.virtual_register == destination
    }) {
        if operand.fixed_view.is_some()
            && !matches!(
                source_register.origin,
                selected_instructions::VirtualRegisterOrigin::InstructionResult { .. }
                    | selected_instructions::VirtualRegisterOrigin::EntryParameter { .. }
                    | selected_instructions::VirtualRegisterOrigin::BlockParameter { .. }
                    | selected_instructions::VirtualRegisterOrigin::StructuralObservation { .. }
                    | selected_instructions::VirtualRegisterOrigin::AbiTransport { .. }
            )
        {
            return Err(CopiedCallOperandError::UnsupportedUse);
        }
        if !observe_view(operand.fixed_view) {
            return Err(CopiedCallOperandError::UnsupportedUse);
        }
    }
    for block in &function.blocks {
        for instruction in block_instructions(block) {
            for operand in &instruction.operands {
                if operand.virtual_register == copied_source && !observe_view(operand.fixed_view) {
                    return Err(CopiedCallOperandError::UnsupportedUse);
                }
            }
        }
    }
    for instruction in &function.blocks[block_index].instructions[producer_index + 1..position] {
        if instruction.operands.iter().any(|operand| {
            operand.access != RegisterOperandAccess::Use
                && operand.virtual_register == copied_source
        }) {
            return Err(CopiedCallOperandError::UnsupportedUse);
        }
    }
    if pinned_view_written_by_call(environment, consumer, destination)
        && mentioned_after_call(function, block_index, position, copied_source)
    {
        return Err(CopiedCallOperandError::UnsupportedUse);
    }
    let producer_declaration = effect_declaration(
        effect_catalog,
        rule.producer(),
        producer_instruction.constraint,
    )
    .ok_or(CopiedCallOperandError::EffectSurfaceMismatch)?;
    let call_declaration = effect_declaration(effect_catalog, consumer_kind, consumer.constraint)
        .ok_or(CopiedCallOperandError::EffectSurfaceMismatch)?;
    if !rule.admits_declarations(producer_declaration, call_declaration, row) {
        return Err(CopiedCallOperandError::EffectSurfaceMismatch);
    }
    let block = &function.blocks[block_index];
    let steps = crate::selected_rewrites::rewrites::rewrite_scan(plan, function)
        .and_then(|total| {
            total
                .checked_add(block.instructions.len())?
                .checked_add(block.instructions.len())
        })
        .ok_or(CopiedCallOperandError::IdentityOverflow)?;
    crate::selected_rewrites::rewrites::charge_steps(
        steps,
        budget,
        || CopiedCallOperandError::IdentityOverflow,
        || CopiedCallOperandError::WorkBudgetExceeded,
    )?;
    Ok(AdmittedPair {
        function,
        block_index,
        position,
        source: copied_source,
        destination,
    })
}

fn pinned_view_written_by_call(
    environment: &ValidatedTargetRegisterEnvironment,
    call: &SelectedInstruction,
    destination: VirtualRegisterId,
) -> bool {
    let physical = environment.physical().model();
    let view_units = |view| {
        physical
            .view(view)
            .map(|view| view.units.iter().chain(&view.write_units))
            .into_iter()
            .flatten()
            .copied()
    };
    let unit_written = |unit| {
        call.clobbers.contains(&unit)
            || call.implicit_defs.contains(&unit)
            || call.operands.iter().any(|operand| {
                operand.access != RegisterOperandAccess::Use
                    && operand
                        .fixed_view
                        .is_some_and(|view| view_units(view).any(|written| written == unit))
            })
    };
    call.operands
        .iter()
        .filter(|operand| {
            operand.access == RegisterOperandAccess::Use && operand.virtual_register == destination
        })
        .filter_map(|operand| operand.fixed_view)
        .flat_map(view_units)
        .any(unit_written)
}

fn mentioned_after_call(
    function: &SelectedFunction,
    block_index: usize,
    position: usize,
    register: VirtualRegisterId,
) -> bool {
    let operand_mentions = |instruction: &SelectedInstruction| {
        instruction
            .operands
            .iter()
            .any(|operand| operand.virtual_register == register)
    };
    function.blocks.iter().enumerate().any(|(index, block)| {
        let skipped = if index == block_index {
            position + 1
        } else {
            0
        };
        block_instructions(block)
            .skip(skipped)
            .any(operand_mentions)
            || terminator_successors(&block.terminator)
                .into_iter()
                .any(|successor| successor_mentions(successor, register))
    })
}

pub(crate) fn rewritten(admitted: &AdmittedPair<'_>) -> SelectedInstruction {
    let mut instruction =
        admitted.function.blocks[admitted.block_index].instructions[admitted.position].clone();
    for operand in &mut instruction.operands {
        if operand.access == RegisterOperandAccess::Use
            && operand.virtual_register == admitted.destination
        {
            operand.virtual_register = admitted.source;
        }
    }
    instruction
}
