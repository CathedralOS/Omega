// Support module for `literal_fold::compute`: summarizes per-vreg def/use
// counts in one pass (`build_reg_use_summaries`) and derives admitted
// single-use `MaterializeI64` -> consumer `LiteralFoldAction`s.

use register_model::RegisterOperandAccess;
use selected_instructions::{
    SelectedBlockId, SelectedFunction, SelectedInstruction, SelectedInstructionKind,
    VirtualRegisterId, VirtualRegisterOrigin, terminator_successors,
};
use semantic_vocabulary::IntegerValue;

use crate::selected_rewrites::{LiteralFoldAction, PairUnitDefRelation};

use super::constraints::AdmittedPairs;
use super::function_rewrite::rewritten_consumer;
use crate::selected_rewrites::rewrites::operand_probes::effect_declaration;

#[derive(Clone, Copy)]
struct SoleUse {
    consumer_index: usize, // Instruction index in the same block strictly after the literal producer.
    operand: u16,          // Operand number on the consumer that reads the literal register.
}

#[derive(Clone, Copy, Default)]
struct RegUseSummary {
    defs: u32, // Count of `Def` occurrences; must equal 1 for folding.
    use_site: Option<(usize, bool, usize, u16)>, // `(block_index, in_block_body, instruction_index, operand)` for the sole `Use`.
    disqualified: bool, // Set on entry/spill/edge/UseDef/multi-def/multi-use registers.
}

fn build_reg_use_summaries(function: &SelectedFunction) -> Vec<RegUseSummary> {
    let mut summaries = vec![RegUseSummary::default(); function.virtual_registers.len()];
    let mark_disqualified = |summaries: &mut [RegUseSummary], reg: VirtualRegisterId| {
        if let Some(entry) = summaries.get_mut(reg.0 as usize) {
            entry.disqualified = true;
        }
    };
    let mark_local_slot =
        |summaries: &mut [RegUseSummary], slot: selected_instructions::LocalStorageSlotId| {
            if let selected_instructions::LocalStorageSlotId::Spill { register } = slot {
                mark_disqualified(summaries, register);
            }
        };
    for vreg in &function.virtual_registers {
        if vreg.origin.is_entry_defined() || vreg.entry_fixed_view.is_some() {
            mark_disqualified(&mut summaries, vreg.id);
        }
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = vreg.origin {
            mark_disqualified(&mut summaries, register);
            mark_disqualified(&mut summaries, vreg.id);
        }
    }
    for slot in &function.local_storage_slots {
        mark_local_slot(&mut summaries, slot.id);
    }
    for access in &function.memory_accesses {
        if let selected_instructions::SelectedMemoryAccessRole::ReadLocal { slot }
        | selected_instructions::SelectedMemoryAccessRole::WriteLocal { slot }
        | selected_instructions::SelectedMemoryAccessRole::AddressLocal { slot } = access.role
        {
            mark_local_slot(&mut summaries, slot);
        }
    }
    for (block_index, block) in function.blocks.iter().enumerate() {
        let terminator = selected_instructions::terminator_instruction(&block.terminator);
        for (instruction_index, (instruction, in_block_body)) in block
            .instructions
            .iter()
            .map(|instruction| (instruction, true))
            .chain(std::iter::once((terminator, false)))
            .enumerate()
        {
            match instruction.kind.slot_ref() {
                Some(selected_instructions::InstructionSlotRef::Frame(access)) => {
                    if let selected_instructions::FrameStorageSlotId::Local(slot) = access.slot {
                        mark_local_slot(&mut summaries, slot);
                    }
                }
                Some(selected_instructions::InstructionSlotRef::DedicatedLocal {
                    slot, ..
                }) => {
                    mark_local_slot(&mut summaries, slot);
                }
                None => {}
            }
            for operand in &instruction.operands {
                let Some(entry) = summaries.get_mut(operand.virtual_register.0 as usize) else {
                    continue;
                };
                match operand.access {
                    RegisterOperandAccess::Def => {
                        entry.defs = entry.defs.saturating_add(1);
                        if entry.defs > 1 {
                            entry.disqualified = true;
                        }
                    }
                    RegisterOperandAccess::UseDef => {
                        entry.disqualified = true;
                    }
                    RegisterOperandAccess::Use => {
                        if entry.use_site.is_some() {
                            entry.disqualified = true;
                        } else {
                            entry.use_site = Some((
                                block_index,
                                in_block_body,
                                instruction_index,
                                operand.operand,
                            ));
                        }
                    }
                }
            }
        }
        for successor in terminator_successors(&block.terminator) {
            for binding in &successor.structural_bindings {
                match binding.transport {
                    selected_instructions::SelectedStructuralTransport::WholeValue {
                        argument,
                        destination,
                        ..
                    } => {
                        mark_disqualified(&mut summaries, argument);
                        mark_local_slot(&mut summaries, destination);
                    }
                    selected_instructions::SelectedStructuralTransport::ScalarReference {
                        base,
                        destination,
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::Address {
                        base,
                        destination,
                        ..
                    } => {
                        match base {
                            selected_instructions::SelectedAddressBase::Register(argument) => {
                                mark_disqualified(&mut summaries, argument);
                            }
                            selected_instructions::SelectedAddressBase::Local(slot) => {
                                mark_local_slot(&mut summaries, slot);
                            }
                        }
                        mark_local_slot(&mut summaries, destination);
                    }
                    selected_instructions::SelectedStructuralTransport::Unused => {}
                }
            }
            if let Some(case) = &successor.structural_case {
                match case.source {
                    selected_instructions::SelectedCaseDispatchSource::Borrowed {
                        pointer, ..
                    } => mark_disqualified(&mut summaries, pointer),
                    selected_instructions::SelectedCaseDispatchSource::Local { slot } => {
                        mark_local_slot(&mut summaries, slot);
                    }
                }
                for payload in &case.payloads {
                    match payload.transport {
                        selected_instructions::SelectedCasePayloadTransport::Unused => {}
                        selected_instructions::SelectedCasePayloadTransport::Unmaterialized {
                            parameter,
                        } => mark_disqualified(&mut summaries, parameter),
                        selected_instructions::SelectedCasePayloadTransport::Registers {
                            argument,
                            parameter,
                        } => {
                            mark_disqualified(&mut summaries, argument);
                            mark_disqualified(&mut summaries, parameter);
                        }
                    }
                }
            }
            for binding in &successor.bindings {
                if let selected_instructions::SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                {
                    mark_disqualified(&mut summaries, argument);
                    mark_disqualified(&mut summaries, parameter);
                }
            }
        }
    }
    summaries
}

pub(crate) fn derive_actions(
    function: &SelectedFunction,
    rows: &AdmittedPairs<'_>,
) -> Vec<LiteralFoldAction> {
    let mut summaries: Option<Vec<RegUseSummary>> = None;
    let mut actions = Vec::new();
    for (block_index, block) in function.blocks.iter().enumerate() {
        for (literal_index, literal) in block.instructions.iter().enumerate() {
            let SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(value),
            } = literal.kind
            else {
                continue;
            };
            let Some(victim) = producer_victim(literal) else {
                continue;
            };
            let Some(literal_u64) = u64::try_from(value).ok() else {
                continue;
            };
            if !producer_record_admits(literal)
                || !register_admits(function, literal, victim, value)
            {
                continue;
            }
            let summaries = summaries.get_or_insert_with(|| build_reg_use_summaries(function));
            let Some(site) = sole_use(summaries, block_index, literal_index, victim) else {
                continue;
            };
            let consumer = &block.instructions[site.consumer_index];
            if actions
                .iter()
                .any(|action: &LiteralFoldAction| action.consumer_instruction == consumer.id)
            {
                continue;
            }
            if let Some(action) = admit_candidate(
                function,
                block_index,
                block.id,
                literal,
                site.consumer_index,
                consumer,
                site.operand,
                victim,
                literal_u64,
                rows,
            )
            .filter(|action| rewritten_consumer(0, function, action, rows).is_ok())
            {
                actions.push(action);
            }
        }
    }
    actions
}

fn producer_victim(literal: &SelectedInstruction) -> Option<VirtualRegisterId> {
    let [operand] = literal.operands.as_slice() else {
        return None;
    };
    (operand.access == RegisterOperandAccess::Def
        && operand.fixed_view.is_none()
        && operand.tied_to.is_none()
        && !operand.early_clobber)
        .then_some(operand.virtual_register)
}

fn producer_record_admits(literal: &SelectedInstruction) -> bool {
    literal.implicit_uses.is_empty()
        && literal.implicit_defs.is_empty()
        && literal.clobbers.is_empty()
        && literal.provenance.operations.len() == 1
        && literal.provenance.values.len() == 1
        && literal.provenance.edges.is_empty()
        && literal.provenance.obligations.is_empty()
        && !literal.provenance.work.is_empty()
        && literal.provenance.work.iter().all(|work| {
            work.site
                == operation_evidence::provenance::PsiProvenance::Operation(
                    literal.provenance.operations[0],
                )
        })
}

fn register_admits(
    function: &SelectedFunction,
    literal: &SelectedInstruction,
    victim: VirtualRegisterId,
    value: u128,
) -> bool {
    let Some(register) = function.virtual_register(victim) else {
        return false;
    };
    let Some(integer) = register.scalar_type.as_integer() else {
        return false;
    };
    !integer.is_address()
        && integer.admits(IntegerValue::Unsigned(value))
        && register.entry_fixed_view.is_none()
        && matches!(
            register.origin,
            VirtualRegisterOrigin::InstructionResult {
                instruction,
                source_value,
            } if instruction == literal.id
                && literal.provenance.values.as_slice() == [source_value]
        )
}

fn sole_use(
    summaries: &[RegUseSummary],
    block_index: usize,
    literal_index: usize,
    victim: VirtualRegisterId,
) -> Option<SoleUse> {
    let entry = summaries.get(victim.0 as usize)?;
    if entry.disqualified || entry.defs != 1 {
        return None;
    }
    let (site_block, in_block_body, instruction_index, operand) = entry.use_site?;
    (site_block == block_index && in_block_body && instruction_index > literal_index).then_some(
        SoleUse {
            consumer_index: instruction_index,
            operand,
        },
    )
}

fn admit_candidate(
    function: &SelectedFunction,
    block_index: usize,
    block: SelectedBlockId,
    literal: &SelectedInstruction,
    consumer_index: usize,
    consumer: &SelectedInstruction,
    use_operand: u16,
    victim_register: VirtualRegisterId,
    literal_u64: u64,
    rows: &AdmittedPairs<'_>,
) -> Option<LiteralFoldAction> {
    let pair = rows.for_consumer(consumer.kind, use_operand, literal_u64)?;
    let immediate = pair.rule.fold_immediate(literal_u64)?;
    if !pair.rule.matches_producer(literal.kind)
        || literal.operands.len() != 1
        || literal.operands[0].virtual_register != victim_register
        || literal.operands[0].access != RegisterOperandAccess::Def
        || !pair.rule.unit_effects().admits_producer(literal)
    {
        return None;
    }

    let row = pair.row;
    let shape = pair.rule.operand_shape();
    let victim_operand = usize::from(shape.victim_operand());
    let survivor_operand = shape.survivor_operand().map(usize::from);
    let result_operand = shape.result_operand(pair.rule.result()).map(usize::from);
    let mut operand_roles = victim_operand + 1;
    for index in survivor_operand.into_iter().chain(result_operand) {
        operand_roles = operand_roles.max(index + 1);
    }
    let (grammar, tail) = consumer.operands.split_at_checked(operand_roles)?;
    if !shape.tail.admits(function, tail) {
        return None;
    }
    if grammar[victim_operand].access != RegisterOperandAccess::Use
        || grammar[victim_operand].virtual_register != victim_register
    {
        return None;
    }
    if survivor_operand.is_some_and(|index| grammar[index].access != RegisterOperandAccess::Use) {
        return None;
    }
    let scalar_result = result_operand.map(|index| &grammar[index]);
    if scalar_result.is_some_and(|result| result.access != RegisterOperandAccess::Def) {
        return None;
    }
    let (binds_surviving, binds_result) = pair.rule.rewritten_row_roles()?;
    let row_operands = pair.row.operands.as_slice();
    let expected_row_operands = usize::from(binds_surviving) + usize::from(binds_result);
    if row_operands.len() != expected_row_operands
        || row_operands
            .iter()
            .enumerate()
            .any(|(index, operand)| usize::from(operand.operand) != index)
    {
        return None;
    }
    if binds_surviving
        && row_operands[0].class != survivor_operand.map(|index| &grammar[index])?.class
    {
        return None;
    }
    if pair.rule.machine_effects().unit_defs == PairUnitDefRelation::OperandSwapped
        && (consumer.implicit_uses != pair.row.implicit_uses
            || consumer.implicit_defs != pair.row.implicit_defs
            || consumer.clobbers != pair.row.clobbers)
    {
        return None;
    }
    let result = if !binds_result {
        None
    } else {
        let row_def = &row_operands[expected_row_operands - 1];
        let result = scalar_result?;
        if row_def.access != RegisterOperandAccess::Def || row_def.class != result.class {
            return None;
        }
        Some(result.virtual_register)
    };
    if !pair.rule.unit_effects().admits_consumer(consumer) {
        return None;
    }
    if !pair
        .rule
        .machine_effects()
        .admits_consumer_obligation(consumer)
    {
        return None;
    }
    if !pair
        .rule
        .machine_effects()
        .admits_dead_consumer_defs(consumer, function)
    {
        return None;
    }
    if !pair.rule.machine_effects().admits_swapped_condition_defs(
        consumer,
        function,
        block_index,
        consumer_index,
    ) {
        return None;
    }
    let producer_declaration =
        effect_declaration(rows.catalog, pair.rule.producer(), literal.constraint)?;
    let consumer_declaration =
        effect_declaration(rows.catalog, pair.rule.consumer(), consumer.constraint)?;
    let effects = pair.rule.machine_effects();
    if !effects.admits_producer(producer_declaration)
        || !effects.admits_consumer(consumer_declaration, pair.declaration)
    {
        return None;
    }
    let surviving = grammar
        [usize::from(shape.survivor_operand().unwrap_or(shape.victim_operand()))]
    .virtual_register;

    Some(LiteralFoldAction {
        block,
        literal_instruction: literal.id,
        victim: victim_register,
        consumer_instruction: consumer.id,
        surviving,
        result,
        immediate,
        immediate_constraint: row.key,
    })
}
