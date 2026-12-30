// Support module for `literal_fold::compute`: summarizes per-vreg def/use
// counts in one pass (`build_reg_use_summaries`) and derives admitted
// single-use `MaterializeI64` -> consumer `LiteralFoldAction`s.

use crate::selected_rewrites::successors::terminator_successors;
use register_model::RegisterOperandAccess;
use selected_instructions::{
    SelectedBlockId, SelectedFunction, SelectedInstruction, SelectedInstructionKind,
    VirtualRegisterId, VirtualRegisterOrigin,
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
    for virtual_register in &function.virtual_registers {
        if virtual_register.origin.is_entry_defined() || virtual_register.entry_fixed_view.is_some()
        {
            mark_disqualified(&mut summaries, virtual_register.id);
        }
        if let VirtualRegisterOrigin::SpillAddress { register, .. } = virtual_register.origin {
            mark_disqualified(&mut summaries, register);
            mark_disqualified(&mut summaries, virtual_register.id);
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
                value: packed_value,
            } = literal.kind
            else {
                continue;
            };
            let IntegerValue::Unsigned(value) = packed_value.into_integer_value() else {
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
            if intervening_work_barrier_or_settlement(
                function,
                block,
                literal_index,
                site.consumer_index,
            ) {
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

fn intervening_work_barrier_or_settlement(
    function: &SelectedFunction,
    block: &selected_instructions::SelectedBlock,
    literal_index: usize,
    consumer_index: usize,
) -> bool {
    if block.instructions[(literal_index + 1)..consumer_index]
        .iter()
        .any(|mid| {
            mid.kind.is_call_or_barrier()
                || mid.kind.effect().may_trap
                || mid.provenance.has_any_obligations()
        })
    {
        return true;
    }
    function.boundary_settlements.iter().any(|settlement| {
        settlement.block == block.id
            && (settlement.instruction_index as usize) >= literal_index
            && (settlement.instruction_index as usize) <= consumer_index
    })
}

fn producer_record_admits(literal: &SelectedInstruction) -> bool {
    literal.implicit_uses.is_empty()
        && literal.implicit_defs.is_empty()
        && literal.clobbers.is_empty()
        && literal.provenance.operations_slice().len() == 1
        && literal.provenance.values_slice().len() == 1
        && literal.provenance.edges_slice().is_empty()
        && !literal.provenance.has_any_obligations()
        && !literal.provenance.work_slice().is_empty()
        && literal.provenance.work_slice().iter().all(|work| {
            work.site
                == operation_evidence::provenance::PsiProvenance::Operation(
                    literal.provenance.operations_slice()[0],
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
                && literal.provenance.values_slice() == [source_value]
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

#[cfg(test)]
mod tests {
    use super::*;
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
    use register_model::{RegisterClassId, RegisterConstraintKey};
    use selected_instructions::{
        SelectedBlock, SelectedBlockOrigin, SelectedBlocks, SelectedBoundarySettlement,
        SelectedBoundarySettlementPayload, SelectedFunctionContracts, SelectedInstructionId,
        SelectedInstructionProvenance, SelectedOperand, SelectedTerminator, VirtualRegister,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ObligationId, OperationId,
        ScalarType, ValueId,
    };
    use std::sync::Arc;
    use target_vocabulary::TerminalPsiProvenance;

    #[test]
    fn literal_fold_guards_inlined_obligations_intervening_barriers_and_settlements() {
        let mut facts = selected_instructions::SelectedPayloads::default();
        let gpr = RegisterClassId(0);
        let key = RegisterConstraintKey::instruction(1);
        let op_id = OperationId::new(1).unwrap();
        let val_id = ValueId::new(1).unwrap();
        let mut lit_prov = SelectedInstructionProvenance::default();
        lit_prov.extend_operations([op_id]);
        lit_prov.extend_values([val_id]);
        lit_prov.push_work(WorkSettlement {
            site: PsiProvenance::Operation(op_id),
            units: 1,
        });
        let mk_inst = |id, kind, operands, provenance| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands,
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance,
        };
        let mk_op = |operand, vreg, access| SelectedOperand {
            operand,
            virtual_register: VirtualRegisterId(vreg),
            access,
            class: gpr,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };

        let mut literal = mk_inst(
            1,
            SelectedInstructionKind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::unsigned(5),
            },
            vec![mk_op(0, 1, RegisterOperandAccess::Def)].into(),
            lit_prov.clone(),
        );
        assert!(producer_record_admits(&literal));
        literal
            .provenance
            .push_inlined_obligation(MachineId::new(9).unwrap(), ObligationId::new(1).unwrap());
        assert!(
            !producer_record_admits(&literal),
            "MaterializeI64 carrying inlined_obligations must not be admitted for literal folding"
        );

        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let build_func = |mid: SelectedInstruction, settlement_idx: Option<u32>| SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                structural_block_parameters: Vec::new(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: TerminalPsiProvenance::default(),
                structural: None,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: settlement_idx
                    .map(|instruction_index| SelectedBoundarySettlement {
                        block: SelectedBlockId(0),
                        instruction_index,
                        settlement: SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                            edge: EdgeId::new(1).unwrap(),
                            execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                                target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
                            ),
                            boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                            source: val_id,
                        },
                    })
                    .into_iter()
                    .collect(),
                virtual_registers: vec![VirtualRegister {
                    id: VirtualRegisterId(0),
                    class: gpr,
                    scalar_type: u64_ty,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: val_id,
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                }],
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    mk_inst(
                        1,
                        SelectedInstructionKind::MaterializeI64 {
                            value: selected_instructions::SelectedInt64Immediate::unsigned(5),
                        },
                        vec![mk_op(0, 1, RegisterOperandAccess::Def)].into(),
                        lit_prov.clone(),
                    ),
                    mid,
                    mk_inst(
                        3,
                        SelectedInstructionKind::WrappingAddI64,
                        vec![
                            mk_op(0, 0, RegisterOperandAccess::Use),
                            mk_op(1, 1, RegisterOperandAccess::Use),
                            mk_op(2, 2, RegisterOperandAccess::Def),
                        ]
                        .into(),
                        SelectedInstructionProvenance::default(),
                    ),
                ],
                terminator: SelectedTerminator::Return {
                    instruction: mk_inst(
                        4,
                        SelectedInstructionKind::ReturnUnit,
                        Vec::new().into(),
                        SelectedInstructionProvenance::default(),
                    ),
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]),
        };

        let plain_mid = mk_inst(
            2,
            SelectedInstructionKind::CopyI64,
            vec![
                mk_op(0, 0, RegisterOperandAccess::Use),
                mk_op(1, 3, RegisterOperandAccess::Def),
            ]
            .into(),
            SelectedInstructionProvenance::default(),
        );
        let plain_fn = build_func(plain_mid.clone(), None);
        assert!(
            !intervening_work_barrier_or_settlement(&plain_fn, &plain_fn.blocks[0], 0, 2),
            "plain CopyI64 with no boundary settlement should allow literal work sinking"
        );

        let mut obl_mid = plain_mid.clone();
        obl_mid
            .provenance
            .push_inlined_obligation(MachineId::new(9).unwrap(), ObligationId::new(2).unwrap());
        let obl_fn = build_func(obl_mid, None);
        assert!(
            intervening_work_barrier_or_settlement(&obl_fn, &obl_fn.blocks[0], 0, 2),
            "intervening inlined_obligations must block literal work sinking"
        );

        let trap_mid = mk_inst(
            2,
            SelectedInstructionKind::ExactRemainderI64 {
                obligation: ObligationId::new(3).unwrap(),
                accepted_fact: facts
                    .exact_facts
                    .push(optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32])),
            },
            vec![
                mk_op(0, 0, RegisterOperandAccess::Use),
                mk_op(1, 0, RegisterOperandAccess::Use),
                mk_op(2, 3, RegisterOperandAccess::Def),
            ]
            .into(),
            SelectedInstructionProvenance::default(),
        );
        let trap_fn = build_func(trap_mid, None);
        assert!(
            intervening_work_barrier_or_settlement(&trap_fn, &trap_fn.blocks[0], 0, 2),
            "intervening trapping ExactRemainderI64 must block literal work sinking"
        );

        let settled_fn = build_func(plain_mid, Some(1));
        assert!(
            intervening_work_barrier_or_settlement(&settled_fn, &settled_fn.blocks[0], 0, 2),
            "intervening boundary settlement must block literal work sinking"
        );
    }
}
