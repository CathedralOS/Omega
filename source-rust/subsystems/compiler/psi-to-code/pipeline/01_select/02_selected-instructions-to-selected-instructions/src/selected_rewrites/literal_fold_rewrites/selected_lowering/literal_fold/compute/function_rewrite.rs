// Support module for `literal_fold::compute`: applies admitted
// `LiteralFoldAction`s to one function—rewriting consumers with merged
// provenance, removing folded literals and victim registers, shifting
// `boundary_settlements`, and redensifying instruction and vreg IDs.

use crate::selected_rewrites::successors::terminator_successors_mut;
use operation_evidence::provenance::WorkSettlement;
use register_model::RegisterOperandAccess;
#[cfg(test)]
use selected_instructions::SelectedInstructionProvenance;
use selected_instructions::{
    SelectedFunction, SelectedInstruction, SelectedInstructionId, VirtualRegisterId,
    VirtualRegisterOrigin,
};

use crate::selected_rewrites::rewrites::selected_operands::selected_operand;
use crate::selected_rewrites::{LiteralFoldAction, LiteralFoldError};

use super::constraints::AdmittedPairs;

pub(crate) fn apply_actions(
    function_index: usize,
    function: &mut SelectedFunction,
    actions: &[LiteralFoldAction],
    rows: &AdmittedPairs<'_>,
) -> Result<(), LiteralFoldError> {
    let rewritten = actions
        .iter()
        .map(|action| rewritten_consumer(function_index, function, action, rows))
        .collect::<Result<Vec<_>, _>>()?;
    for (action, record) in actions.iter().zip(rewritten) {
        let consumer = function
            .blocks
            .iter_mut()
            .filter(|block| block.id == action.block)
            .flat_map(|block| block.instructions.iter_mut())
            .find(|instruction| instruction.id == action.consumer_instruction)
            .ok_or(LiteralFoldError::DecisionMismatch {
                function: function_index,
            })?;
        *consumer = record;
    }
    let mut removed_instructions = Vec::with_capacity(actions.len());
    let mut settlement_shifts = Vec::new();
    for block in &mut function.blocks {
        let mut positions = Vec::new();
        for action in actions.iter().filter(|action| action.block == block.id) {
            let position = block.instruction_index(action.literal_instruction).ok_or(
                LiteralFoldError::DecisionMismatch {
                    function: function_index,
                },
            )?;
            removed_instructions.push(action.literal_instruction);
            positions.push(u32::try_from(position).map_err(|_| LiteralFoldError::WorkOverflow)?);
        }
        if positions.is_empty() {
            continue;
        }
        positions.sort_unstable();
        let mut drop_cursor = 0usize;
        let mut current_pos = 0u32;
        block.instructions.retain(|_| {
            let keep = if drop_cursor < positions.len() && positions[drop_cursor] == current_pos {
                drop_cursor += 1;
                false
            } else {
                true
            };
            current_pos += 1;
            keep
        });
        settlement_shifts.push((block.id, positions));
    }
    for settlement in &mut function.boundary_settlements {
        let Some((_, positions)) = settlement_shifts
            .iter()
            .find(|(block, _)| *block == settlement.block)
        else {
            continue;
        };
        let shift = u32::try_from(
            positions.partition_point(|&position| position < settlement.instruction_index),
        )
        .map_err(|_| LiteralFoldError::WorkOverflow)?;
        settlement.instruction_index -= shift;
    }
    let mut removed_registers = Vec::with_capacity(actions.len());
    for action in actions {
        let victim_index = usize::try_from(action.victim.0).map_err(|_| {
            LiteralFoldError::IdentifierUnderflow {
                function: function_index,
            }
        })?;
        if function
            .virtual_registers
            .get(victim_index)
            .map(|register| register.id)
            != Some(action.victim)
        {
            return Err(LiteralFoldError::DecisionMismatch {
                function: function_index,
            });
        }
        removed_registers.push(action.victim);
    }
    removed_registers.sort_unstable();
    removed_instructions.sort_unstable();
    function
        .virtual_registers
        .retain(|register| removed_registers.binary_search(&register.id).is_err());
    redensify(
        function_index,
        function,
        &removed_instructions,
        &removed_registers,
    )
}

pub(crate) fn rewritten_consumer(
    function_index: usize,
    function: &SelectedFunction,
    action: &LiteralFoldAction,
    rows: &AdmittedPairs<'_>,
) -> Result<SelectedInstruction, LiteralFoldError> {
    let block = function
        .block(action.block)
        .ok_or(LiteralFoldError::DecisionMismatch {
            function: function_index,
        })?;
    let literal = block.instruction(action.literal_instruction).ok_or(
        LiteralFoldError::DecisionMismatch {
            function: function_index,
        },
    )?;
    let literal_provenance = literal.provenance.clone();
    let mut consumer = block
        .instruction(action.consumer_instruction)
        .ok_or(LiteralFoldError::DecisionMismatch {
            function: function_index,
        })?
        .clone();

    let pair = rows
        .for_consumer_row(consumer.kind, action.immediate_constraint)
        .ok_or(LiteralFoldError::ConsumerMismatch {
            function: function_index,
        })?;
    let result_scalar = action
        .result
        .and_then(|result| function.virtual_register(result))
        .map(|register| register.scalar_type);
    let rewritten_kind = pair
        .rule
        .rewrite_consumer(consumer.kind, action.immediate, result_scalar)
        .ok_or(LiteralFoldError::ConsumerMismatch {
            function: function_index,
        })?;
    let row = pair.row;

    let literal_inlined_obligations: Vec<_> = literal_provenance.inlined_obligations().to_vec();

    let mut operations = Vec::with_capacity(
        literal_provenance.operations_slice().len() + consumer.provenance.operations_slice().len(),
    );
    for operation in literal_provenance
        .operations_slice()
        .iter()
        .copied()
        .chain(consumer.provenance.operations_slice().iter().copied())
    {
        if !operations.contains(&operation) {
            operations.push(operation);
        }
    }
    let mut work: Vec<WorkSettlement> = Vec::with_capacity(
        literal_provenance.work_slice().len() + consumer.provenance.work_slice().len(),
    );
    for settlement in literal_provenance
        .work_slice()
        .iter()
        .copied()
        .chain(consumer.provenance.work_slice().iter().copied())
    {
        if let Some(existing) = work
            .iter_mut()
            .find(|existing| existing.site == settlement.site)
        {
            existing.units = existing.units.saturating_add(settlement.units);
        } else {
            work.push(settlement);
        }
    }
    let operands = row
        .operands
        .iter()
        .map(|constraint| {
            let register = match constraint.access {
                RegisterOperandAccess::Use => Some(action.surviving),
                RegisterOperandAccess::Def => action.result,
                _ => None,
            }
            .ok_or(LiteralFoldError::ConsumerMismatch {
                function: function_index,
            })?;
            Ok(selected_operand(constraint, register))
        })
        .collect::<Result<Vec<_>, LiteralFoldError>>()?;
    if !pair.rule.unit_effects().admits_consumer(&consumer) {
        return Err(LiteralFoldError::ConsumerMismatch {
            function: function_index,
        });
    }
    consumer.kind = rewritten_kind;
    consumer.constraint = action.immediate_constraint;
    consumer.operands = operands.into();
    consumer.implicit_uses = (row.implicit_uses.as_slice()).into();
    consumer.implicit_defs = (row.implicit_defs.as_slice()).into();
    consumer.clobbers = (row.clobbers.as_slice()).into();
    consumer.provenance.set_operations(operations);
    consumer.provenance.set_work(work);
    for &edge in literal_provenance.edges_slice() {
        if !consumer.provenance.edges_slice().contains(&edge) {
            consumer.provenance.push_edge(edge);
        }
    }
    for &obligation in literal_provenance.obligations_slice() {
        if !consumer
            .provenance
            .obligations_slice()
            .contains(&obligation)
        {
            consumer.provenance.extend_obligations([obligation]);
        }
    }
    consumer
        .provenance
        .extend_inlined_obligations(literal_inlined_obligations);
    if !consumer.provenance.work_settles_only_claimed_sites() {
        return Err(LiteralFoldError::ConsumerMismatch {
            function: function_index,
        });
    }
    Ok(consumer)
}

fn redensify(
    function_index: usize,
    function: &mut SelectedFunction,
    removed_instructions: &[SelectedInstructionId],
    removed_registers: &[VirtualRegisterId],
) -> Result<(), LiteralFoldError> {
    for call in &mut function.calls {
        call.instruction =
            lower_instruction(function_index, call.instruction, removed_instructions)?;
    }
    for foreign_call in &mut function.normalized_foreign_calls {
        for id in std::iter::once(&mut foreign_call.instruction)
            .chain(foreign_call.transport.instructions_mut())
        {
            *id = lower_instruction(function_index, *id, removed_instructions)?;
        }
    }
    for access in &mut function.memory_accesses {
        access.instruction =
            lower_instruction(function_index, access.instruction, removed_instructions)?;
        if let selected_instructions::SelectedMemoryAccessRole::ReadLocal { slot }
        | selected_instructions::SelectedMemoryAccessRole::WriteLocal { slot }
        | selected_instructions::SelectedMemoryAccessRole::AddressLocal { slot } =
            &mut access.role
        {
            lower_local_slot(function_index, slot, removed_registers)?;
        }
    }
    for slot in &mut function.local_storage_slots {
        lower_local_slot(function_index, &mut slot.id, removed_registers)?;
    }
    for register in &mut function.virtual_registers {
        register.id = lower_register(function_index, register.id, removed_registers)?;
        match &mut register.origin {
            VirtualRegisterOrigin::SpillAddress {
                instruction,
                register: subject,
            } => {
                *instruction =
                    lower_instruction(function_index, *instruction, removed_instructions)?;
                *subject = lower_register(function_index, *subject, removed_registers)?;
            }
            VirtualRegisterOrigin::InstructionResult { instruction, .. }
            | VirtualRegisterOrigin::StructuralObservation { instruction, .. }
            | VirtualRegisterOrigin::ScalarAbiAddress { instruction, .. }
            | VirtualRegisterOrigin::InstructionScratch { instruction, .. }
            | VirtualRegisterOrigin::AbiTransport { instruction, .. } => {
                *instruction =
                    lower_instruction(function_index, *instruction, removed_instructions)?;
            }
            VirtualRegisterOrigin::ActivationOwner
            | VirtualRegisterOrigin::EntryParameter { .. }
            | VirtualRegisterOrigin::StructuralParameter { .. }
            | VirtualRegisterOrigin::BlockParameter { .. } => {}
        }
    }
    for block in &mut function.blocks {
        for instruction in &mut block.instructions {
            lower_selected_instruction(
                function_index,
                instruction,
                removed_instructions,
                removed_registers,
            )?;
        }
        let successors = terminator_successors_mut(&mut block.terminator);
        for successor in successors {
            for binding in &mut successor.structural_bindings {
                match &mut binding.transport {
                    selected_instructions::SelectedStructuralTransport::WholeValue {
                        argument,
                        destination,
                        ..
                    } => {
                        *argument = lower_register(function_index, *argument, removed_registers)?;
                        lower_local_slot(function_index, destination, removed_registers)?;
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
                                *argument =
                                    lower_register(function_index, *argument, removed_registers)?;
                            }
                            selected_instructions::SelectedAddressBase::Local(slot) => {
                                lower_local_slot(function_index, slot, removed_registers)?;
                            }
                        }
                        lower_local_slot(function_index, destination, removed_registers)?;
                    }
                    selected_instructions::SelectedStructuralTransport::Unused => {}
                }
            }
            if let Some(case) = &mut successor.structural_case {
                match &mut case.source {
                    selected_instructions::SelectedCaseDispatchSource::Borrowed {
                        pointer, ..
                    } => {
                        *pointer = lower_register(function_index, *pointer, removed_registers)?;
                    }
                    selected_instructions::SelectedCaseDispatchSource::Local { slot } => {
                        lower_local_slot(function_index, slot, removed_registers)?;
                    }
                }
                for payload in &mut case.payloads {
                    match &mut payload.transport {
                        selected_instructions::SelectedCasePayloadTransport::Unused => {}
                        selected_instructions::SelectedCasePayloadTransport::Unmaterialized {
                            parameter,
                        } => {
                            *parameter =
                                lower_register(function_index, *parameter, removed_registers)?;
                        }
                        selected_instructions::SelectedCasePayloadTransport::Registers {
                            argument,
                            parameter,
                        } => {
                            *argument =
                                lower_register(function_index, *argument, removed_registers)?;
                            *parameter =
                                lower_register(function_index, *parameter, removed_registers)?;
                        }
                    }
                }
            }
            for binding in &mut successor.bindings {
                if let selected_instructions::SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = &mut binding.transport
                {
                    *argument = lower_register(function_index, *argument, removed_registers)?;
                    *parameter = lower_register(function_index, *parameter, removed_registers)?;
                }
            }
        }
        lower_selected_instruction(
            function_index,
            selected_instructions::terminator_instruction_mut(&mut block.terminator),
            removed_instructions,
            removed_registers,
        )?;
    }
    Ok(())
}

fn lower_selected_instruction(
    function_index: usize,
    instruction: &mut SelectedInstruction,
    removed_instructions: &[SelectedInstructionId],
    removed_registers: &[VirtualRegisterId],
) -> Result<(), LiteralFoldError> {
    instruction.id = lower_instruction(function_index, instruction.id, removed_instructions)?;
    for operand in &mut instruction.operands {
        operand.virtual_register =
            lower_register(function_index, operand.virtual_register, removed_registers)?;
    }
    instruction.kind.try_visit_slots_mut(
        |slot, _, _| lower_frame_slot(function_index, slot, removed_registers),
        |slot, _| lower_local_slot(function_index, slot, removed_registers),
    )
}

fn lower_local_slot(
    function_index: usize,
    slot: &mut selected_instructions::LocalStorageSlotId,
    removed_registers: &[VirtualRegisterId],
) -> Result<(), LiteralFoldError> {
    if let selected_instructions::LocalStorageSlotId::Spill { register } = slot {
        *register = lower_register(function_index, *register, removed_registers)?;
    }
    Ok(())
}

fn lower_frame_slot(
    function_index: usize,
    slot: &mut selected_instructions::FrameStorageSlotId,
    removed_registers: &[VirtualRegisterId],
) -> Result<(), LiteralFoldError> {
    if let selected_instructions::FrameStorageSlotId::Local(slot) = slot {
        lower_local_slot(function_index, slot, removed_registers)?;
    }
    Ok(())
}

fn lower_id<Id: Copy + PartialEq>(
    function_index: usize,
    id: Id,
    removed: &[Id],
    raw: impl Fn(Id) -> u32 + Copy,
) -> Result<u32, LiteralFoldError> {
    let key = raw(id);
    let Err(shift_count) = removed.binary_search_by_key(&key, |&item| raw(item)) else {
        return Err(LiteralFoldError::IdentifierUnderflow {
            function: function_index,
        });
    };
    key.checked_sub(u32::try_from(shift_count).map_err(|_| {
        LiteralFoldError::IdentifierUnderflow {
            function: function_index,
        }
    })?)
    .ok_or(LiteralFoldError::IdentifierUnderflow {
        function: function_index,
    })
}

fn lower_instruction(
    function_index: usize,
    id: SelectedInstructionId,
    removed: &[SelectedInstructionId],
) -> Result<SelectedInstructionId, LiteralFoldError> {
    Ok(SelectedInstructionId(lower_id(
        function_index,
        id,
        removed,
        |id| id.0,
    )?))
}

fn lower_register(
    function_index: usize,
    id: VirtualRegisterId,
    removed: &[VirtualRegisterId],
) -> Result<VirtualRegisterId, LiteralFoldError> {
    Ok(VirtualRegisterId(lower_id(
        function_index,
        id,
        removed,
        |id| id.0,
    )?))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::selected_rewrites::test_support::caller_and_callee;
    use register_environment::baseline_target_register_environment;
    use selected_instructions::{
        FrameStorageSlotId, LocalStorageSlotId, SelectedInstructionKind, SelectedLocalStorageSlot,
    };

    #[test]
    fn redensify_lowers_spill_address_and_spill_local_slots() {
        let environment =
            baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
        let mut func = caller_and_callee(&environment).caller;
        let template = func.virtual_registers[0].clone();
        // Ensure vregs 0, 1, 2, 3 exist where vreg 1 is removed and vreg 2 shifts down to 1.
        while func.virtual_registers.len() < 4 {
            let id = VirtualRegisterId(func.virtual_registers.len() as u32);
            func.virtual_registers
                .push(selected_instructions::VirtualRegister {
                    id,
                    ..template.clone()
                });
        }
        func.virtual_registers[3].origin = VirtualRegisterOrigin::SpillAddress {
            instruction: SelectedInstructionId(0),
            register: VirtualRegisterId(2),
        };
        func.local_storage_slots.push(SelectedLocalStorageSlot {
            id: LocalStorageSlotId::Spill {
                register: VirtualRegisterId(2),
            },
            byte_size: 8,
            alignment: 8,
            reason: selected_instructions::StackSlotReason::for_test_slot(
                LocalStorageSlotId::Spill {
                    register: VirtualRegisterId(2),
                },
            ),
        });
        func.calls.clear();
        func.memory_accesses.clear();
        func.blocks.truncate(1);
        func.blocks[0].instructions.clear();
        func.blocks[0].instructions.push(SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(LocalStorageSlotId::Spill {
                    register: VirtualRegisterId(2),
                })
                .into(),
                byte_offset: 0,
            },
            constraint: environment.selected_keys().copy_i64,
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        });
        func.blocks[0].terminator = selected_instructions::SelectedTerminator::Return {
            instruction: SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::ReturnUnit,
                constraint: environment.selected_keys().copy_i64,
                operands: Default::default(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            },
            psi_return_edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
        };
        func.virtual_registers.remove(1);

        redensify(0, &mut func, &[], &[VirtualRegisterId(1)]).unwrap();
        assert_eq!(
            func.virtual_registers[2].origin,
            VirtualRegisterOrigin::SpillAddress {
                instruction: SelectedInstructionId(0),
                register: VirtualRegisterId(1),
            }
        );
        assert_eq!(
            func.local_storage_slots.last().unwrap().id,
            LocalStorageSlotId::Spill {
                register: VirtualRegisterId(1),
            }
        );
        assert_eq!(
            func.blocks[0].instructions[0].kind,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(LocalStorageSlotId::Spill {
                    register: VirtualRegisterId(1),
                })
                .into(),
                byte_offset: 0,
            }
        );
    }

    #[test]
    fn rewritten_consumer_coalesces_duplicate_work_and_rejects_unclaimed_work() {
        use operation_evidence::provenance::PsiProvenance;
        use selected_instructions::{
            SelectedBlockId, SelectedInstructionProvenanceData, SelectedOperand,
        };
        use semantic_vocabulary::{OperationId, ValueId};

        let environment =
            baseline_target_register_environment(target::NativeTarget::linux_x64()).unwrap();
        let effect_catalog = crate::selected_rewrites::analyses::prepared_machine_effect_catalog(
            environment.target(),
            environment.constraints(),
        )
        .unwrap();
        let rows = super::super::constraints::select_admitted_pairs(
            environment.constraints(),
            &environment.selected_keys(),
            crate::selected_rewrites::LiteralFoldPolicy::WRAPPING_ADD_ZERO,
            &effect_catalog,
        )
        .unwrap();
        let mut function = caller_and_callee(&environment).caller;
        let template = function.virtual_registers[0].clone();
        let gpr_class = template.class;
        while function.virtual_registers.len() < 3 {
            let id = VirtualRegisterId(function.virtual_registers.len() as u32);
            function
                .virtual_registers
                .push(selected_instructions::VirtualRegister {
                    id,
                    ..template.clone()
                });
        }
        let shared_op = OperationId::new(10).unwrap();
        let unclaimed_op = OperationId::new(99).unwrap();
        let val_lit = ValueId::new(1).unwrap();
        let val_res = ValueId::new(2).unwrap();

        let literal = SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::unsigned(0),
            },
            constraint: environment.selected_keys().materialize_i64,
            operands: (vec![SelectedOperand {
                operand: 0,
                virtual_register: VirtualRegisterId(1),
                access: RegisterOperandAccess::Def,
                class: gpr_class,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }])
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::from_data(
                SelectedInstructionProvenanceData {
                    operations: vec![shared_op],
                    values: vec![val_lit],
                    work: vec![WorkSettlement {
                        site: PsiProvenance::Operation(shared_op),
                        units: 2,
                    }],
                    ..Default::default()
                },
            ),
        };
        let consumer = SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::WrappingAddI64,
            constraint: environment.selected_keys().add_i64,
            operands: (vec![
                SelectedOperand {
                    operand: 0,
                    virtual_register: VirtualRegisterId(0),
                    access: RegisterOperandAccess::Use,
                    class: gpr_class,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                },
                SelectedOperand {
                    operand: 1,
                    virtual_register: VirtualRegisterId(1),
                    access: RegisterOperandAccess::Use,
                    class: gpr_class,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                },
                SelectedOperand {
                    operand: 2,
                    virtual_register: VirtualRegisterId(2),
                    access: RegisterOperandAccess::Def,
                    class: gpr_class,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                },
            ])
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::from_data(
                SelectedInstructionProvenanceData {
                    operations: vec![shared_op],
                    values: vec![val_res],
                    work: vec![WorkSettlement {
                        site: PsiProvenance::Operation(shared_op),
                        units: 3,
                    }],
                    ..Default::default()
                },
            ),
        };

        function.calls.clear();
        function.memory_accesses.clear();
        function.blocks.truncate(1);
        function.blocks[0].id = SelectedBlockId(0);
        function.blocks[0].instructions = vec![literal, consumer];

        let action = LiteralFoldAction {
            block: SelectedBlockId(0),
            literal_instruction: SelectedInstructionId(0),
            consumer_instruction: SelectedInstructionId(1),
            victim: VirtualRegisterId(1),
            surviving: VirtualRegisterId(0),
            result: Some(VirtualRegisterId(2)),
            immediate: 0,
            immediate_constraint: environment.selected_keys().copy_i64,
        };

        let merged =
            rewritten_consumer(0, &function, &action, &rows).expect("shared op should coalesce");
        assert_eq!(merged.provenance.operations_slice(), vec![shared_op]);
        assert_eq!(
            merged.provenance.work_slice(),
            vec![WorkSettlement {
                site: PsiProvenance::Operation(shared_op),
                units: 5,
            }]
        );
        assert!(merged.provenance.work_settles_only_claimed_sites());

        // Negative case: unclaimed work site must be rejected rather than silently admitted.
        function.blocks[0].instructions[0]
            .provenance
            .push_work(WorkSettlement {
                site: PsiProvenance::Operation(unclaimed_op),
                units: 1,
            });
        assert!(matches!(
            rewritten_consumer(0, &function, &action, &rows),
            Err(LiteralFoldError::ConsumerMismatch { function: 0 })
        ));
    }
}
