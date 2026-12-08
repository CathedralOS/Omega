/*
  Always-on O(N) structural invariant verifier for `SelectedFunction` and
  `SelectedInstructionPlan`.

  Verifies in linear time:
  1. Every referenced `FrameStorageSlotId` (`Local` / `Outgoing`) and dedicated
     `LocalStorageSlotId` (via exhaustive `SelectedInstructionKind::slot_ref`)
     exists in the function's declared `local_storage_slots` or
     `outgoing_arguments`.
  2. Every `VirtualRegisterOrigin` that names an instruction or block resolves
     to an existing instruction or block in the function (catching dangling
     origins after instruction elision or rewrite passes).
  3. Every virtual register operand and edge transport references a declared
     virtual register, and every virtual register use is backed by a valid
     definition (entry-defined origin, instruction def, or edge parameter).
*/

use std::collections::HashSet;

use semantic_vocabulary::MachineId;

use crate::{
    FrameSlotAccess, FrameStorageSlotId, InstructionSlotRef, LocalStorageSlotId,
    OutgoingArgumentSlotId, SelectedAddressBase, SelectedBlockId, SelectedCaseDispatchSource,
    SelectedCasePayloadTransport, SelectedFunction, SelectedInstructionId, SelectedInstructionPlan,
    SelectedStructuralTransport, SelectedValueTransport, VirtualRegisterId, terminator_instruction,
    terminator_successors,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SelectedFunctionInvariantError {
    UnmappedLocalSlot {
        machine: MachineId,
        instruction: SelectedInstructionId,
        slot: LocalStorageSlotId,
    },
    UnmappedOutgoingSlot {
        machine: MachineId,
        instruction: SelectedInstructionId,
        slot: OutgoingArgumentSlotId,
    },
    UnmappedSuccessorLocalSlot {
        machine: MachineId,
        block: SelectedBlockId,
        slot: LocalStorageSlotId,
    },
    DanglingVirtualRegisterOrigin {
        machine: MachineId,
        register: VirtualRegisterId,
        origin_instruction: SelectedInstructionId,
    },
    DanglingBlockParameterOrigin {
        machine: MachineId,
        register: VirtualRegisterId,
        origin_block: SelectedBlockId,
    },
    UndeclaredVirtualRegister {
        machine: MachineId,
        instruction: SelectedInstructionId,
        register: VirtualRegisterId,
    },
    UndefinedVirtualRegisterUse {
        machine: MachineId,
        instruction: SelectedInstructionId,
        register: VirtualRegisterId,
    },
    UndeclaredEdgeVirtualRegister {
        machine: MachineId,
        block: SelectedBlockId,
        register: VirtualRegisterId,
    },
    UndefinedEdgeVirtualRegisterUse {
        machine: MachineId,
        block: SelectedBlockId,
        register: VirtualRegisterId,
    },
}

impl std::fmt::Display for SelectedFunctionInvariantError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "selected function invariant violated: {self:?}")
    }
}

impl std::error::Error for SelectedFunctionInvariantError {}

/// Verifies structural invariants for every function in a `SelectedInstructionPlan`
/// in O(N) linear time.
pub fn verify_selected_plan_invariants(
    plan: &SelectedInstructionPlan,
) -> Result<(), SelectedFunctionInvariantError> {
    for function in &plan.functions {
        verify_selected_function_invariants(function)?;
    }
    Ok(())
}

/// Verifies structural invariants for a single `SelectedFunction` in O(N) linear time.
pub fn verify_selected_function_invariants(
    function: &SelectedFunction,
) -> Result<(), SelectedFunctionInvariantError> {
    let machine = function.machine;

    let local_slots: HashSet<LocalStorageSlotId> = function
        .local_storage_slots
        .iter()
        .map(|slot| slot.id)
        .collect();
    let outgoing_slots: HashSet<OutgoingArgumentSlotId> = function
        .outgoing_arguments
        .iter()
        .map(|slot| slot.id)
        .collect();

    let dense = function.ids_are_positions();
    let block_count = function.blocks.len();
    let vreg_count = function.virtual_registers.len();

    let mut live_blocks_set: HashSet<SelectedBlockId> = if dense {
        HashSet::new()
    } else {
        HashSet::with_capacity(block_count)
    };

    let mut total_insts = 0usize;
    for block in &function.blocks {
        total_insts += block.instructions.len() + 1;
        if !dense {
            live_blocks_set.insert(block.id);
        }
    }

    let mut live_insts_set: HashSet<SelectedInstructionId> = if dense {
        HashSet::new()
    } else {
        HashSet::with_capacity(total_insts)
    };
    let declared_vregs_set: HashSet<VirtualRegisterId> = if dense {
        HashSet::new()
    } else {
        function.virtual_registers.iter().map(|v| v.id).collect()
    };

    let mut defined_dense: Vec<bool> = if dense {
        vec![false; vreg_count]
    } else {
        Vec::new()
    };
    let mut defined_set: HashSet<VirtualRegisterId> = if dense {
        HashSet::new()
    } else {
        HashSet::with_capacity(vreg_count)
    };

    let mark_defined = |reg: VirtualRegisterId,
                        defined_dense: &mut [bool],
                        defined_set: &mut HashSet<VirtualRegisterId>| {
        if dense {
            if let Some(slot) = defined_dense.get_mut(reg.0 as usize) {
                *slot = true;
            }
        } else {
            defined_set.insert(reg);
        }
    };

    for vreg in &function.virtual_registers {
        if vreg.origin.is_entry_defined() {
            mark_defined(vreg.id, &mut defined_dense, &mut defined_set);
        }
    }

    // Pass 1: check all frame/local slots via exhaustive `slot_ref()`, collect
    // live instruction IDs, and mark all vreg definitions.
    for block in &function.blocks {
        let term = terminator_instruction(&block.terminator);
        for inst in block.instructions.iter().chain(std::iter::once(term)) {
            if !dense {
                live_insts_set.insert(inst.id);
            }
            if let Some(slot_ref) = inst.kind.slot_ref() {
                match slot_ref {
                    InstructionSlotRef::Frame(FrameSlotAccess { slot, .. }) => match slot {
                        FrameStorageSlotId::Local(local) => {
                            if !local_slots.contains(&local) {
                                return Err(SelectedFunctionInvariantError::UnmappedLocalSlot {
                                    machine,
                                    instruction: inst.id,
                                    slot: local,
                                });
                            }
                        }
                        FrameStorageSlotId::Outgoing(outgoing) => {
                            if !outgoing_slots.contains(&outgoing) {
                                return Err(SelectedFunctionInvariantError::UnmappedOutgoingSlot {
                                    machine,
                                    instruction: inst.id,
                                    slot: outgoing,
                                });
                            }
                        }
                        FrameStorageSlotId::Incoming { .. }
                        | FrameStorageSlotId::ActivationBase => {}
                    },
                    InstructionSlotRef::DedicatedLocal { slot, .. } => {
                        if !local_slots.contains(&slot) {
                            return Err(SelectedFunctionInvariantError::UnmappedLocalSlot {
                                machine,
                                instruction: inst.id,
                                slot,
                            });
                        }
                    }
                }
            }
            for def in inst.vreg_defs() {
                mark_defined(def, &mut defined_dense, &mut defined_set);
            }
        }

        for succ in terminator_successors(&block.terminator) {
            for binding in &succ.bindings {
                if let SelectedValueTransport::Registers { parameter, .. } = binding.transport {
                    mark_defined(parameter, &mut defined_dense, &mut defined_set);
                }
            }
            for sb in &succ.structural_bindings {
                match sb.transport {
                    SelectedStructuralTransport::Address {
                        base, destination, ..
                    }
                    | SelectedStructuralTransport::ScalarReference {
                        base, destination, ..
                    } => {
                        if !local_slots.contains(&destination) {
                            return Err(
                                SelectedFunctionInvariantError::UnmappedSuccessorLocalSlot {
                                    machine,
                                    block: block.id,
                                    slot: destination,
                                },
                            );
                        }
                        if let SelectedAddressBase::Local(slot) = base
                            && !local_slots.contains(&slot)
                        {
                            return Err(
                                SelectedFunctionInvariantError::UnmappedSuccessorLocalSlot {
                                    machine,
                                    block: block.id,
                                    slot,
                                },
                            );
                        }
                    }
                    SelectedStructuralTransport::WholeValue { destination, .. } => {
                        if !local_slots.contains(&destination) {
                            return Err(
                                SelectedFunctionInvariantError::UnmappedSuccessorLocalSlot {
                                    machine,
                                    block: block.id,
                                    slot: destination,
                                },
                            );
                        }
                    }
                    SelectedStructuralTransport::Unused => {}
                }
            }
            if let Some(case) = &succ.structural_case {
                if let SelectedCaseDispatchSource::Local { slot } = case.source
                    && !local_slots.contains(&slot)
                {
                    return Err(SelectedFunctionInvariantError::UnmappedSuccessorLocalSlot {
                        machine,
                        block: block.id,
                        slot,
                    });
                }
                for payload in &case.payloads {
                    match payload.transport {
                        SelectedCasePayloadTransport::Registers { parameter, .. }
                        | SelectedCasePayloadTransport::Unmaterialized { parameter } => {
                            mark_defined(parameter, &mut defined_dense, &mut defined_set);
                        }
                        SelectedCasePayloadTransport::Unused => {}
                    }
                }
            }
        }
    }

    // Pass 2: verify every VirtualRegisterOrigin points to a live instruction/block.
    for vreg in &function.virtual_registers {
        if let Some(inst_id) = vreg.origin.origin_instruction() {
            let exists = if dense {
                (inst_id.0 as usize) < total_insts
            } else {
                live_insts_set.contains(&inst_id)
            };
            if !exists {
                return Err(
                    SelectedFunctionInvariantError::DanglingVirtualRegisterOrigin {
                        machine,
                        register: vreg.id,
                        origin_instruction: inst_id,
                    },
                );
            }
        }
        if let Some(block_id) = vreg.origin.origin_block() {
            let exists = if dense {
                (block_id.0 as usize) < block_count
            } else {
                live_blocks_set.contains(&block_id)
            };
            if !exists {
                return Err(
                    SelectedFunctionInvariantError::DanglingBlockParameterOrigin {
                        machine,
                        register: vreg.id,
                        origin_block: block_id,
                    },
                );
            }
        }
    }

    let is_declared = |reg: VirtualRegisterId| -> bool {
        if dense {
            (reg.0 as usize) < vreg_count
        } else {
            declared_vregs_set.contains(&reg)
        }
    };
    let is_defined = |reg: VirtualRegisterId| -> bool {
        if dense {
            defined_dense.get(reg.0 as usize).copied().unwrap_or(false)
        } else {
            defined_set.contains(&reg)
        }
    };

    // Pass 3: verify every instruction operand and successor edge register is
    // declared, and every use is backed by a valid definition.
    for block in &function.blocks {
        let term = terminator_instruction(&block.terminator);
        for inst in block.instructions.iter().chain(std::iter::once(term)) {
            for op in &inst.operands {
                if !is_declared(op.virtual_register) {
                    return Err(SelectedFunctionInvariantError::UndeclaredVirtualRegister {
                        machine,
                        instruction: inst.id,
                        register: op.virtual_register,
                    });
                }
                if op.access.reads() && !is_defined(op.virtual_register) {
                    return Err(
                        SelectedFunctionInvariantError::UndefinedVirtualRegisterUse {
                            machine,
                            instruction: inst.id,
                            register: op.virtual_register,
                        },
                    );
                }
            }
        }

        for succ in terminator_successors(&block.terminator) {
            for binding in &succ.bindings {
                if let SelectedValueTransport::Registers {
                    argument,
                    parameter,
                } = binding.transport
                {
                    if !is_declared(argument) {
                        return Err(
                            SelectedFunctionInvariantError::UndeclaredEdgeVirtualRegister {
                                machine,
                                block: block.id,
                                register: argument,
                            },
                        );
                    }
                    if !is_declared(parameter) {
                        return Err(
                            SelectedFunctionInvariantError::UndeclaredEdgeVirtualRegister {
                                machine,
                                block: block.id,
                                register: parameter,
                            },
                        );
                    }
                    if !is_defined(argument) {
                        return Err(
                            SelectedFunctionInvariantError::UndefinedEdgeVirtualRegisterUse {
                                machine,
                                block: block.id,
                                register: argument,
                            },
                        );
                    }
                }
            }
            for sb in &succ.structural_bindings {
                let used = match sb.transport {
                    SelectedStructuralTransport::Address {
                        base: SelectedAddressBase::Register(reg),
                        ..
                    }
                    | SelectedStructuralTransport::ScalarReference {
                        base: SelectedAddressBase::Register(reg),
                        ..
                    }
                    | SelectedStructuralTransport::WholeValue { argument: reg, .. } => Some(reg),
                    SelectedStructuralTransport::Address { .. }
                    | SelectedStructuralTransport::ScalarReference { .. }
                    | SelectedStructuralTransport::Unused => None,
                };
                if let Some(reg) = used {
                    if !is_declared(reg) {
                        return Err(
                            SelectedFunctionInvariantError::UndeclaredEdgeVirtualRegister {
                                machine,
                                block: block.id,
                                register: reg,
                            },
                        );
                    }
                    if !is_defined(reg) {
                        return Err(
                            SelectedFunctionInvariantError::UndefinedEdgeVirtualRegisterUse {
                                machine,
                                block: block.id,
                                register: reg,
                            },
                        );
                    }
                }
            }
            if let Some(case) = &succ.structural_case {
                if let SelectedCaseDispatchSource::Borrowed { pointer, .. } = case.source {
                    if !is_declared(pointer) {
                        return Err(
                            SelectedFunctionInvariantError::UndeclaredEdgeVirtualRegister {
                                machine,
                                block: block.id,
                                register: pointer,
                            },
                        );
                    }
                    if !is_defined(pointer) {
                        return Err(
                            SelectedFunctionInvariantError::UndefinedEdgeVirtualRegisterUse {
                                machine,
                                block: block.id,
                                register: pointer,
                            },
                        );
                    }
                }
                for payload in &case.payloads {
                    match payload.transport {
                        SelectedCasePayloadTransport::Registers {
                            argument,
                            parameter,
                        } => {
                            if !is_declared(argument) {
                                return Err(
                                    SelectedFunctionInvariantError::UndeclaredEdgeVirtualRegister {
                                        machine,
                                        block: block.id,
                                        register: argument,
                                    },
                                );
                            }
                            if !is_declared(parameter) {
                                return Err(
                                    SelectedFunctionInvariantError::UndeclaredEdgeVirtualRegister {
                                        machine,
                                        block: block.id,
                                        register: parameter,
                                    },
                                );
                            }
                            if !is_defined(argument) {
                                return Err(
                                    SelectedFunctionInvariantError::UndefinedEdgeVirtualRegisterUse {
                                        machine,
                                        block: block.id,
                                        register: argument,
                                    },
                                );
                            }
                        }
                        SelectedCasePayloadTransport::Unmaterialized { parameter } => {
                            if !is_declared(parameter) {
                                return Err(
                                    SelectedFunctionInvariantError::UndeclaredEdgeVirtualRegister {
                                        machine,
                                        block: block.id,
                                        register: parameter,
                                    },
                                );
                            }
                        }
                        SelectedCasePayloadTransport::Unused => {}
                    }
                }
            }
        }
    }

    Ok(())
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use register_model::{RegisterClassId, RegisterConstraintKey, RegisterOperandAccess};
    use semantic_vocabulary::{BlockId, EdgeId, MachineId, ScalarType, ValueId};

    use super::*;
    use crate::{
        SelectedBlock, SelectedBlockOrigin, SelectedBlocks, SelectedFunctionContracts,
        SelectedInstruction, SelectedInstructionKind, SelectedInstructionProvenance,
        SelectedLocalStorageSlot, SelectedOperand, SelectedTerminator, VirtualRegister,
        VirtualRegisterOrigin,
    };

    fn test_machine() -> MachineId {
        MachineId::new(1).expect("nonzero machine")
    }

    fn test_constraint() -> RegisterConstraintKey {
        RegisterConstraintKey::instruction(1)
    }

    fn minimal_function() -> SelectedFunction {
        let machine = test_machine();
        let entry_block = SelectedBlockId(0);
        let slot = LocalStorageSlotId::Spill {
            register: VirtualRegisterId(0),
        };
        let v0 = VirtualRegister {
            id: VirtualRegisterId(0),
            scalar_type: ScalarType::Boolean,
            class: RegisterClassId(0),
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(0),
                source_value: ValueId::new(1).expect("nonzero value"),
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        let load = SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::Load64Frame {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            constraint: test_constraint(),
            operands: vec![SelectedOperand {
                operand: 0,
                virtual_register: VirtualRegisterId(0),
                access: RegisterOperandAccess::Def,
                class: RegisterClassId(0),
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }],
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let ret = SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::ReturnScalar,
            constraint: test_constraint(),
            operands: vec![SelectedOperand {
                operand: 0,
                virtual_register: VirtualRegisterId(0),
                access: RegisterOperandAccess::Use,
                class: RegisterClassId(0),
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }],
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
            provenance: SelectedInstructionProvenance::default(),
        };
        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine,
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: vec![SelectedLocalStorageSlot {
                    id: slot,
                    byte_size: 8,
                    alignment: 8,
                }],
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![v0],
            }),
            entry_block,
            blocks: SelectedBlocks::from(vec![SelectedBlock {
                id: entry_block,
                origin: SelectedBlockOrigin::Source(BlockId::new(1).expect("nonzero block")),
                instructions: vec![load],
                terminator: SelectedTerminator::Return {
                    instruction: ret,
                    psi_return_edge: EdgeId::new(1).expect("nonzero edge"),
                },
            }]),
        }
    }

    #[test]
    fn valid_function_passes_invariants() {
        let function = minimal_function();
        assert_eq!(verify_selected_function_invariants(&function), Ok(()));
    }

    #[test]
    fn catches_unmapped_frame_storage_slot() {
        let mut function = minimal_function();
        let bogus_slot = LocalStorageSlotId::Spill {
            register: VirtualRegisterId(99),
        };
        function.blocks[0].instructions[0].kind = SelectedInstructionKind::Load64Frame {
            slot: FrameStorageSlotId::Local(bogus_slot),
            byte_offset: 0,
        };
        assert_eq!(
            verify_selected_function_invariants(&function),
            Err(SelectedFunctionInvariantError::UnmappedLocalSlot {
                machine: test_machine(),
                instruction: SelectedInstructionId(0),
                slot: bogus_slot,
            })
        );
    }

    #[test]
    fn catches_dangling_vreg_origin() {
        let mut function = minimal_function();
        Arc::make_mut(&mut function.contracts).virtual_registers[0].origin =
            VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(42),
                source_value: ValueId::new(1).expect("nonzero value"),
            };
        assert_eq!(
            verify_selected_function_invariants(&function),
            Err(
                SelectedFunctionInvariantError::DanglingVirtualRegisterOrigin {
                    machine: test_machine(),
                    register: VirtualRegisterId(0),
                    origin_instruction: SelectedInstructionId(42),
                }
            )
        );
    }

    #[test]
    fn catches_undefined_vreg_use() {
        let mut function = minimal_function();
        // Replace the defining load with an instruction that does not define v0.
        function.blocks[0].instructions[0] = SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::CopyI64,
            constraint: test_constraint(),
            operands: Vec::new(),
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
            provenance: SelectedInstructionProvenance::default(),
        };
        assert_eq!(
            verify_selected_function_invariants(&function),
            Err(
                SelectedFunctionInvariantError::UndefinedVirtualRegisterUse {
                    machine: test_machine(),
                    instruction: SelectedInstructionId(1),
                    register: VirtualRegisterId(0),
                }
            )
        );
    }
}
