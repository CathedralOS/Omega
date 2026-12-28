// Selected instruction fixture builders shared by vector promotion, LICM,
// if-conversion and cleanup tests. Keep the caller's chosen constraint and
// explicitly copy its implicit register effects only for row-based fixtures.
use super::*;
use selected_instructions::SelectedFunctionContracts;
use semantic_vocabulary::{BlockId, EdgeId};

pub(super) fn entry_origin(parameter_index: usize, source_value: u64) -> VirtualRegisterOrigin {
    VirtualRegisterOrigin::EntryParameter {
        parameter_index,
        source_value: ValueId::new(source_value).unwrap(),
    }
}

pub(super) fn scratch_origin(instruction: u32, operand: u16) -> VirtualRegisterOrigin {
    VirtualRegisterOrigin::InstructionScratch {
        instruction: SelectedInstructionId(instruction),
        operand,
    }
}

pub(super) fn result_origin(instruction: u32, source_value: u64) -> VirtualRegisterOrigin {
    VirtualRegisterOrigin::InstructionResult {
        instruction: SelectedInstructionId(instruction),
        source_value: ValueId::new(source_value).unwrap(),
    }
}

pub(super) fn plain_virtual_register(
    id: VirtualRegisterId,
    class: register_model::RegisterClassId,
    scalar_type: ScalarType,
    origin: VirtualRegisterOrigin,
) -> VirtualRegister {
    VirtualRegister {
        id,
        class,
        scalar_type,
        origin,
        definition_site: None,
        entry_fixed_view: None,
    }
}

pub(super) fn scratch_virtual_register(
    id: VirtualRegisterId,
    class: register_model::RegisterClassId,
    scalar_type: ScalarType,
    instruction: SelectedInstructionId,
    operand: u16,
) -> VirtualRegister {
    plain_virtual_register(
        id,
        class,
        scalar_type,
        VirtualRegisterOrigin::InstructionScratch {
            instruction,
            operand,
        },
    )
}

pub(super) fn entry_virtual_register(
    id: VirtualRegisterId,
    class: register_model::RegisterClassId,
    scalar_type: ScalarType,
    source_value: semantic_vocabulary::ValueId,
    parameter_index: usize,
) -> VirtualRegister {
    plain_virtual_register(
        id,
        class,
        scalar_type,
        VirtualRegisterOrigin::EntryParameter {
            source_value,
            parameter_index,
        },
    )
}

pub(super) fn structural_parameter_register(
    id: VirtualRegisterId,
    class: register_model::RegisterClassId,
    scalar_type: ScalarType,
    place: semantic_vocabulary::PlaceId,
    parameter_index: usize,
) -> VirtualRegister {
    plain_virtual_register(
        id,
        class,
        scalar_type,
        VirtualRegisterOrigin::StructuralParameter {
            place,
            parameter_index,
        },
    )
}

pub(super) fn legalized_structural_parameter(
    place: semantic_vocabulary::PlaceId,
    position: u32,
    structural_type: semantic_vocabulary::StructuralTypeId,
    access: terminal_psi::StructuralAccess,
) -> target_vocabulary::LegalizedCallUnitParameter {
    let shape = calling_conventions::ValueShape {
        class: calling_conventions::ValueClass::Integer,
        byte_size: 8,
        alignment: 8,
    };
    target_vocabulary::LegalizedCallUnitParameter {
        semantic: terminal_psi::StructuralParameterDeclaration {
            place,
            position,
            structural_type,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            access,
            qualifications: vec![],
            projected_qualifications: Vec::new(),
            additional_input_qualifications: vec![],
        },
        target: target_vocabulary::TargetStructuralParameter {
            place,
            structural_type,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            access,
            projected_qualifications: std::sync::Arc::from([]),
            shape,
            placement: calling_conventions::ValuePlacement {
                shape,
                locations: vec![],
            },
        },
    }
}

pub(super) fn plain_register_operand(
    operand: u16,
    virtual_register: VirtualRegisterId,
    access: RegisterOperandAccess,
    class: register_model::RegisterClassId,
) -> SelectedOperand {
    SelectedOperand {
        operand,
        virtual_register,
        access,
        class,
        fixed_view: None,
        tied_to: None,
        early_clobber: false,
    }
}

// LICM fixtures can omit fixed views, ties and early clobbers even when the
// instruction still carries the row's implicit uses, definitions and clobbers.
pub(super) fn plain_register_operands(
    row: &register_model::RegisterInstructionConstraint,
    registers: &[VirtualRegisterId],
) -> selected_instructions::SelectedOperands {
    registers
        .iter()
        .enumerate()
        .map(|(index, &register)| {
            let operand = &row.operands[index];
            plain_register_operand(operand.operand, register, operand.access, operand.class)
        })
        .collect()
}

pub(super) fn instruction_without_operands(
    id: SelectedInstructionId,
    kind: SelectedInstructionKind,
    constraint: register_model::RegisterConstraintKey,
) -> SelectedInstruction {
    plain_instruction(id, kind, constraint, Default::default())
}

pub(super) fn plain_instruction(
    id: SelectedInstructionId,
    kind: SelectedInstructionKind,
    constraint: register_model::RegisterConstraintKey,
    operands: selected_instructions::SelectedOperands,
) -> SelectedInstruction {
    SelectedInstruction {
        id,
        kind,
        constraint,
        operands,
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: SelectedInstructionProvenance::default(),
    }
}

pub(super) fn instruction_with_provenance(
    id: SelectedInstructionId,
    kind: SelectedInstructionKind,
    constraint: register_model::RegisterConstraintKey,
    operands: selected_instructions::SelectedOperands,
    provenance: SelectedInstructionProvenance,
) -> SelectedInstruction {
    SelectedInstruction {
        provenance,
        ..plain_instruction(id, kind, constraint, operands)
    }
}

pub(super) fn instruction_from_constraint_row(
    id: SelectedInstructionId,
    kind: SelectedInstructionKind,
    constraint: register_model::RegisterConstraintKey,
    operands: selected_instructions::SelectedOperands,
    row: &register_model::RegisterInstructionConstraint,
) -> SelectedInstruction {
    instruction_with_implicit_effects(
        id,
        kind,
        constraint,
        operands,
        row.implicit_uses.as_slice().into(),
        row.implicit_defs.as_slice().into(),
        row.clobbers.as_slice().into(),
    )
}

pub(super) fn instruction_with_implicit_effects(
    id: SelectedInstructionId,
    kind: SelectedInstructionKind,
    constraint: register_model::RegisterConstraintKey,
    operands: selected_instructions::SelectedOperands,
    implicit_uses: selected_instructions::RegisterUnitList,
    implicit_defs: selected_instructions::RegisterUnitList,
    clobbers: selected_instructions::RegisterUnitList,
) -> SelectedInstruction {
    SelectedInstruction {
        implicit_uses,
        implicit_defs,
        clobbers,
        ..plain_instruction(id, kind, constraint, operands)
    }
}

pub(super) fn semantic_successor(
    block: SelectedBlockId,
    source_target: semantic_vocabulary::BlockId,
    psi_edge: Option<semantic_vocabulary::EdgeId>,
) -> selected_instructions::SelectedSuccessor {
    selected_instructions::SelectedSuccessor {
        block,
        role: selected_instructions::SelectedSuccessorRole::Semantic,
        source_target,
        psi_edge,
        structural_case: None,
        bindings: vec![],
        structural_bindings: vec![],
        work: vec![],
    }
}

pub(super) fn successor_from_raw_ids(
    block: u32,
    source_target: u64,
    psi_edge: u64,
) -> selected_instructions::SelectedSuccessor {
    semantic_successor(
        SelectedBlockId(block),
        BlockId::new(source_target).unwrap(),
        Some(EdgeId::new(psi_edge).unwrap()),
    )
}

pub(super) fn successor_with_edge_id(
    block: u32,
    source_target: u64,
    psi_edge: EdgeId,
) -> selected_instructions::SelectedSuccessor {
    semantic_successor(
        SelectedBlockId(block),
        BlockId::new(source_target).unwrap(),
        Some(psi_edge),
    )
}

pub(super) fn return_unit_terminator(
    id: u32,
    key: register_model::RegisterConstraintKey,
    edge: u64,
) -> SelectedTerminator {
    SelectedTerminator::Return {
        instruction: instruction_without_operands(
            SelectedInstructionId(id),
            SelectedInstructionKind::ReturnUnit,
            key,
        ),
        psi_return_edge: EdgeId::new(edge).unwrap(),
    }
}

pub(super) fn return_terminator(instruction: SelectedInstruction, edge: u64) -> SelectedTerminator {
    SelectedTerminator::Return {
        instruction,
        psi_return_edge: EdgeId::new(edge).unwrap(),
    }
}

pub(super) fn jump_to(
    id: u32,
    key: register_model::RegisterConstraintKey,
    block: u32,
    source_target: u64,
    psi_edge: u64,
) -> SelectedTerminator {
    SelectedTerminator::Jump {
        instruction: instruction_without_operands(
            SelectedInstructionId(id),
            SelectedInstructionKind::Jump,
            key,
        ),
        successor: successor_from_raw_ids(block, source_target, psi_edge),
    }
}

pub(super) fn block_from_raw_ids(
    id: u32,
    origin: u64,
    instructions: Vec<SelectedInstruction>,
    terminator: SelectedTerminator,
) -> SelectedBlock {
    SelectedBlock {
        id: SelectedBlockId(id),
        origin: SelectedBlockOrigin::Source(BlockId::new(origin).unwrap()),
        instructions,
        terminator,
    }
}

pub(super) fn selected_block(
    id: SelectedBlockId,
    origin: SelectedBlockOrigin,
    instructions: Vec<SelectedInstruction>,
    terminator: SelectedTerminator,
) -> SelectedBlock {
    SelectedBlock {
        id,
        origin,
        instructions,
        terminator,
    }
}

pub(super) fn empty_contracts(
    machine: semantic_vocabulary::MachineId,
    virtual_registers: Vec<VirtualRegister>,
) -> SelectedFunctionContracts {
    SelectedFunctionContracts {
        machine,
        attachment: None,
        provenance: target_vocabulary::TerminalPsiProvenance::default(),
        structural: None,
        local_storage_slots: vec![],
        outgoing_arguments: vec![],
        calls: vec![],
        normalized_foreign_calls: vec![],
        memory_accesses: vec![],
        boundary_settlements: vec![],
        structural_block_parameters: vec![],
        virtual_registers,
    }
}
