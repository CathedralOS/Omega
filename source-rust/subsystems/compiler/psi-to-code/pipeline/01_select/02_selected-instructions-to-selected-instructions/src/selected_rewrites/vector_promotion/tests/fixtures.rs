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
            qualifications: vec![].into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: vec![].into(),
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
        payloads: Default::default(),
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

pub(super) fn signed_i64() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap())
}

pub(super) fn unsigned_u64() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap())
}

pub(super) fn unsigned_u128() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap())
}

pub(super) fn block_parameter_origin(
    block: u32,
    parameter_index: usize,
    source_value: u64,
) -> VirtualRegisterOrigin {
    VirtualRegisterOrigin::BlockParameter {
        source_value: ValueId::new(source_value).unwrap(),
        block: SelectedBlockId(block),
        parameter_index,
    }
}

pub(super) fn structural_slot(operation: u64, place: u64) -> LocalStorageSlotId {
    LocalStorageSlotId::Structural {
        operation: semantic_vocabulary::OperationId::new(operation).unwrap(),
        place: semantic_vocabulary::PlaceId::new(place).unwrap(),
    }
}

pub(super) fn inlined_slot(call_site: u32, slot_index: u32) -> LocalStorageSlotId {
    LocalStorageSlotId::Inlined {
        call_site,
        slot_index,
    }
}

pub(super) fn local_storage_slot(
    slot: LocalStorageSlotId,
    byte_size: u32,
    alignment: u16,
) -> selected_instructions::SelectedLocalStorageSlot {
    selected_instructions::SelectedLocalStorageSlot {
        id: slot,
        byte_size,
        alignment,
        reason: selected_instructions::StackSlotReason::for_test_slot(slot),
    }
}

pub(super) fn local_memory_access(
    instruction: u32,
    operation: u64,
    place: u64,
    slot: LocalStorageSlotId,
    is_write: bool,
    byte_offset: u32,
    byte_count: u32,
) -> selected_instructions::SelectedMemoryAccess {
    selected_instructions::SelectedMemoryAccess {
        instruction: SelectedInstructionId(instruction),
        origin: selected_instructions::SelectedMemoryAccessOrigin::Operation(
            semantic_vocabulary::OperationId::new(operation).unwrap(),
        ),
        place: semantic_vocabulary::PlaceId::new(place).unwrap(),
        byte_offset,
        byte_count,
        role: if is_write {
            SelectedMemoryAccessRole::WriteLocal { slot }
        } else {
            SelectedMemoryAccessRole::ReadLocal { slot }
        },
    }
}

pub(super) fn register_value_binding(
    argument: u32,
    parameter: u32,
    scalar_type: ScalarType,
) -> SelectedValueBinding {
    register_value_binding_values(
        argument,
        u64::from(argument) + 1,
        parameter,
        u64::from(parameter) + 1,
        scalar_type,
    )
}

pub(super) fn register_value_binding_values(
    argument: u32,
    argument_value: u64,
    parameter: u32,
    parameter_value: u64,
    scalar_type: ScalarType,
) -> SelectedValueBinding {
    SelectedValueBinding {
        semantic: operation_operands::values::ValueBinding {
            argument: ValueId::new(argument_value).unwrap(),
            parameter: ValueId::new(parameter_value).unwrap(),
            scalar_type,
        },
        transport: SelectedValueTransport::Registers {
            argument: VirtualRegisterId(argument),
            parameter: VirtualRegisterId(parameter),
        },
    }
}

pub(super) fn successor_with_bindings(
    block: u32,
    source_target: u64,
    psi_edge: u64,
    bindings: Vec<SelectedValueBinding>,
) -> selected_instructions::SelectedSuccessor {
    selected_instructions::SelectedSuccessor {
        bindings,
        ..successor_from_raw_ids(block, source_target, psi_edge)
    }
}

pub(super) fn operand_from_row(
    row: &RegisterInstructionConstraint,
    operand_index: usize,
    virtual_register: VirtualRegisterId,
) -> SelectedOperand {
    let constraint = &row.operands[operand_index];
    SelectedOperand {
        operand: constraint.operand,
        virtual_register,
        access: constraint.access,
        class: constraint.class,
        fixed_view: constraint.fixed_view,
        tied_to: constraint.tied_to,
        early_clobber: constraint.early_clobber,
    }
}

/// Target-bound builder for `SelectedFunction` unit tests across `vector_promotion`.
pub(super) struct SelectedIrFixture {
    pub(super) environment: ValidatedTargetRegisterEnvironment,
    pub(super) keys: SelectedConstraintKeys,
    pub(super) gpr_class: RegisterClassId,
    pub(super) vector_class: Option<RegisterClassId>,
}

impl SelectedIrFixture {
    pub(super) fn for_target(target: target::NativeTarget) -> Self {
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let gpr_class = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
        let vector_class = keys
            .packed_load_128
            .and_then(|key| environment.constraint(key))
            .map(|row| row.operands[1].class);
        Self {
            environment,
            keys,
            gpr_class,
            vector_class,
        }
    }

    pub(super) fn macos_arm64() -> Self {
        Self::for_target(target::NativeTarget::macos_arm64())
    }

    pub(super) fn linux_arm64() -> Self {
        Self::for_target(target::NativeTarget::linux_arm64())
    }

    pub(super) fn linux_x64() -> Self {
        Self::for_target(target::NativeTarget::linux_x64())
    }

    pub(super) fn row(&self, key: RegisterConstraintKey) -> &RegisterInstructionConstraint {
        self.environment.constraint(key).unwrap()
    }

    pub(super) fn vector_register_class(&self) -> RegisterClassId {
        self.vector_class
            .expect("target must provide VECTOR128 class")
    }

    pub(super) fn instruction(
        &self,
        id: u32,
        kind: SelectedInstructionKind,
        key: RegisterConstraintKey,
        registers: &[u32],
    ) -> SelectedInstruction {
        let row = self.row(key);
        let operands = registers
            .iter()
            .enumerate()
            .map(|(index, &register)| operand_from_row(row, index, VirtualRegisterId(register)))
            .collect();
        instruction_from_constraint_row(SelectedInstructionId(id), kind, key, operands, row)
    }

    pub(super) fn full_instruction(
        &self,
        id: u32,
        kind: SelectedInstructionKind,
        key: RegisterConstraintKey,
        registers: &[u32],
    ) -> SelectedInstruction {
        let row = self.row(key);
        let virtual_registers: Vec<VirtualRegisterId> =
            registers.iter().copied().map(VirtualRegisterId).collect();
        let operands = super::cleanup::make_operands(row, &virtual_registers).into();
        instruction_from_constraint_row(SelectedInstructionId(id), kind, key, operands, row)
    }

    pub(super) fn plain_row_instruction(
        &self,
        id: u32,
        kind: SelectedInstructionKind,
        key: RegisterConstraintKey,
        registers: &[u32],
    ) -> SelectedInstruction {
        let row = self.row(key);
        let virtual_registers: Vec<VirtualRegisterId> =
            registers.iter().copied().map(VirtualRegisterId).collect();
        let operands = plain_register_operands(row, &virtual_registers);
        instruction_from_constraint_row(SelectedInstructionId(id), kind, key, operands, row)
    }

    pub(super) fn plain_only_instruction(
        &self,
        id: u32,
        kind: SelectedInstructionKind,
        key: RegisterConstraintKey,
        registers: &[u32],
    ) -> SelectedInstruction {
        let row = self.row(key);
        let operands = registers
            .iter()
            .enumerate()
            .map(|(index, &register)| operand_from_row(row, index, VirtualRegisterId(register)))
            .collect();
        plain_instruction(SelectedInstructionId(id), kind, key, operands)
    }

    pub(super) fn instruction_with_provenance(
        &self,
        id: u32,
        kind: SelectedInstructionKind,
        key: RegisterConstraintKey,
        registers: &[u32],
        provenance: SelectedInstructionProvenance,
    ) -> SelectedInstruction {
        let mut built = self.instruction(id, kind, key, registers);
        built.provenance = provenance;
        built
    }

    pub(super) fn plain_with_provenance(
        &self,
        id: u32,
        kind: SelectedInstructionKind,
        key: RegisterConstraintKey,
        registers: &[u32],
        provenance: SelectedInstructionProvenance,
    ) -> SelectedInstruction {
        let mut built = self.plain_only_instruction(id, kind, key, registers);
        built.provenance = provenance;
        built
    }

    pub(super) fn materialize_u64(
        &self,
        id: u32,
        value: u128,
        destination: u32,
    ) -> SelectedInstruction {
        self.instruction(
            id,
            SelectedInstructionKind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::from_integer_value(
                    IntegerValue::Unsigned(value),
                )
                .expect("selected immediate fits 64 bits"),
            },
            self.keys.materialize_i64,
            &[destination],
        )
    }

    pub(super) fn materialize_i64(
        &self,
        id: u32,
        value: i128,
        destination: u32,
    ) -> SelectedInstruction {
        self.instruction(
            id,
            SelectedInstructionKind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::from_integer_value(
                    IntegerValue::for_sign(IntegerSign::Signed, value).unwrap(),
                )
                .expect("selected immediate fits 64 bits"),
            },
            self.keys.materialize_i64,
            &[destination],
        )
    }

    pub(super) fn compare_i64(&self, id: u32, left: u32, right: u32) -> SelectedInstruction {
        self.instruction(
            id,
            SelectedInstructionKind::CompareI64,
            self.keys.compare_i64,
            &[left, right],
        )
    }

    pub(super) fn compare_zero(&self, id: u32, register: u32) -> SelectedInstruction {
        self.instruction(
            id,
            SelectedInstructionKind::CompareI64Zero,
            self.keys.compare_i64_zero,
            &[register],
        )
    }

    pub(super) fn compare_immediate(
        &self,
        id: u32,
        register: u32,
        immediate: IntegerValue,
    ) -> SelectedInstruction {
        self.instruction(
            id,
            SelectedInstructionKind::CompareI64Immediate {
                immediate: selected_instructions::SelectedInt64Immediate::from_integer_value(
                    immediate,
                )
                .expect("selected immediate fits 64 bits"),
            },
            self.keys.compare_i64_immediate,
            &[register],
        )
    }

    pub(super) fn copy_i64(&self, id: u32, source: u32, destination: u32) -> SelectedInstruction {
        self.instruction(
            id,
            SelectedInstructionKind::CopyI64,
            self.keys.copy_i64,
            &[source, destination],
        )
    }

    pub(super) fn store_frame(
        &self,
        id: u32,
        kind: SelectedInstructionKind,
        key: RegisterConstraintKey,
        value: u32,
        scratch: u32,
    ) -> SelectedInstruction {
        if self.row(key).operands.len() == 2 {
            self.instruction(id, kind, key, &[value, scratch])
        } else {
            self.instruction(id, kind, key, &[value])
        }
    }

    pub(super) fn store64_local(
        &self,
        id: u32,
        slot: LocalStorageSlotId,
        byte_offset: u32,
        value: u32,
        scratch: u32,
    ) -> SelectedInstruction {
        self.store_frame(
            id,
            SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot).into(),
                byte_offset,
            },
            self.keys.store64.unwrap(),
            value,
            scratch,
        )
    }

    pub(super) fn load64_local(
        &self,
        id: u32,
        slot: LocalStorageSlotId,
        byte_offset: u32,
        destination: u32,
    ) -> SelectedInstruction {
        self.instruction(
            id,
            SelectedInstructionKind::Load64Frame {
                slot: FrameStorageSlotId::Local(slot).into(),
                byte_offset,
            },
            self.keys.load64_frame.unwrap(),
            &[destination],
        )
    }

    pub(super) fn store32_local(
        &self,
        id: u32,
        slot: LocalStorageSlotId,
        byte_offset: u32,
        value: u32,
        scratch: u32,
    ) -> SelectedInstruction {
        self.store_frame(
            id,
            SelectedInstructionKind::Store32Frame {
                slot: FrameStorageSlotId::Local(slot).into(),
                byte_offset,
            },
            self.keys.store32_frame.unwrap(),
            value,
            scratch,
        )
    }

    pub(super) fn load32_local(
        &self,
        id: u32,
        slot: LocalStorageSlotId,
        byte_offset: u32,
        destination: u32,
    ) -> SelectedInstruction {
        self.instruction(
            id,
            SelectedInstructionKind::Load32Frame {
                slot: FrameStorageSlotId::Local(slot).into(),
                byte_offset,
            },
            self.keys.load32_frame.unwrap(),
            &[destination],
        )
    }

    pub(super) fn jump(
        &self,
        id: u32,
        target_block: u32,
        source_target: u64,
        psi_edge: u64,
    ) -> SelectedTerminator {
        self.jump_with_bindings(id, target_block, source_target, psi_edge, Vec::new())
    }

    pub(super) fn jump_with_bindings(
        &self,
        id: u32,
        target_block: u32,
        source_target: u64,
        psi_edge: u64,
        bindings: Vec<SelectedValueBinding>,
    ) -> SelectedTerminator {
        SelectedTerminator::Jump {
            instruction: self.instruction(id, SelectedInstructionKind::Jump, self.keys.jump, &[]),
            successor: successor_with_bindings(target_block, source_target, psi_edge, bindings),
        }
    }

    pub(super) fn branch_nonzero(
        &self,
        id: u32,
        when_nonzero: selected_instructions::SelectedSuccessor,
        when_zero: selected_instructions::SelectedSuccessor,
    ) -> SelectedTerminator {
        SelectedTerminator::ConditionalBranch {
            instruction: self.instruction(
                id,
                SelectedInstructionKind::ConditionalBranchNonZero,
                self.keys.conditional_branch,
                &[],
            ),
            when_nonzero,
            when_zero,
        }
    }

    pub(super) fn branch_zero(
        &self,
        id: u32,
        when_zero: selected_instructions::SelectedSuccessor,
        when_nonzero: selected_instructions::SelectedSuccessor,
    ) -> SelectedTerminator {
        SelectedTerminator::ConditionalBranchZero {
            instruction: self.instruction(
                id,
                SelectedInstructionKind::ConditionalBranchZero,
                self.keys.conditional_branch,
                &[],
            ),
            when_zero,
            when_nonzero,
        }
    }

    pub(super) fn branch_i64_less_than(
        &self,
        id: u32,
        when_less: selected_instructions::SelectedSuccessor,
        when_not_less: selected_instructions::SelectedSuccessor,
    ) -> SelectedTerminator {
        SelectedTerminator::ConditionalBranchI64LessThan {
            instruction: self.instruction(
                id,
                SelectedInstructionKind::ConditionalBranchI64LessThan,
                self.keys.conditional_branch,
                &[],
            ),
            when_less,
            when_not_less,
        }
    }

    pub(super) fn branch_i64_greater_or_equal(
        &self,
        id: u32,
        when_not_less: selected_instructions::SelectedSuccessor,
        when_less: selected_instructions::SelectedSuccessor,
    ) -> SelectedTerminator {
        SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
            instruction: self.instruction(
                id,
                SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual,
                self.keys.conditional_branch,
                &[],
            ),
            when_not_less,
            when_less,
        }
    }

    pub(super) fn branch_u64_less_than(
        &self,
        id: u32,
        when_less: selected_instructions::SelectedSuccessor,
        when_not_less: selected_instructions::SelectedSuccessor,
    ) -> SelectedTerminator {
        SelectedTerminator::ConditionalBranchU64LessThan {
            instruction: self.instruction(
                id,
                SelectedInstructionKind::ConditionalBranchU64LessThan,
                self.keys.conditional_branch,
                &[],
            ),
            when_less,
            when_not_less,
        }
    }

    pub(super) fn branch_u64_greater_or_equal(
        &self,
        id: u32,
        when_not_less: selected_instructions::SelectedSuccessor,
        when_less: selected_instructions::SelectedSuccessor,
    ) -> SelectedTerminator {
        SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
            instruction: self.instruction(
                id,
                SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual,
                self.keys.conditional_branch,
                &[],
            ),
            when_not_less,
            when_less,
        }
    }

    pub(super) fn branch_u64_less_or_equal(
        &self,
        id: u32,
        when_less_or_equal: selected_instructions::SelectedSuccessor,
        when_greater: selected_instructions::SelectedSuccessor,
    ) -> SelectedTerminator {
        SelectedTerminator::ConditionalBranchU64LessOrEqual {
            instruction: self.instruction(
                id,
                SelectedInstructionKind::ConditionalBranchU64LessOrEqual,
                self.keys.conditional_branch,
                &[],
            ),
            when_less_or_equal,
            when_greater,
        }
    }

    pub(super) fn return_unit(&self, id: u32, edge: u64) -> SelectedTerminator {
        return_unit_terminator(id, self.keys.return_unit, edge)
    }

    pub(super) fn return_scalar(&self, id: u32, register: u32, edge: u64) -> SelectedTerminator {
        return_terminator(
            self.instruction(
                id,
                SelectedInstructionKind::ReturnScalar,
                self.keys.return_i64,
                &[register],
            ),
            edge,
        )
    }

    pub(super) fn full_return_scalar(
        &self,
        id: u32,
        register: u32,
        edge: u64,
    ) -> SelectedTerminator {
        return_terminator(
            self.full_instruction(
                id,
                SelectedInstructionKind::ReturnScalar,
                self.keys.return_i64,
                &[register],
            ),
            edge,
        )
    }

    pub(super) fn gpr_register(
        &self,
        id: u32,
        scalar_type: ScalarType,
        origin: VirtualRegisterOrigin,
    ) -> VirtualRegister {
        plain_virtual_register(VirtualRegisterId(id), self.gpr_class, scalar_type, origin)
    }

    pub(super) fn u64_register(&self, id: u32, origin: VirtualRegisterOrigin) -> VirtualRegister {
        self.gpr_register(id, unsigned_u64(), origin)
    }

    pub(super) fn i64_register(&self, id: u32, origin: VirtualRegisterOrigin) -> VirtualRegister {
        self.gpr_register(id, signed_i64(), origin)
    }

    pub(super) fn vector_register(
        &self,
        id: u32,
        origin: VirtualRegisterOrigin,
    ) -> VirtualRegister {
        plain_virtual_register(
            VirtualRegisterId(id),
            self.vector_register_class(),
            super::packed_vector_scalar_type(),
            origin,
        )
    }

    pub(super) fn u64_registers(
        &self,
        entries: &[(u32, VirtualRegisterOrigin)],
    ) -> Vec<VirtualRegister> {
        entries
            .iter()
            .map(|&(id, origin)| self.u64_register(id, origin))
            .collect()
    }

    pub(super) fn i64_registers(
        &self,
        entries: &[(u32, VirtualRegisterOrigin)],
    ) -> Vec<VirtualRegister> {
        entries
            .iter()
            .map(|&(id, origin)| self.i64_register(id, origin))
            .collect()
    }

    pub(super) fn function(
        &self,
        virtual_registers: Vec<VirtualRegister>,
        blocks: Vec<SelectedBlock>,
    ) -> SelectedFunction {
        self.function_for_machine(1, virtual_registers, blocks)
    }

    pub(super) fn function_for_machine(
        &self,
        machine: u64,
        virtual_registers: Vec<VirtualRegister>,
        blocks: Vec<SelectedBlock>,
    ) -> SelectedFunction {
        SelectedFunction {
            contracts: std::sync::Arc::new(empty_contracts(
                semantic_vocabulary::MachineId::new(machine).unwrap(),
                virtual_registers,
            )),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(blocks),
        }
    }

    pub(super) fn function_with_slots(
        &self,
        local_storage_slots: Vec<selected_instructions::SelectedLocalStorageSlot>,
        memory_accesses: Vec<selected_instructions::SelectedMemoryAccess>,
        virtual_registers: Vec<VirtualRegister>,
        blocks: Vec<SelectedBlock>,
    ) -> SelectedFunction {
        SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                local_storage_slots,
                memory_accesses,
                ..empty_contracts(
                    semantic_vocabulary::MachineId::new(1).unwrap(),
                    virtual_registers,
                )
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(blocks),
        }
    }

    pub(super) fn run_if_convert_and_cleanup(&self, function: &mut SelectedFunction) -> bool {
        let changed = super::if_convert::if_convert_diamonds(
            function,
            &self.environment,
            &self.keys,
            self.gpr_class,
        );
        if changed {
            super::prune_dead_metadata(function);
            crate::selected_rewrites::cfg_cleanup::thread_trivial_jump_blocks(function);
            crate::selected_rewrites::cfg_cleanup::merge_single_predecessor_blocks(function);
            let slot_sizes: super::SlotMap<usize> = function
                .local_storage_slots
                .iter()
                .map(|slot| (slot.id, slot.byte_size as usize))
                .collect();
            let multi_def = super::collect_multi_def_vregs(function);
            let slot_analysis =
                super::analyze_non_escaping_slots(function, &slot_sizes, &multi_def);
            super::dce_and_copy_prop(
                function,
                &slot_sizes,
                &slot_analysis.non_escaping_slots,
                &slot_analysis.structural_edge_read_slots,
                |register| multi_def.contains(&register),
                |_| false,
            );
            super::reconcile_memory_accesses_with(function, |_| None, |_| false);
            super::prune_dead_metadata(function);
        }
        changed
    }
}
