// Unit tests for jump contraction, branch fusion, fallthrough block ordering,
// fixed-view forwarding, leaf return tail-duplication, and rotate/madd fusion.

use std::sync::Arc;

use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
use operation_operands::values::ValueBinding;
use register_environment::{
    ValidatedTargetRegisterEnvironment, baseline_target_register_environment,
};
use register_model::{
    PreparedRegisterConstraintCatalog, RegisterClassId, RegisterConstraintKey,
    RegisterOperandAccess, RegisterUnitId, RegisterViewId, ValidatedPhysicalRegisterModel,
};
use selected_instructions::{
    LocalStorageSlotId, SelectedBlock, SelectedBlockId, SelectedBlockOrigin,
    SelectedBoundarySettlement, SelectedBoundarySettlementPayload, SelectedConstraintKeys,
    SelectedFunction, SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
    SelectedInstructionKind as Kind, SelectedInstructionProvenance,
    SelectedInstructionProvenanceData, SelectedInvariantScratch, SelectedLocalStorageSlot,
    SelectedNormalizedForeignCall, SelectedOperand, SelectedSuccessor, SelectedSuccessorRole,
    SelectedTerminator, SelectedValueBinding, SelectedValueTransport, VirtualRegister,
    VirtualRegisterId, VirtualRegisterOrigin, verify_selected_function_invariants_with_scratch,
};
use semantic_vocabulary::{
    BlockId, BoundaryMachineId, EdgeId, IntegerSign, IntegerType, IntegerValue, MachineId,
    ObligationId, OperationId, PlaceId, ScalarType, ValueId,
};
use target::{ForeignLocatorCandidate, NativeTarget, TargetProfile};

struct JumpTestFixture {
    environment: ValidatedTargetRegisterEnvironment,
    keys: SelectedConstraintKeys,
    gpr_class: RegisterClassId,
}

impl JumpTestFixture {
    fn for_target(target: NativeTarget) -> Self {
        let environment = baseline_target_register_environment(target)
            .expect("baseline target register environment");
        let keys = environment.selected_keys();
        let gpr_class = crate::instruction_selection::selection::constraints::row(
            environment.constraints(),
            keys.copy_i64,
        )
        .expect("copy_i64 constraint row")
        .operands[0]
            .class;
        Self {
            environment,
            keys,
            gpr_class,
        }
    }

    fn macos_arm64() -> Self {
        Self::for_target(NativeTarget::macos_arm64())
    }

    fn linux_arm64() -> Self {
        Self::for_target(NativeTarget::linux_arm64())
    }

    fn linux_x64() -> Self {
        Self::for_target(NativeTarget::linux_x64())
    }

    fn host() -> Self {
        Self::for_target(NativeTarget::host())
    }

    fn catalog(&self) -> &PreparedRegisterConstraintCatalog {
        self.environment.constraints()
    }

    fn physical(&self) -> &ValidatedPhysicalRegisterModel {
        self.environment.physical()
    }

    fn contract(
        &self,
        function: &mut SelectedFunction,
    ) -> Result<(), crate::instruction_selection::SelectedInstructionError> {
        super::contract(function, &self.keys, self.catalog(), None, None)
    }

    fn instruction(
        &self,
        instruction_id: u32,
        kind: Kind,
        key: RegisterConstraintKey,
        register_ids: &[u32],
    ) -> SelectedInstruction {
        self.instruction_with_provenance(
            instruction_id,
            kind,
            key,
            register_ids,
            SelectedInstructionProvenance::default(),
        )
    }

    fn instruction_with_provenance(
        &self,
        instruction_id: u32,
        kind: Kind,
        key: RegisterConstraintKey,
        register_ids: &[u32],
        provenance: SelectedInstructionProvenance,
    ) -> SelectedInstruction {
        let virtual_registers: Vec<_> = register_ids
            .iter()
            .copied()
            .map(VirtualRegisterId)
            .collect();
        crate::instruction_selection::selection::constraints::instruction(
            SelectedInstructionId(instruction_id),
            kind,
            key,
            &virtual_registers,
            provenance,
            self.catalog(),
        )
        .expect("test instruction must satisfy target constraint row")
    }

    fn copy_i64(&self, instruction_id: u32, source: u32, destination: u32) -> SelectedInstruction {
        self.instruction(
            instruction_id,
            Kind::CopyI64,
            self.keys.copy_i64,
            &[source, destination],
        )
    }

    fn materialize_u64(
        &self,
        instruction_id: u32,
        value: u128,
        destination: u32,
    ) -> SelectedInstruction {
        let kind = Kind::MaterializeI64 {
            value: selected_instructions::SelectedInt64Immediate::from_integer_value(
                IntegerValue::Unsigned(value),
            )
            .expect("selected immediate fits 64 bits"),
        };
        self.instruction(
            instruction_id,
            kind,
            self.keys.materialize_i64,
            &[destination],
        )
    }

    fn compare_zero(&self, instruction_id: u32, register_id: u32) -> SelectedInstruction {
        self.instruction(
            instruction_id,
            Kind::CompareI64Zero,
            self.keys.compare_i64_zero,
            &[register_id],
        )
    }

    fn compare_immediate(
        &self,
        instruction_id: u32,
        register_id: u32,
        immediate: u128,
    ) -> SelectedInstruction {
        let kind = Kind::CompareI64Immediate {
            immediate: selected_instructions::SelectedInt64Immediate::from_integer_value(
                IntegerValue::Unsigned(immediate),
            )
            .expect("selected immediate fits 64 bits"),
        };
        self.instruction(
            instruction_id,
            kind,
            self.keys.compare_i64_immediate,
            &[register_id],
        )
    }

    fn jump_terminator(
        &self,
        instruction_id: u32,
        successor: SelectedSuccessor,
    ) -> SelectedTerminator {
        SelectedTerminator::Jump {
            instruction: self.instruction(instruction_id, Kind::Jump, self.keys.jump, &[]),
            successor,
        }
    }

    fn plain_return_unit(&self, instruction_id: u32) -> SelectedInstruction {
        SelectedInstruction {
            id: SelectedInstructionId(instruction_id),
            kind: Kind::ReturnUnit,
            constraint: self.keys.return_unit,
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        }
    }

    fn plain_return_unit_block(
        &self,
        block_id: u32,
        source_block_id: u64,
        instruction_id: u32,
        edge_id: u64,
    ) -> SelectedBlock {
        source_block(
            block_id,
            source_block_id,
            Vec::new(),
            return_terminator(self.plain_return_unit(instruction_id), edge_id),
        )
    }

    fn row_return_unit_block(
        &self,
        block_id: u32,
        source_block_id: u64,
        instruction_id: u32,
        edge_id: u64,
    ) -> SelectedBlock {
        let instruction =
            self.instruction(instruction_id, Kind::ReturnUnit, self.keys.return_unit, &[]);
        source_block(
            block_id,
            source_block_id,
            Vec::new(),
            return_terminator(instruction, edge_id),
        )
    }

    fn return_scalar_terminator(
        &self,
        instruction_id: u32,
        register_id: u32,
        edge_id: u64,
    ) -> SelectedTerminator {
        let instruction = self.instruction(
            instruction_id,
            Kind::ReturnScalar,
            self.keys.return_i64,
            &[register_id],
        );
        return_terminator(instruction, edge_id)
    }

    fn branch_zero_terminator(
        &self,
        instruction_id: u32,
        when_zero: SelectedSuccessor,
        when_nonzero: SelectedSuccessor,
    ) -> SelectedTerminator {
        SelectedTerminator::ConditionalBranchZero {
            instruction: self.instruction(
                instruction_id,
                Kind::ConditionalBranchZero,
                self.keys.conditional_branch,
                &[],
            ),
            when_zero,
            when_nonzero,
        }
    }

    fn branch_nonzero_terminator(
        &self,
        instruction_id: u32,
        when_nonzero: SelectedSuccessor,
        when_zero: SelectedSuccessor,
    ) -> SelectedTerminator {
        SelectedTerminator::ConditionalBranch {
            instruction: self.instruction(
                instruction_id,
                Kind::ConditionalBranchNonZero,
                self.keys.conditional_branch,
                &[],
            ),
            when_nonzero,
            when_zero,
        }
    }

    fn register(
        &self,
        register_id: u32,
        scalar_type: ScalarType,
        origin: VirtualRegisterOrigin,
    ) -> VirtualRegister {
        VirtualRegister {
            id: VirtualRegisterId(register_id),
            scalar_type,
            class: self.gpr_class,
            origin,
            definition_site: None,
            entry_fixed_view: None,
        }
    }

    fn entry_register(
        &self,
        register_id: u32,
        scalar_type: ScalarType,
        parameter_index: u32,
        source_value: u64,
        entry_fixed_view: Option<RegisterViewId>,
    ) -> VirtualRegister {
        VirtualRegister {
            entry_fixed_view,
            ..self.register(
                register_id,
                scalar_type,
                entry_origin(parameter_index, source_value),
            )
        }
    }

    fn u64_register(&self, register_id: u32, origin: VirtualRegisterOrigin) -> VirtualRegister {
        self.register(register_id, unsigned_u64(), origin)
    }

    fn u64_registers(&self, entries: &[(u32, VirtualRegisterOrigin)]) -> Vec<VirtualRegister> {
        entries
            .iter()
            .map(|&(register_id, origin)| self.u64_register(register_id, origin))
            .collect()
    }

    fn plain_operand(
        &self,
        operand: u16,
        register_id: u32,
        access: RegisterOperandAccess,
    ) -> SelectedOperand {
        SelectedOperand {
            operand,
            virtual_register: VirtualRegisterId(register_id),
            class: self.gpr_class,
            access,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        }
    }
}

fn unsigned_u64() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 scalar type"))
}

fn unsigned_u32() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).expect("u32 scalar type"))
}

fn signed_i64() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).expect("i64 scalar type"))
}

fn entry_origin(parameter_index: u32, source_value: u64) -> VirtualRegisterOrigin {
    VirtualRegisterOrigin::EntryParameter {
        source_value: ValueId::new(source_value).expect("nonzero source value"),
        parameter_index: parameter_index as usize,
    }
}

fn result_origin(instruction_id: u32, source_value: u64) -> VirtualRegisterOrigin {
    VirtualRegisterOrigin::InstructionResult {
        instruction: SelectedInstructionId(instruction_id),
        source_value: ValueId::new(source_value).expect("nonzero source value"),
    }
}

fn scratch_origin(instruction_id: u32, operand: u16) -> VirtualRegisterOrigin {
    VirtualRegisterOrigin::InstructionScratch {
        instruction: SelectedInstructionId(instruction_id),
        operand,
    }
}

fn block_parameter_origin(
    block_id: u32,
    parameter_index: u32,
    source_value: u64,
) -> VirtualRegisterOrigin {
    VirtualRegisterOrigin::BlockParameter {
        source_value: ValueId::new(source_value).expect("nonzero source value"),
        block: SelectedBlockId(block_id),
        parameter_index: parameter_index as usize,
    }
}

fn edge_work(edge: EdgeId, units: u64) -> WorkSettlement {
    WorkSettlement {
        site: PsiProvenance::Edge(edge),
        units,
    }
}

fn operation_work(operation: OperationId, units: u64) -> WorkSettlement {
    WorkSettlement {
        site: PsiProvenance::Operation(operation),
        units,
    }
}

fn register_binding(
    argument_register: u32,
    argument_value: u64,
    parameter_register: u32,
    parameter_value: u64,
    scalar_type: ScalarType,
) -> SelectedValueBinding {
    SelectedValueBinding {
        semantic: ValueBinding {
            parameter: ValueId::new(parameter_value).expect("nonzero parameter value"),
            argument: ValueId::new(argument_value).expect("nonzero argument value"),
            scalar_type,
        },
        transport: SelectedValueTransport::Registers {
            argument: VirtualRegisterId(argument_register),
            parameter: VirtualRegisterId(parameter_register),
        },
    }
}

fn successor_with_role(
    role: SelectedSuccessorRole,
    block_id: u32,
    source_target: u64,
    edge_id: Option<u64>,
    bindings: Vec<SelectedValueBinding>,
    with_unit_work: bool,
) -> SelectedSuccessor {
    let psi_edge = edge_id.map(|raw_edge| EdgeId::new(raw_edge).expect("nonzero edge id"));
    let work = if with_unit_work {
        psi_edge
            .map(|edge| edge_work(edge, 1))
            .into_iter()
            .collect()
    } else {
        Vec::new()
    };
    SelectedSuccessor {
        role,
        psi_edge,
        block: SelectedBlockId(block_id),
        source_target: BlockId::new(source_target).expect("nonzero source block"),
        bindings,
        structural_bindings: Vec::new(),
        structural_case: None,
        work,
    }
}

fn semantic_edge(block_id: u32, source_target: u64, edge_id: u64) -> SelectedSuccessor {
    successor_with_role(
        SelectedSuccessorRole::Semantic,
        block_id,
        source_target,
        Some(edge_id),
        Vec::new(),
        false,
    )
}

fn unedged_semantic(block_id: u32, source_target: u64) -> SelectedSuccessor {
    successor_with_role(
        SelectedSuccessorRole::Semantic,
        block_id,
        source_target,
        None,
        Vec::new(),
        false,
    )
}

fn semantic_successor(
    block_id: u32,
    source_target: u64,
    edge_id: Option<u64>,
    bindings: Vec<SelectedValueBinding>,
) -> SelectedSuccessor {
    successor_with_role(
        SelectedSuccessorRole::Semantic,
        block_id,
        source_target,
        edge_id,
        bindings,
        false,
    )
}

fn work_edge(block_id: u32, source_target: u64, edge_id: u64) -> SelectedSuccessor {
    work_successor(block_id, source_target, edge_id, Vec::new())
}

fn work_successor(
    block_id: u32,
    source_target: u64,
    edge_id: u64,
    bindings: Vec<SelectedValueBinding>,
) -> SelectedSuccessor {
    successor_with_role(
        SelectedSuccessorRole::Semantic,
        block_id,
        source_target,
        Some(edge_id),
        bindings,
        true,
    )
}

fn continuation_successor(
    block_id: u32,
    source_target: u64,
    edge_id: Option<u64>,
    bindings: Vec<SelectedValueBinding>,
    with_unit_work: bool,
) -> SelectedSuccessor {
    successor_with_role(
        SelectedSuccessorRole::EdgeTransferContinuation,
        block_id,
        source_target,
        edge_id,
        bindings,
        with_unit_work,
    )
}

fn source_block(
    block_id: u32,
    source_block_id: u64,
    instructions: Vec<SelectedInstruction>,
    terminator: SelectedTerminator,
) -> SelectedBlock {
    SelectedBlock {
        id: SelectedBlockId(block_id),
        origin: SelectedBlockOrigin::Source(
            BlockId::new(source_block_id).expect("nonzero source block"),
        ),
        instructions,
        terminator,
    }
}

fn edge_transfer_block(
    block_id: u32,
    edge_id: u64,
    target_block_id: u64,
    instructions: Vec<SelectedInstruction>,
    terminator: SelectedTerminator,
) -> SelectedBlock {
    SelectedBlock {
        id: SelectedBlockId(block_id),
        origin: SelectedBlockOrigin::EdgeTransfer {
            edge: EdgeId::new(edge_id).expect("nonzero edge id"),
            target: BlockId::new(target_block_id).expect("nonzero target block"),
        },
        instructions,
        terminator,
    }
}

fn return_terminator(instruction: SelectedInstruction, edge_id: u64) -> SelectedTerminator {
    SelectedTerminator::Return {
        instruction,
        psi_return_edge: EdgeId::new(edge_id).expect("nonzero return edge"),
    }
}

fn function_contracts(
    machine_id: u64,
    virtual_registers: Vec<VirtualRegister>,
) -> SelectedFunctionContracts {
    SelectedFunctionContracts {
        payloads: Default::default(),
        machine: MachineId::new(machine_id).expect("nonzero machine id"),
        attachment: None,
        provenance: Default::default(),
        structural: None,
        structural_block_parameters: Vec::new(),
        local_storage_slots: Vec::new(),
        outgoing_arguments: Vec::new(),
        calls: Vec::new(),
        normalized_foreign_calls: Vec::new(),
        memory_accesses: Vec::new(),
        boundary_settlements: Vec::new(),
        virtual_registers,
    }
}

fn build_function(
    virtual_registers: Vec<VirtualRegister>,
    blocks: Vec<SelectedBlock>,
) -> SelectedFunction {
    build_function_with_contracts(function_contracts(1, virtual_registers), blocks)
}

fn build_function_with_contracts(
    contracts: SelectedFunctionContracts,
    blocks: Vec<SelectedBlock>,
) -> SelectedFunction {
    SelectedFunction {
        contracts: Arc::new(contracts),
        entry_block: SelectedBlockId(0),
        blocks: blocks.into(),
    }
}

#[test]
fn contracts_single_predecessor_jump_chain_preserving_work_and_edges() {
    let fixture = JumpTestFixture::macos_arm64();
    let mut function = build_function(
        Vec::new(),
        vec![
            source_block(
                0,
                1,
                Vec::new(),
                fixture.jump_terminator(0, work_edge(1, 2, 10)),
            ),
            source_block(
                1,
                2,
                Vec::new(),
                fixture.jump_terminator(1, work_edge(2, 3, 11)),
            ),
            fixture.plain_return_unit_block(2, 3, 2, 12),
        ],
    );

    fixture
        .contract(&mut function)
        .expect("contraction succeeds");

    assert_eq!(function.blocks.len(), 1);
    assert!(function.ids_are_positions());
    let SelectedTerminator::Return { instruction, .. } = &function.blocks[0].terminator else {
        panic!("expected contracted Return terminator");
    };
    assert_eq!(
        instruction.provenance.edges_slice(),
        vec![EdgeId::new(10).unwrap(), EdgeId::new(11).unwrap()]
    );
    assert_eq!(instruction.provenance.work_slice().len(), 2);
    assert!(instruction.provenance.work_settles_only_claimed_sites());
}

#[test]
fn threads_short_circuit_boolean_join_and_fuses_trailing_materialized_branch() {
    let fixture = JumpTestFixture::macos_arm64();
    let virtual_registers = vec![
        fixture.register(
            0,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            entry_origin(0, 1),
        ),
        fixture.register(
            1,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            scratch_origin(2, 0),
        ),
        fixture.register(
            2,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            result_origin(3, 2),
        ),
        fixture.register(
            3,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            result_origin(6, 3),
        ),
        fixture.register(
            4,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            block_parameter_origin(3, 0, 4),
        ),
    ];
    let edge_transfer_to_join = continuation_successor(
        3,
        4,
        Some(12),
        vec![register_binding(
            2,
            2,
            4,
            4,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        )],
        true,
    );
    let second_arm_to_join = work_successor(
        3,
        4,
        13,
        vec![register_binding(
            3,
            3,
            4,
            4,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        )],
    );

    let mut function = build_function(
        virtual_registers,
        vec![
            source_block(
                0,
                1,
                vec![fixture.compare_immediate(0, 0, 32)],
                fixture.branch_zero_terminator(1, work_edge(1, 4, 10), work_edge(2, 2, 11)),
            ),
            edge_transfer_block(
                1,
                10,
                4,
                vec![fixture.materialize_u64(2, 1, 1), fixture.copy_i64(3, 1, 2)],
                fixture.jump_terminator(4, edge_transfer_to_join),
            ),
            source_block(
                2,
                2,
                vec![
                    fixture.compare_immediate(5, 0, 13),
                    fixture.instruction(
                        6,
                        Kind::MaterializeBooleanEqual,
                        fixture.keys.materialize_boolean,
                        &[3],
                    ),
                ],
                fixture.jump_terminator(7, second_arm_to_join),
            ),
            source_block(
                3,
                4,
                vec![fixture.compare_zero(8, 4)],
                fixture.branch_nonzero_terminator(9, work_edge(4, 5, 14), work_edge(5, 6, 15)),
            ),
            fixture.plain_return_unit_block(4, 5, 10, 16),
            fixture.plain_return_unit_block(5, 6, 11, 17),
        ],
    );

    fixture
        .contract(&mut function)
        .expect("contraction succeeds");

    // E1 and J are eliminated; fallthrough ordering places arm1 (0) -> arm2 (1) -> F (2), then T (3).
    assert_eq!(function.blocks.len(), 4);
    assert!(function.ids_are_positions());
    let SelectedTerminator::ConditionalBranchZero {
        instruction: first_arm_terminator,
        when_zero: first_arm_taken,
        when_nonzero: first_arm_fallthrough,
    } = &function.blocks[0].terminator
    else {
        panic!("expected arm1 ConditionalBranchZero");
    };
    assert_eq!(first_arm_taken.block, SelectedBlockId(3));
    assert_eq!(first_arm_fallthrough.block, SelectedBlockId(1));
    assert!(first_arm_terminator.provenance.work_slice().is_empty());
    assert_eq!(first_arm_taken.work.len(), 3);

    // arm2 fused away MaterializeBooleanEqual + CopyI64 + CompareI64Zero into ConditionalBranchZero.
    assert_eq!(function.blocks[1].instructions.len(), 1);
    assert!(matches!(
            function.blocks[1].instructions[0].kind,
            Kind::CompareI64Immediate {
    immediate
            } if immediate.into_integer_value() == IntegerValue::Unsigned(13)
        ));
    let SelectedTerminator::ConditionalBranchZero {
        when_zero: second_arm_taken,
        when_nonzero: second_arm_fallthrough,
        ..
    } = &function.blocks[1].terminator
    else {
        panic!(
            "expected fused arm2 ConditionalBranchZero, got {:?}",
            function.blocks[1].terminator
        );
    };
    assert_eq!(second_arm_taken.block, SelectedBlockId(3));
    assert_eq!(second_arm_fallthrough.block, SelectedBlockId(2));
    assert_eq!(function.virtual_registers.len(), 1);
}

#[test]
fn preserves_fallthrough_polarity_and_live_boolean_uses_when_fusing() {
    let fixture = JumpTestFixture::macos_arm64();

    // Case 1 (positive): `x <= 5` with `ConditionalBranchZero` (fallthrough = T)
    // must bump immediate to `6` and invert to `ConditionalBranchU64GreaterOrEqual`
    // so `T` stays in the fallthrough slot (`when_less`).
    let mut function = build_function(
        vec![
            fixture.register(
                0,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                entry_origin(0, 1),
            ),
            fixture.register(
                1,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                result_origin(1, 2),
            ),
        ],
        vec![
            source_block(
                0,
                1,
                vec![
                    fixture.compare_immediate(0, 0, 5),
                    fixture.instruction(
                        1,
                        Kind::MaterializeBooleanU64LessOrEqual,
                        fixture.keys.materialize_boolean,
                        &[1],
                    ),
                    fixture.compare_zero(2, 1),
                ],
                fixture.branch_zero_terminator(3, work_edge(2, 3, 10), work_edge(1, 2, 11)),
            ),
            fixture.plain_return_unit_block(1, 2, 4, 12),
            fixture.plain_return_unit_block(2, 3, 5, 13),
        ],
    );

    fixture
        .contract(&mut function)
        .expect("contraction succeeds");
    assert!(function.ids_are_positions());
    assert_eq!(function.blocks[0].instructions.len(), 1);
    assert!(matches!(
            function.blocks[0].instructions[0].kind,
            Kind::CompareI64Immediate {
    immediate
            } if immediate.into_integer_value() == IntegerValue::Unsigned(6)
        ));
    let SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
        when_not_less: taken_false,
        when_less: fallthrough_true,
        ..
    } = &function.blocks[0].terminator
    else {
        panic!(
            "expected inverted ConditionalBranchU64GreaterOrEqual preserving fallthrough, got {:?}",
            function.blocks[0].terminator
        );
    };
    assert_eq!(taken_false.block, SelectedBlockId(2));
    assert_eq!(fallthrough_true.block, SelectedBlockId(1));

    // Case 2 (negative): when the materialized boolean `v1` has a live edge use,
    // `MaterializeBooleanEqual` must be preserved while only `CompareI64Zero` is removed.
    let mut live_function = build_function(
        vec![
            fixture.register(
                0,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                entry_origin(0, 1),
            ),
            fixture.register(
                1,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                result_origin(1, 2),
            ),
            fixture.register(
                2,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                block_parameter_origin(1, 0, 3),
            ),
        ],
        vec![
            source_block(
                0,
                1,
                vec![
                    fixture.compare_immediate(0, 0, 7),
                    fixture.instruction(
                        1,
                        Kind::MaterializeBooleanEqual,
                        fixture.keys.materialize_boolean,
                        &[1],
                    ),
                    fixture.compare_zero(2, 1),
                ],
                fixture.branch_nonzero_terminator(
                    3,
                    work_successor(
                        1,
                        2,
                        20,
                        vec![register_binding(
                            1,
                            2,
                            2,
                            3,
                            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                        )],
                    ),
                    work_edge(2, 3, 21),
                ),
            ),
            fixture.plain_return_unit_block(1, 2, 4, 22),
            fixture.plain_return_unit_block(2, 3, 5, 23),
        ],
    );

    fixture
        .contract(&mut live_function)
        .expect("contraction succeeds");
    assert!(live_function.ids_are_positions());
    assert_eq!(live_function.blocks[0].instructions.len(), 2);
    assert_eq!(
        live_function.blocks[0].instructions[1].kind,
        Kind::MaterializeBooleanEqual
    );
    assert!(matches!(
        live_function.blocks[0].terminator,
        SelectedTerminator::ConditionalBranchZero { .. }
    ));
}

#[test]
fn orders_edge_transfer_immediately_after_unconditional_jump_predecessor() {
    let fixture = JumpTestFixture::macos_arm64();

    // Entry (0) branches to Taken (1) or falls through to Fall (2).
    // Taken (1) unconditionally jumps to EdgeTransfer (4) -> Join (3).
    // Fall (2) unconditionally jumps to EdgeTransfer (5) -> Join (3).
    let mut function = build_function(
        Vec::new(),
        vec![
            source_block(
                0,
                1,
                Vec::new(),
                fixture.branch_nonzero_terminator(0, work_edge(1, 2, 10), work_edge(2, 3, 11)),
            ),
            source_block(
                1,
                2,
                Vec::new(),
                fixture.jump_terminator(1, work_edge(4, 4, 12)),
            ),
            source_block(
                2,
                3,
                Vec::new(),
                fixture.jump_terminator(2, work_edge(5, 4, 13)),
            ),
            fixture.plain_return_unit_block(3, 4, 3, 16),
            edge_transfer_block(
                4,
                14,
                4,
                Vec::new(),
                fixture
                    .jump_terminator(4, continuation_successor(3, 4, Some(14), Vec::new(), true)),
            ),
            edge_transfer_block(
                5,
                15,
                4,
                Vec::new(),
                fixture
                    .jump_terminator(5, continuation_successor(3, 4, Some(15), Vec::new(), true)),
            ),
        ],
    );

    assert!(super::order_blocks_for_fallthrough(
        &mut function,
        &mut super::FallthroughOrderScratch::default()
    ));
    selected_instructions::compaction::renumber_function(&mut function);
    assert!(function.ids_are_positions());
    // Expected order: Entry(0) -> Fall(1) -> E5(2) -> Join(3), then Taken(4) -> E4(5).
    assert_eq!(function.blocks.len(), 6);
    assert!(matches!(
        function.blocks[0].terminator,
        SelectedTerminator::ConditionalBranch {
            ref when_nonzero,
            ref when_zero,
            ..
        } if when_zero.block == SelectedBlockId(1) && when_nonzero.block == SelectedBlockId(4)
    ));
    assert!(matches!(
        function.blocks[1].terminator,
        SelectedTerminator::Jump { ref successor, .. } if successor.block == SelectedBlockId(2)
    ));
    assert!(matches!(
        function.blocks[2].origin,
        SelectedBlockOrigin::EdgeTransfer { .. }
    ));
    assert!(matches!(
        function.blocks[2].terminator,
        SelectedTerminator::Jump { ref successor, .. } if successor.block == SelectedBlockId(3)
    ));
    assert!(matches!(
        function.blocks[3].terminator,
        SelectedTerminator::Return { .. }
    ));
    assert!(matches!(
        function.blocks[4].terminator,
        SelectedTerminator::Jump { ref successor, .. } if successor.block == SelectedBlockId(5)
    ));
    assert!(matches!(
        function.blocks[5].origin,
        SelectedBlockOrigin::EdgeTransfer { .. }
    ));
    assert!(matches!(
        function.blocks[5].terminator,
        SelectedTerminator::Jump { ref successor, .. } if successor.block == SelectedBlockId(3)
    ));
}

#[test]
fn forwards_entry_fixed_view_into_matching_first_call_and_respects_clobbers() {
    let fixture = JumpTestFixture::macos_arm64();
    let fixed_first_view = RegisterViewId(0);
    let fixed_second_view = RegisterViewId(1);

    let build_case = |target_view: RegisterViewId, add_post_use: bool| {
        let mut consumer = fixture.copy_i64(2, 2, 3);
        consumer.operands[0].fixed_view = Some(target_view);
        consumer
            .clobbers
            .push(fixture.physical().model().units[0].id);

        let mut instructions = vec![
            fixture.copy_i64(0, 0, 1),
            fixture.copy_i64(1, 1, 2),
            consumer,
        ];
        let mut virtual_registers = vec![
            fixture.entry_register(0, unsigned_u64(), 0, 1, Some(fixed_first_view)),
            fixture.u64_register(1, result_origin(0, 1)),
            fixture.u64_register(2, result_origin(1, 1)),
            fixture.u64_register(3, result_origin(2, 2)),
        ];
        let return_id = if add_post_use {
            instructions.push(fixture.copy_i64(3, 1, 4));
            virtual_registers.push(fixture.u64_register(4, result_origin(3, 3)));
            4
        } else {
            3
        };
        let mut return_instruction = fixture.plain_return_unit(return_id);
        return_instruction
            .operands
            .push(fixture.plain_operand(0, 3, RegisterOperandAccess::Use));
        build_function(
            virtual_registers,
            vec![source_block(
                0,
                1,
                instructions,
                return_terminator(return_instruction, 10),
            )],
        )
    };

    // Positive case (with post-call use of saved register): rewrites argument copy to
    // read entry register directly while keeping entry save copy for the post-call use.
    let mut positive = build_case(fixed_first_view, true);
    super::forward_fixed_views(&mut positive, fixture.physical(), None, None);
    assert_eq!(positive.blocks[0].instructions.len(), 4);
    assert_eq!(
        positive.blocks[0].instructions[1].operands[0].virtual_register,
        VirtualRegisterId(0)
    );
    assert_eq!(
        positive.blocks[0].instructions[3].operands[0].virtual_register,
        VirtualRegisterId(1)
    );

    // Positive case (no post-call use): forwards AND drops the dead entry save copy.
    let mut wrapper = build_case(fixed_first_view, false);
    super::forward_fixed_views(&mut wrapper, fixture.physical(), None, None);
    assert!(wrapper.ids_are_positions());
    assert_eq!(wrapper.blocks[0].instructions.len(), 2);
    assert_eq!(
        wrapper.blocks[0].instructions[0].operands[0].virtual_register,
        VirtualRegisterId(0)
    );

    // Negative case: consumer requires a different fixed view (`fixed_second_view != fixed_first_view`).
    let mut mismatched = build_case(fixed_second_view, true);
    super::forward_fixed_views(&mut mismatched, fixture.physical(), None, None);
    assert_eq!(
        mismatched.blocks[0].instructions[1].operands[0].virtual_register,
        VirtualRegisterId(1)
    );
}

#[test]
fn forward_fixed_views_rewrites_post_call_result_copies_and_respects_unit_clobbers() {
    let fixture = JumpTestFixture::host();
    let physical_model = fixture.physical().model();
    let class_views = &physical_model
        .class(fixture.gpr_class)
        .expect("gpr class")
        .views;
    let first_view = class_views[0];
    let second_view = class_views[1];
    let first_unit = physical_model.view(first_view).expect("first view").units[0];
    let second_unit = physical_model.view(second_view).expect("second view").units[0];

    let build_case = |target_view: RegisterViewId,
                      intervening_clobber: Option<RegisterUnitId>,
                      add_post_use: bool| {
        let mut producer = fixture.copy_i64(1, 0, 1);
        producer.operands[1].fixed_view = Some(first_view);
        let save_copy = fixture.copy_i64(2, 1, 2);
        let mut middle = fixture.copy_i64(3, 0, 5);
        if let Some(unit) = intervening_clobber {
            middle.clobbers.push(unit);
        }
        let reload_copy = fixture.copy_i64(4, 2, 3);
        let mut consumer = fixture.copy_i64(5, 3, 4);
        consumer.operands[0].fixed_view = Some(target_view);
        consumer.clobbers.push(first_unit);

        let mut instructions = vec![producer, save_copy, middle, reload_copy, consumer];
        let mut virtual_registers = vec![
            fixture.entry_register(0, unsigned_u64(), 0, 1, Some(second_view)),
            fixture.u64_register(1, result_origin(1, 2)),
            fixture.u64_register(2, result_origin(2, 2)),
            fixture.u64_register(3, result_origin(4, 2)),
            fixture.u64_register(4, result_origin(5, 3)),
            fixture.u64_register(5, result_origin(3, 4)),
        ];
        let return_id = if add_post_use {
            instructions.push(fixture.copy_i64(6, 2, 6));
            virtual_registers.push(fixture.u64_register(6, result_origin(6, 5)));
            7
        } else {
            6
        };
        let mut return_instruction = fixture.plain_return_unit(return_id);
        return_instruction
            .operands
            .push(fixture.plain_operand(0, 4, RegisterOperandAccess::Use));
        let entry_jump = SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: Kind::Jump,
            constraint: fixture.keys.jump,
            operands: Default::default(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        build_function(
            virtual_registers,
            vec![
                source_block(
                    0,
                    1,
                    Vec::new(),
                    SelectedTerminator::Jump {
                        instruction: entry_jump,
                        successor: work_edge(1, 2, 1),
                    },
                ),
                source_block(
                    1,
                    2,
                    instructions,
                    return_terminator(return_instruction, 10),
                ),
            ],
        )
    };

    // Positive (non-overlapping clobber `second_unit` + post-call use of saved register).
    let mut keep_save = build_case(first_view, Some(second_unit), true);
    super::forward_fixed_views(&mut keep_save, fixture.physical(), None, None);
    assert_eq!(keep_save.blocks[1].instructions.len(), 6);
    assert_eq!(
        keep_save.blocks[1].instructions[3].operands[0].virtual_register,
        VirtualRegisterId(1)
    );
    assert_eq!(
        keep_save.blocks[1].instructions[5].operands[0].virtual_register,
        VirtualRegisterId(2)
    );

    // Positive (no post-call use of saved register): forwards AND drops the dead save copy.
    let mut drop_save = build_case(first_view, Some(second_unit), false);
    super::forward_fixed_views(&mut drop_save, fixture.physical(), None, None);
    assert!(drop_save.ids_are_positions());
    assert_eq!(drop_save.blocks[1].instructions.len(), 4);
    assert_eq!(
        drop_save.blocks[1].instructions[2].operands[0].virtual_register,
        VirtualRegisterId(1)
    );

    // Negative (intervening clobber overlaps `first_unit`): must NOT forward reload.
    let mut clobbered = build_case(first_view, Some(first_unit), true);
    super::forward_fixed_views(&mut clobbered, fixture.physical(), None, None);
    assert_eq!(
        clobbered.blocks[1].instructions[3].operands[0].virtual_register,
        VirtualRegisterId(2)
    );

    // Negative (consumer expects `second_view != first_view`): must NOT forward reload.
    let mut mismatched = build_case(second_view, None, true);
    super::forward_fixed_views(&mut mismatched, fixture.physical(), None, None);
    assert_eq!(
        mismatched.blocks[1].instructions[3].operands[0].virtual_register,
        VirtualRegisterId(2)
    );
}

#[test]
fn tail_duplicates_empty_return_in_leaf_function_and_skips_framed_function() {
    let fixture = JumpTestFixture::host();
    let signed_scalar = signed_i64();

    let build_case = |has_local_slot: bool| -> SelectedFunction {
        let virtual_registers = vec![
            fixture.register(0, signed_scalar, entry_origin(0, 1)),
            fixture.register(1, signed_scalar, result_origin(2, 2)),
            fixture.register(2, signed_scalar, result_origin(4, 3)),
            fixture.register(3, signed_scalar, block_parameter_origin(3, 0, 4)),
            fixture.register(4, signed_scalar, result_origin(6, 4)),
        ];
        let return_edge = EdgeId::new(30).unwrap();
        let return_instruction = SelectedInstruction {
            id: SelectedInstructionId(7),
            kind: Kind::ReturnScalar,
            constraint: fixture.keys.return_i64,
            operands: vec![fixture.plain_operand(0, 4, RegisterOperandAccess::Use)].into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::from_data(
                SelectedInstructionProvenanceData {
                    edges: vec![return_edge],
                    work: vec![edge_work(return_edge, 1)],
                    ..Default::default()
                },
            ),
        };
        let join_successor = |edge_id: u64, argument_value: u64, argument_register: u32| {
            work_successor(
                3,
                4,
                edge_id,
                vec![register_binding(
                    argument_register,
                    argument_value,
                    3,
                    4,
                    signed_scalar,
                )],
            )
        };
        let mut contracts = function_contracts(1, virtual_registers);
        if has_local_slot {
            let slot_id = LocalStorageSlotId::Structural {
                operation: OperationId::new(1).unwrap(),
                place: PlaceId::new(1).unwrap(),
            };
            contracts.local_storage_slots = vec![SelectedLocalStorageSlot {
                id: slot_id,
                byte_size: 16,
                alignment: 8,
                reason: selected_instructions::StackSlotReason::for_test_slot(slot_id),
            }];
        }
        build_function_with_contracts(
            contracts,
            vec![
                source_block(
                    0,
                    1,
                    vec![fixture.compare_zero(0, 0)],
                    fixture.branch_zero_terminator(
                        1,
                        semantic_edge(1, 2, 10),
                        semantic_edge(2, 3, 11),
                    ),
                ),
                source_block(
                    1,
                    2,
                    vec![fixture.materialize_u64(2, 1, 1)],
                    fixture.jump_terminator(3, join_successor(20, 2, 1)),
                ),
                source_block(
                    2,
                    3,
                    vec![fixture.materialize_u64(4, 0, 2)],
                    fixture.jump_terminator(5, join_successor(21, 3, 2)),
                ),
                source_block(
                    3,
                    4,
                    vec![fixture.copy_i64(6, 3, 4)],
                    SelectedTerminator::Return {
                        instruction: return_instruction,
                        psi_return_edge: return_edge,
                    },
                ),
            ],
        )
    };

    // Positive: frameless leaf function duplicates the shared `[CopyI64, ReturnScalar]`
    // block directly into both arms, eliminates the dead join block and its BlockParameter,
    // and preserves work provenance on every surviving return.
    let mut leaf = build_case(false);
    fixture
        .contract(&mut leaf)
        .expect("leaf contraction succeeds");
    assert!(leaf.ids_are_positions());
    assert_eq!(leaf.blocks.len(), 3);
    for arm in leaf.blocks.iter().skip(1) {
        let SelectedTerminator::Return { instruction, .. } = &arm.terminator else {
            panic!("expected arm to end directly in Return");
        };
        assert_eq!(instruction.kind, Kind::ReturnScalar);
        assert!(instruction.provenance.work_settles_only_claimed_sites());
        assert_eq!(instruction.provenance.work_slice().len(), 2);
    }

    // Negative: function with local storage keeps the shared return block so
    // epilogue code is not duplicated.
    let mut framed = build_case(true);
    fixture
        .contract(&mut framed)
        .expect("framed contraction succeeds");
    assert!(framed.ids_are_positions());
    assert_eq!(framed.blocks.len(), 4);
}

#[test]
fn fuse_compare_zero_branches_fuses_on_aarch64_and_skips_nonzero_or_x86_64() {
    let build_case = |target: NativeTarget,
                      compare_immediate: Option<u128>,
                      branch_on_zero: bool| {
        let fixture = JumpTestFixture::for_target(target);
        let (compare_kind, compare_key) = match compare_immediate {
            None => (Kind::CompareI64Zero, fixture.keys.compare_i64_zero),
            Some(immediate) => (
                Kind::CompareI64Immediate {
                    immediate: selected_instructions::SelectedInt64Immediate::from_integer_value(
                        IntegerValue::Unsigned(immediate),
                    )
                    .expect("selected immediate fits 64 bits"),
                },
                fixture.keys.compare_i64_immediate,
            ),
        };
        let compare_instruction = fixture.instruction_with_provenance(
            0,
            compare_kind,
            compare_key,
            &[0],
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                values: vec![ValueId::new(1).unwrap()],
                ..Default::default()
            }),
        );
        let first_successor = semantic_edge(1, 2, 10);
        let second_successor = semantic_edge(2, 3, 11);
        let terminator = if branch_on_zero {
            fixture.branch_zero_terminator(1, first_successor, second_successor)
        } else {
            fixture.branch_nonzero_terminator(1, first_successor, second_successor)
        };
        let function = build_function(
            fixture.u64_registers(&[(0, entry_origin(0, 1))]),
            vec![
                source_block(0, 1, vec![compare_instruction], terminator),
                fixture.row_return_unit_block(1, 2, 2, 12),
                fixture.row_return_unit_block(2, 3, 3, 13),
            ],
        );
        (function, fixture)
    };

    // Positive 1: AArch64 CompareI64Zero + ConditionalBranchZero -> BranchIfZeroI64 (cbz).
    let (mut branch_zero_fn, fixture) = build_case(NativeTarget::macos_arm64(), None, true);
    super::fuse_compare_zero_branches(&mut branch_zero_fn, &fixture.keys, fixture.catalog())
        .unwrap();
    assert!(branch_zero_fn.blocks[0].instructions.is_empty());
    let SelectedTerminator::ConditionalBranchZero { instruction, .. } =
        &branch_zero_fn.blocks[0].terminator
    else {
        panic!("expected ConditionalBranchZero");
    };
    assert_eq!(instruction.kind, Kind::BranchIfZeroI64);
    assert_eq!(instruction.operands.len(), 1);
    assert_eq!(
        instruction.operands[0].virtual_register,
        VirtualRegisterId(0)
    );
    let branch_zero_key = fixture.keys.branch_if_zero.unwrap();
    assert_eq!(instruction.constraint, branch_zero_key);
    let expected_row = super::row(fixture.catalog(), branch_zero_key).unwrap();
    assert_eq!(instruction.implicit_uses, expected_row.implicit_uses);
    assert_eq!(instruction.implicit_defs, expected_row.implicit_defs);
    assert_eq!(instruction.clobbers, expected_row.clobbers);

    // Positive 2: AArch64 CompareI64Immediate(0) + ConditionalBranchNonZero -> BranchIfNonZeroI64 (cbnz).
    let (mut branch_nonzero_fn, fixture) = build_case(NativeTarget::macos_arm64(), Some(0), false);
    super::fuse_compare_zero_branches(&mut branch_nonzero_fn, &fixture.keys, fixture.catalog())
        .unwrap();
    assert!(branch_nonzero_fn.blocks[0].instructions.is_empty());
    let SelectedTerminator::ConditionalBranch { instruction, .. } =
        &branch_nonzero_fn.blocks[0].terminator
    else {
        panic!("expected ConditionalBranch");
    };
    assert_eq!(instruction.kind, Kind::BranchIfNonZeroI64);
    assert_eq!(instruction.operands.len(), 1);

    // Negative 1: AArch64 CompareI64Immediate(5) must not fuse.
    let (mut nonzero_fn, fixture) = build_case(NativeTarget::macos_arm64(), Some(5), true);
    super::fuse_compare_zero_branches(&mut nonzero_fn, &fixture.keys, fixture.catalog()).unwrap();
    assert_eq!(nonzero_fn.blocks[0].instructions.len(), 1);
    assert_eq!(
        selected_instructions::terminator_instruction(&nonzero_fn.blocks[0].terminator).kind,
        Kind::ConditionalBranchZero
    );

    // Negative 2: x86-64 has no branch_if_zero key so CompareI64Zero stays untouched.
    let (mut x86_fn, fixture) = build_case(NativeTarget::linux_x64(), None, true);
    super::fuse_compare_zero_branches(&mut x86_fn, &fixture.keys, fixture.catalog()).unwrap();
    assert_eq!(x86_fn.blocks[0].instructions.len(), 1);
    assert_eq!(
        selected_instructions::terminator_instruction(&x86_fn.blocks[0].terminator).kind,
        Kind::ConditionalBranchZero
    );
}

#[test]
fn fuse_multiply_add_fuses_single_use_on_aarch64_and_skips_multi_use_or_x86_64() {
    let build_case = |target: NativeTarget, extra_product_use: bool| {
        let fixture = JumpTestFixture::for_target(target);
        let mut instructions = vec![
            fixture.instruction(
                0,
                Kind::WrappingMultiplyI64,
                fixture.keys.multiply_i64,
                &[0, 1, 3],
            ),
            fixture.instruction(1, Kind::WrappingAddI64, fixture.keys.add_i64, &[2, 3, 4]),
        ];
        let mut virtual_registers = fixture.u64_registers(&[
            (0, entry_origin(0, 1)),
            (1, entry_origin(1, 2)),
            (2, entry_origin(2, 3)),
            (3, scratch_origin(0, 2)),
            (4, scratch_origin(1, 2)),
        ]);
        if extra_product_use {
            instructions.push(fixture.instruction(
                2,
                Kind::WrappingAddI64,
                fixture.keys.add_i64,
                &[4, 3, 5],
            ));
            virtual_registers.push(fixture.u64_register(5, scratch_origin(2, 2)));
        }
        let return_register = if extra_product_use { 5 } else { 4 };
        let return_id = instructions.len() as u32;
        let function = build_function(
            virtual_registers,
            vec![source_block(
                0,
                1,
                instructions,
                fixture.return_scalar_terminator(return_id, return_register, 10),
            )],
        );
        (function, fixture)
    };

    // Positive: AArch64 single-use mul + add -> MultiplyAddI64 (madd).
    let (mut fused, fixture) = build_case(NativeTarget::macos_arm64(), false);
    super::fuse_multiply_add(&mut fused, &fixture.keys, fixture.catalog(), None).unwrap();
    assert_eq!(fused.blocks[0].instructions.len(), 1);
    let instruction = &fused.blocks[0].instructions[0];
    assert_eq!(instruction.kind, Kind::MultiplyAddI64);
    assert_eq!(
        instruction.constraint,
        fixture.keys.multiply_add_i64.unwrap()
    );
    assert_eq!(instruction.operands.len(), 4);
    assert_eq!(
        instruction.operands[0].virtual_register,
        VirtualRegisterId(0)
    );
    assert_eq!(
        instruction.operands[1].virtual_register,
        VirtualRegisterId(1)
    );
    assert_eq!(
        instruction.operands[2].virtual_register,
        VirtualRegisterId(2)
    );

    // Negative 1: AArch64 multi-use product must stay unfused.
    let (mut multi_use, fixture) = build_case(NativeTarget::macos_arm64(), true);
    super::fuse_multiply_add(&mut multi_use, &fixture.keys, fixture.catalog(), None).unwrap();
    assert_eq!(multi_use.blocks[0].instructions.len(), 3);
    assert_eq!(
        multi_use.blocks[0].instructions[0].kind,
        Kind::WrappingMultiplyI64
    );

    // Negative 2: x86-64 has no multiply_add_i64 key so mul + add stays unfused.
    let (mut x86_fn, fixture) = build_case(NativeTarget::linux_x64(), false);
    super::fuse_multiply_add(&mut x86_fn, &fixture.keys, fixture.catalog(), None).unwrap();
    assert_eq!(x86_fn.blocks[0].instructions.len(), 2);
    assert_eq!(
        x86_fn.blocks[0].instructions[0].kind,
        Kind::WrappingMultiplyI64
    );
}

#[test]
fn promotes_surviving_threaded_edge_transfer_to_source_and_skips_case_dispatch_fusion() {
    let fixture = JumpTestFixture::macos_arm64();

    // Part 1: EdgeTransfer E1 threads through boolean join J onto T, which carries a live
    // BlockParameter binding so BypassEmptyBranchEdge cannot delete E1. Surviving E1 must be
    // promoted from EdgeTransfer to Source(target) so validate_transports accepts its Semantic jump.
    let virtual_registers = vec![
        fixture.u64_register(0, entry_origin(0, 1)),
        fixture.register(
            1,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            scratch_origin(2, 0),
        ),
        fixture.register(
            2,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            result_origin(3, 2),
        ),
        fixture.register(
            3,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            result_origin(6, 3),
        ),
        fixture.register(
            4,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
            block_parameter_origin(3, 0, 4),
        ),
        fixture.u64_register(5, block_parameter_origin(4, 0, 5)),
    ];
    let mut function = build_function(
        virtual_registers,
        vec![
            source_block(
                0,
                1,
                vec![fixture.compare_immediate(0, 0, 32)],
                fixture.branch_zero_terminator(1, semantic_edge(1, 4, 10), semantic_edge(2, 2, 11)),
            ),
            edge_transfer_block(
                1,
                10,
                4,
                vec![fixture.materialize_u64(2, 1, 1), fixture.copy_i64(3, 1, 2)],
                fixture.jump_terminator(
                    4,
                    continuation_successor(
                        3,
                        4,
                        Some(10),
                        vec![register_binding(
                            2,
                            2,
                            4,
                            4,
                            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                        )],
                        false,
                    ),
                ),
            ),
            source_block(
                2,
                2,
                vec![
                    fixture.compare_immediate(5, 0, 13),
                    fixture.instruction(
                        6,
                        Kind::MaterializeBooleanEqual,
                        fixture.keys.materialize_boolean,
                        &[3],
                    ),
                ],
                fixture.jump_terminator(
                    7,
                    semantic_successor(
                        3,
                        4,
                        Some(13),
                        vec![register_binding(
                            3,
                            3,
                            4,
                            4,
                            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                        )],
                    ),
                ),
            ),
            source_block(
                3,
                4,
                vec![fixture.compare_zero(8, 4)],
                fixture.branch_nonzero_terminator(
                    9,
                    semantic_successor(
                        4,
                        5,
                        Some(14),
                        vec![register_binding(0, 1, 5, 5, unsigned_u64())],
                    ),
                    semantic_edge(5, 6, 15),
                ),
            ),
            source_block(
                4,
                5,
                vec![fixture.compare_zero(12, 5)],
                return_terminator(fixture.plain_return_unit(10), 16),
            ),
            fixture.plain_return_unit_block(5, 6, 11, 17),
        ],
    );
    fixture
        .contract(&mut function)
        .expect("contraction succeeds");
    for block in function.blocks.iter() {
        if matches!(block.origin, SelectedBlockOrigin::EdgeTransfer { .. }) {
            assert!(
                matches!(
                    &block.terminator,
                    SelectedTerminator::Jump { successor, .. }
                        if successor.role == SelectedSuccessorRole::EdgeTransferContinuation
                ),
                "surviving EdgeTransfer block must never carry a Semantic successor: {block:?}"
            );
        }
    }
    assert!(
        function.blocks.iter().any(|block| {
            block.origin == SelectedBlockOrigin::Source(BlockId::new(4).unwrap())
                && matches!(
                    &block.terminator,
                    SelectedTerminator::Jump { successor, .. }
                        if successor.role == SelectedSuccessorRole::Semantic
                            && !successor.bindings.is_empty()
                )
        }),
        "threaded E1 block with live target bindings must survive as Source(4)"
    );

    // Part 2: fuse_materialized_boolean_branches must not fuse a CaseDispatchContinuation branch
    // into ConditionalBranchU64LessThan.
    let case_dispatch_edge = successor_with_role(
        SelectedSuccessorRole::CaseDispatchContinuation,
        2,
        1,
        Some(12),
        Vec::new(),
        false,
    );
    let mut case_dispatch_fn = build_function(
        vec![
            fixture.u64_register(0, entry_origin(0, 1)),
            fixture.register(
                1,
                ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
                result_origin(1, 2),
            ),
        ],
        vec![
            source_block(
                0,
                1,
                vec![
                    fixture.compare_immediate(0, 0, 5),
                    fixture.instruction(
                        1,
                        Kind::MaterializeBooleanU64LessThan,
                        fixture.keys.materialize_boolean,
                        &[1],
                    ),
                    fixture.compare_zero(2, 1),
                ],
                fixture.branch_nonzero_terminator(3, semantic_edge(1, 2, 11), case_dispatch_edge),
            ),
            fixture.plain_return_unit_block(1, 2, 4, 13),
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::CaseDispatch {
                    source: BlockId::new(1).unwrap(),
                    case_ordinal: 1,
                },
                instructions: Vec::new(),
                terminator: return_terminator(fixture.plain_return_unit(5), 14),
            },
        ],
    );
    fixture
        .contract(&mut case_dispatch_fn)
        .expect("contraction succeeds");
    assert!(
        matches!(
            case_dispatch_fn.blocks[0].terminator,
            SelectedTerminator::ConditionalBranch { .. }
        ),
        "CaseDispatchContinuation branch must remain ConditionalBranch: {:?}",
        case_dispatch_fn.blocks[0].terminator
    );
}

#[test]
fn fuses_complementary_shifts_into_rotate_right_and_skips_invalid_forms() {
    let build_case = |target: NativeTarget,
                      left_shift: u8,
                      right_shift: u8,
                      signed_right_shift: bool,
                      combiner: Kind| {
        let fixture = JumpTestFixture::for_target(target);
        let right_shift_kind = if signed_right_shift {
            Kind::ShiftRightI64Immediate { shift: right_shift }
        } else {
            Kind::ShiftRightU64Immediate { shift: right_shift }
        };
        let combiner_key = if combiner == Kind::WrappingAddI64 {
            fixture.keys.add_i64
        } else {
            fixture.keys.subtract_i64
        };
        let function = build_function(
            fixture.u64_registers(&[
                (0, entry_origin(0, 1)),
                (1, scratch_origin(0, 1)),
                (2, scratch_origin(1, 1)),
                (3, scratch_origin(2, 2)),
            ]),
            vec![source_block(
                0,
                1,
                vec![
                    fixture.instruction(
                        0,
                        Kind::ShiftLeftI64Immediate { shift: left_shift },
                        fixture.keys.extend_integer_word,
                        &[0, 1],
                    ),
                    fixture.instruction(
                        1,
                        right_shift_kind,
                        fixture.keys.extend_integer_word,
                        &[0, 2],
                    ),
                    fixture.instruction(2, combiner, combiner_key, &[1, 2, 3]),
                ],
                fixture.return_scalar_terminator(3, 3, 10),
            )],
        );
        (function, fixture)
    };

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        for combiner in [
            Kind::BitwiseOrI64,
            Kind::BitwiseXorI64,
            Kind::WrappingAddI64,
        ] {
            let (mut function, fixture) = build_case(target, 13, 51, false, combiner);
            super::fuse_rotate_right(&mut function, &fixture.keys, fixture.catalog(), None, true)
                .unwrap();
            assert_eq!(function.blocks[0].instructions.len(), 1);
            assert_eq!(
                function.blocks[0].instructions[0].kind,
                Kind::RotateRightI64Immediate { shift: 51 }
            );
            assert_eq!(
                function.blocks[0].instructions[0].operands[0].virtual_register,
                VirtualRegisterId(0)
            );
        }

        // Negative 1: non-complementary shifts (13 + 50 != 64) stay unfused.
        let (mut bad_sum, fixture) = build_case(target, 13, 50, false, Kind::BitwiseOrI64);
        super::fuse_rotate_right(&mut bad_sum, &fixture.keys, fixture.catalog(), None, true)
            .unwrap();
        assert_eq!(bad_sum.blocks[0].instructions.len(), 3);

        // Negative 2: arithmetic right shift (sign-extending) must never fuse into rotate.
        let (mut arithmetic_right, fixture) = build_case(target, 13, 51, true, Kind::BitwiseOrI64);
        super::fuse_rotate_right(
            &mut arithmetic_right,
            &fixture.keys,
            fixture.catalog(),
            None,
            true,
        )
        .unwrap();
        assert_eq!(arithmetic_right.blocks[0].instructions.len(), 3);
    }
}

#[test]
fn fuses_masked_32bit_shifts_into_rotate_right_i32_and_skips_unmasked() {
    let build_case = |target: NativeTarget, lead_mask: bool, tail_mask: bool| {
        let fixture = JumpTestFixture::for_target(target);
        let extend_key = fixture.keys.extend_integer_word;
        let mut instructions = Vec::new();
        let source_register = if lead_mask {
            instructions.push(fixture.instruction(0, Kind::ZeroExtendU32, extend_key, &[0, 1]));
            1
        } else {
            0
        };
        instructions.push(fixture.instruction(
            1,
            Kind::ShiftLeftI64Immediate { shift: 7 },
            extend_key,
            &[source_register, 2],
        ));
        instructions.push(fixture.instruction(
            2,
            Kind::ShiftRightU64Immediate { shift: 25 },
            extend_key,
            &[source_register, 3],
        ));
        instructions.push(fixture.instruction(
            3,
            Kind::BitwiseOrI64,
            fixture.keys.subtract_i64,
            &[2, 3, 4],
        ));
        let return_register = if tail_mask {
            instructions.push(fixture.instruction(4, Kind::ZeroExtendU32, extend_key, &[4, 5]));
            5
        } else {
            4
        };
        let function = build_function(
            fixture.u64_registers(&[
                (0, entry_origin(0, 1)),
                (1, scratch_origin(0, 1)),
                (2, scratch_origin(1, 1)),
                (3, scratch_origin(2, 1)),
                (4, scratch_origin(3, 2)),
                (5, scratch_origin(4, 1)),
            ]),
            vec![source_block(
                0,
                1,
                instructions,
                fixture.return_scalar_terminator(5, return_register, 10),
            )],
        );
        (function, fixture)
    };

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let (mut function, fixture) = build_case(target, true, true);
        super::fuse_rotate_right(&mut function, &fixture.keys, fixture.catalog(), None, true)
            .unwrap();
        assert_eq!(function.blocks[0].instructions.len(), 1);
        assert_eq!(
            function.blocks[0].instructions[0].kind,
            Kind::RotateRightI32Immediate { shift: 25 }
        );
        assert_eq!(
            function.blocks[0].instructions[0].operands[0].virtual_register,
            VirtualRegisterId(0)
        );

        let (mut without_lead_mask, fixture) = build_case(target, false, true);
        super::fuse_rotate_right(
            &mut without_lead_mask,
            &fixture.keys,
            fixture.catalog(),
            None,
            true,
        )
        .unwrap();
        assert_eq!(without_lead_mask.blocks[0].instructions.len(), 4);

        let (mut without_tail_mask, fixture) = build_case(target, true, false);
        super::fuse_rotate_right(
            &mut without_tail_mask,
            &fixture.keys,
            fixture.catalog(),
            None,
            true,
        )
        .unwrap();
        assert_eq!(without_tail_mask.blocks[0].instructions.len(), 4);
    }
}

#[test]
fn merge_provenance_preserves_inlined_obligations_and_coalesces_work() {
    let first_operation = OperationId::new(1).unwrap();
    let mut target = SelectedInstructionProvenance::default();
    target.push_operation(first_operation);
    target.push_work(operation_work(first_operation, 2));
    target.push_inlined_obligation(MachineId::new(4).unwrap(), ObligationId::new(8).unwrap());

    let mut extra = SelectedInstructionProvenance::default();
    extra.push_operation(first_operation);
    extra.push_work(operation_work(first_operation, 5));
    extra.push_inlined_obligation(MachineId::new(9).unwrap(), ObligationId::new(12).unwrap());

    target.merge_from(&extra);
    assert!(target.work_settles_only_claimed_sites());
    assert_eq!(target.work_slice().len(), 1);
    assert_eq!(target.work_slice()[0].units, 7);
    assert_eq!(
        target.inlined_obligations(),
        &[
            (MachineId::new(4).unwrap(), ObligationId::new(8).unwrap()),
            (MachineId::new(9).unwrap(), ObligationId::new(12).unwrap()),
        ]
    );
}

#[test]
fn fuse_multiply_add_guards_inlined_obligations_traps_work_and_settlements() {
    let fixture = JumpTestFixture::macos_arm64();

    let build_case = |intervening: Option<SelectedInstruction>| {
        let mut instructions = vec![fixture.instruction(
            0,
            Kind::WrappingMultiplyI64,
            fixture.keys.multiply_i64,
            &[0, 1, 3],
        )];
        let mut virtual_registers = fixture.u64_registers(&[
            (0, entry_origin(0, 1)),
            (1, entry_origin(1, 2)),
            (2, entry_origin(2, 3)),
            (3, scratch_origin(0, 2)),
            (4, scratch_origin(1, 2)),
        ]);
        if let Some(middle_instruction) = intervening {
            virtual_registers.push(fixture.u64_register(
                5,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: middle_instruction.id,
                    operand: 2,
                },
            ));
            instructions.push(middle_instruction);
        }
        instructions.push(fixture.instruction(
            1,
            Kind::WrappingAddI64,
            fixture.keys.add_i64,
            &[3, 2, 4],
        ));
        build_function(
            virtual_registers,
            vec![source_block(
                0,
                1,
                instructions,
                fixture.return_scalar_terminator(10, 4, 10),
            )],
        )
    };

    // 1. Positive: preserves inlined obligations on both mul and add, saturating work.
    let mut fused_fn = build_case(None);
    let first_operation = OperationId::new(1).unwrap();
    for (index, units, machine, obligation) in [(0, 2, 3, 7), (1, 4, 5, 9)] {
        let provenance = &mut fused_fn.blocks[0].instructions[index].provenance;
        provenance.push_operation(first_operation);
        provenance.push_work(operation_work(first_operation, units));
        provenance.push_inlined_obligation(
            MachineId::new(machine).unwrap(),
            ObligationId::new(obligation).unwrap(),
        );
    }
    super::fuse_multiply_add(&mut fused_fn, &fixture.keys, fixture.catalog(), None).unwrap();
    assert_eq!(fused_fn.blocks[0].instructions.len(), 1);
    assert_eq!(
        fused_fn.blocks[0].instructions[0].kind,
        Kind::MultiplyAddI64
    );
    assert_eq!(
        fused_fn.blocks[0].instructions[0]
            .provenance
            .work_slice()
            .len(),
        1
    );
    assert_eq!(
        fused_fn.blocks[0].instructions[0].provenance.work_slice()[0].units,
        6
    );
    assert_eq!(
        fused_fn.blocks[0].instructions[0]
            .provenance
            .inlined_obligations()
            .len(),
        2
    );

    // 2. Negative: mul with inlined obligation must not cross trapping ExactRemainderI64.
    let trapping_middle = SelectedInstruction {
        id: SelectedInstructionId(99),
        kind: Kind::ExactRemainderI64 {
            obligation: ObligationId::new(1).unwrap(),
            accepted_fact: selected_instructions::SelectedPayloads::default()
                .exact_facts
                .push(optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32])),
        },
        constraint: fixture.keys.add_i64,
        operands: vec![
            fixture.plain_operand(0, 0, RegisterOperandAccess::Use),
            fixture.plain_operand(1, 1, RegisterOperandAccess::Use),
            fixture.plain_operand(2, 5, RegisterOperandAccess::Def),
        ]
        .into(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let mut trapping_fn = build_case(Some(trapping_middle));
    trapping_fn.blocks[0].instructions[0]
        .provenance
        .push_inlined_obligation(MachineId::new(3).unwrap(), ObligationId::new(7).unwrap());
    super::fuse_multiply_add(&mut trapping_fn, &fixture.keys, fixture.catalog(), None).unwrap();
    assert_eq!(trapping_fn.blocks[0].instructions.len(), 3);

    // 3. Negative: mul with unclaimed work settlement site must not fuse.
    let mut unclaimed_fn = build_case(None);
    unclaimed_fn.blocks[0].instructions[0]
        .provenance
        .push_work(operation_work(OperationId::new(99).unwrap(), 1));
    super::fuse_multiply_add(&mut unclaimed_fn, &fixture.keys, fixture.catalog(), None).unwrap();
    assert_eq!(unclaimed_fn.blocks[0].instructions.len(), 2);
}

#[test]
fn fuse_compare_zero_and_boolean_branch_guard_inlined_obligations_and_unclaimed_work() {
    let fixture = JumpTestFixture::macos_arm64();
    let mut function = build_function(
        fixture.u64_registers(&[(0, entry_origin(0, 1))]),
        vec![
            source_block(
                0,
                1,
                vec![fixture.compare_zero(0, 0)],
                fixture.branch_nonzero_terminator(
                    1,
                    unedged_semantic(1, 2),
                    unedged_semantic(1, 2),
                ),
            ),
            source_block(1, 2, Vec::new(), fixture.return_scalar_terminator(2, 0, 10)),
        ],
    );
    function.blocks[0].instructions[0]
        .provenance
        .push_inlined_obligation(MachineId::new(4).unwrap(), ObligationId::new(8).unwrap());
    super::fuse_compare_zero_branches(&mut function, &fixture.keys, fixture.catalog()).unwrap();
    assert_eq!(function.blocks[0].instructions.len(), 1);
    assert_eq!(
        function.blocks[0].instructions[0].kind,
        Kind::CompareI64Zero
    );
}

#[test]
fn fuse_materialized_boolean_branches_guards_branch_kind_operands_obligations_and_clobbers() {
    let fixture = JumpTestFixture::macos_arm64();
    let build_case = |branch_instruction: SelectedInstruction| -> SelectedFunction {
        build_function(
            fixture.u64_registers(&[
                (0, entry_origin(0, 1)),
                (1, entry_origin(1, 2)),
                (2, result_origin(1, 3)),
            ]),
            vec![
                source_block(
                    0,
                    1,
                    vec![
                        fixture.instruction(0, Kind::CompareI64, fixture.keys.compare_i64, &[0, 1]),
                        fixture.instruction(
                            1,
                            Kind::MaterializeBooleanU64LessThan,
                            fixture.keys.materialize_boolean,
                            &[2],
                        ),
                        fixture.compare_zero(2, 2),
                    ],
                    SelectedTerminator::ConditionalBranch {
                        instruction: branch_instruction,
                        when_nonzero: unedged_semantic(1, 2),
                        when_zero: unedged_semantic(1, 2),
                    },
                ),
                source_block(1, 2, Vec::new(), fixture.return_scalar_terminator(4, 0, 10)),
            ],
        )
    };

    // 1. Positive: plain flags-reading ConditionalBranchNonZero fuses cleanly.
    let plain_branch = fixture.instruction(
        3,
        Kind::ConditionalBranchNonZero,
        fixture.keys.conditional_branch,
        &[],
    );
    let mut fused_fn = build_case(plain_branch.clone());
    assert!(
        super::boolean_branch_fusion::fuse_materialized_boolean_branches(
            &mut fused_fn,
            &[false, false],
        )
    );
    assert_eq!(fused_fn.blocks[0].instructions.len(), 1);
    assert!(matches!(
        fused_fn.blocks[0].terminator,
        SelectedTerminator::ConditionalBranchU64LessThan { .. }
    ));

    // 2. Negative: register-operand BranchIfNonZeroI64 inside ConditionalBranch must NOT fuse.
    let branch_if_nonzero = fixture.instruction(
        3,
        Kind::BranchIfNonZeroI64,
        fixture.keys.branch_if_zero.unwrap(),
        &[0],
    );
    let mut register_branch_fn = build_case(branch_if_nonzero);
    assert!(
        !super::boolean_branch_fusion::fuse_materialized_boolean_branches(
            &mut register_branch_fn,
            &[false, false],
        )
    );
    assert_eq!(register_branch_fn.blocks[0].instructions.len(), 3);

    // 3. Negative: MaterializeBoolean with flag clobber must NOT fuse.
    let mut clobber_fn = build_case(plain_branch.clone());
    let flag_units = clobber_fn.blocks[0].instructions[0].implicit_defs;
    clobber_fn.blocks[0].instructions[1].clobbers = flag_units;
    assert!(
        !super::boolean_branch_fusion::fuse_materialized_boolean_branches(
            &mut clobber_fn,
            &[false, false],
        )
    );
    assert_eq!(clobber_fn.blocks[0].instructions.len(), 3);

    // 4. Negative: inlined obligation on removed CompareI64Zero or terminator must NOT fuse.
    let mut obligated_compare_fn = build_case(plain_branch.clone());
    obligated_compare_fn.blocks[0].instructions[2]
        .provenance
        .push_inlined_obligation(MachineId::new(3).unwrap(), ObligationId::new(9).unwrap());
    assert!(
        !super::boolean_branch_fusion::fuse_materialized_boolean_branches(
            &mut obligated_compare_fn,
            &[false, false],
        )
    );
    assert_eq!(obligated_compare_fn.blocks[0].instructions.len(), 3);

    let mut obligated_branch = plain_branch.clone();
    obligated_branch
        .provenance
        .push_inlined_obligation(MachineId::new(3).unwrap(), ObligationId::new(10).unwrap());
    let mut obligated_terminator_fn = build_case(obligated_branch);
    assert!(
        !super::boolean_branch_fusion::fuse_materialized_boolean_branches(
            &mut obligated_terminator_fn,
            &[false, false],
        )
    );
    assert_eq!(obligated_terminator_fn.blocks[0].instructions.len(), 3);

    // 5. Negative: mismatched implicit_uses on MaterializeBoolean must NOT fuse.
    let mut mismatched_flags_fn = build_case(plain_branch);
    mismatched_flags_fn.blocks[0].instructions[1]
        .implicit_uses
        .push(RegisterUnitId(255));
    assert!(
        !super::boolean_branch_fusion::fuse_materialized_boolean_branches(
            &mut mismatched_flags_fn,
            &[false, false],
        )
    );
    assert_eq!(mismatched_flags_fn.blocks[0].instructions.len(), 3);
}

#[test]
fn fuse_multiply_add_and_rotate_right_rehome_scratch_origins_and_guard_overwrites() {
    let fixture = JumpTestFixture::macos_arm64();

    // 1. fuse_multiply_add must rehome InstructionScratch operand 2 -> 3.
    let mut multiply_add_fn = build_function(
        fixture.u64_registers(&[
            (0, entry_origin(0, 1)),
            (1, entry_origin(1, 2)),
            (2, entry_origin(2, 3)),
            (3, scratch_origin(0, 2)),
            (4, scratch_origin(1, 2)),
        ]),
        vec![source_block(
            0,
            1,
            vec![
                fixture.instruction(
                    0,
                    Kind::WrappingMultiplyI64,
                    fixture.keys.multiply_i64,
                    &[0, 1, 3],
                ),
                fixture.instruction(1, Kind::WrappingAddI64, fixture.keys.add_i64, &[3, 2, 4]),
            ],
            fixture.return_scalar_terminator(2, 4, 10),
        )],
    );
    let mut early_clobber_fn = multiply_add_fn.clone();
    early_clobber_fn.blocks[0].instructions[1].operands[2].early_clobber = true;
    super::fuse_multiply_add(
        &mut early_clobber_fn,
        &fixture.keys,
        fixture.catalog(),
        None,
    )
    .unwrap();
    assert_eq!(early_clobber_fn.blocks[0].instructions.len(), 2);

    super::fuse_multiply_add(&mut multiply_add_fn, &fixture.keys, fixture.catalog(), None).unwrap();
    assert_eq!(multiply_add_fn.blocks[0].instructions.len(), 1);
    assert_eq!(
        multiply_add_fn.blocks[0].instructions[0].kind,
        Kind::MultiplyAddI64
    );
    verify_selected_function_invariants_with_scratch(
        &multiply_add_fn,
        &mut SelectedInvariantScratch::new(),
    )
    .expect("rehomed InstructionScratch operand 3 must satisfy invariants");

    // 2. fuse_rotate_right must rehome InstructionScratch operand 2 -> 1.
    let mut rotate_fn = build_function(
        fixture.u64_registers(&[
            (0, entry_origin(0, 1)),
            (1, scratch_origin(0, 1)),
            (2, scratch_origin(1, 1)),
            (3, scratch_origin(2, 2)),
        ]),
        vec![source_block(
            0,
            1,
            vec![
                fixture.instruction(
                    0,
                    Kind::ShiftLeftI64Immediate { shift: 24 },
                    fixture.keys.copy_i64,
                    &[0, 1],
                ),
                fixture.instruction(
                    1,
                    Kind::ShiftRightU64Immediate { shift: 40 },
                    fixture.keys.copy_i64,
                    &[0, 2],
                ),
                fixture.instruction(2, Kind::BitwiseOrI64, fixture.keys.subtract_i64, &[1, 2, 3]),
            ],
            fixture.return_scalar_terminator(3, 3, 10),
        )],
    );
    super::fuse_rotate_right(&mut rotate_fn, &fixture.keys, fixture.catalog(), None, true).unwrap();
    assert_eq!(rotate_fn.blocks[0].instructions.len(), 1);
    assert_eq!(
        rotate_fn.blocks[0].instructions[0].kind,
        Kind::RotateRightI64Immediate { shift: 40 }
    );
    verify_selected_function_invariants_with_scratch(
        &rotate_fn,
        &mut SelectedInvariantScratch::new(),
    )
    .expect("rehomed InstructionScratch operand 1 must satisfy invariants");

    // 3. 32-bit rotate mask scan must stop when a 3-operand instruction overwrites the mask vreg.
    let mut clobbered_mask_fn = build_function(
        fixture.u64_registers(&[
            (0, entry_origin(0, 1)),
            (1, scratch_origin(0, 0)),
            (2, scratch_origin(2, 1)),
            (3, scratch_origin(3, 1)),
            (4, scratch_origin(4, 1)),
            (5, scratch_origin(5, 2)),
            (6, scratch_origin(6, 2)),
        ]),
        vec![source_block(
            0,
            1,
            vec![
                fixture.materialize_u64(0, 0xffff_ffff, 1),
                fixture.instruction(1, Kind::WrappingAddI64, fixture.keys.add_i64, &[0, 1, 1]),
                fixture.instruction(2, Kind::ZeroExtendU32, fixture.keys.copy_i64, &[0, 2]),
                fixture.instruction(
                    3,
                    Kind::ShiftLeftI64Immediate { shift: 12 },
                    fixture.keys.copy_i64,
                    &[2, 3],
                ),
                fixture.instruction(
                    4,
                    Kind::ShiftRightU64Immediate { shift: 20 },
                    fixture.keys.copy_i64,
                    &[2, 4],
                ),
                fixture.instruction(5, Kind::BitwiseOrI64, fixture.keys.subtract_i64, &[3, 4, 5]),
                fixture.instruction(
                    6,
                    Kind::BitwiseAndI64,
                    fixture.keys.subtract_i64,
                    &[5, 1, 6],
                ),
            ],
            fixture.return_scalar_terminator(7, 6, 10),
        )],
    );
    super::fuse_rotate_right(
        &mut clobbered_mask_fn,
        &fixture.keys,
        fixture.catalog(),
        None,
        true,
    )
    .unwrap();
    assert_eq!(
        clobbered_mask_fn.blocks[0].instructions.len(),
        7,
        "overwritten 0xffff_ffff mask register must not be mistaken for a constant 32-bit mask"
    );
}

#[test]
fn thread_boolean_joins_tracks_redirected_predecessor_counts_and_join_origins() {
    let fixture = JumpTestFixture::macos_arm64();
    let indexed_successor = |block_id: u32, bindings: Vec<SelectedValueBinding>| {
        let source_block_id = u64::from(block_id) + 1;
        semantic_successor(block_id, source_block_id, Some(source_block_id), bindings)
    };
    let indexed_binding = |argument_register: u32, parameter_register: u32| {
        register_binding(
            argument_register,
            u64::from(argument_register) + 1,
            parameter_register,
            u64::from(parameter_register) + 1,
            unsigned_u64(),
        )
    };

    // Chained joins: B0 (entry) branches to P1 (B1) and P2 (B2).
    // P1 passes const 1 to J1 (B3). J1 branches on p1: true -> J2 (B4, binding v_dyn -> p2), false -> Exit (B5).
    // P2 passes const 0 to J2 (B4). J2 branches on p2: true -> Exit (B5), false -> Exit (B5).
    let mut function = build_function(
        fixture.u64_registers(&[
            (0, entry_origin(0, 1)),
            (1, result_origin(2, 2)),
            (2, result_origin(4, 3)),
            (3, block_parameter_origin(3, 0, 4)),
            (4, block_parameter_origin(4, 0, 5)),
        ]),
        vec![
            source_block(
                0,
                1,
                vec![fixture.compare_zero(0, 0)],
                fixture.branch_nonzero_terminator(
                    1,
                    indexed_successor(1, Vec::new()),
                    indexed_successor(2, Vec::new()),
                ),
            ),
            source_block(
                1,
                2,
                vec![fixture.materialize_u64(2, 1, 1)],
                fixture.jump_terminator(3, indexed_successor(3, vec![indexed_binding(1, 3)])),
            ),
            source_block(
                2,
                3,
                vec![fixture.materialize_u64(4, 0, 2)],
                fixture.jump_terminator(5, indexed_successor(4, vec![indexed_binding(2, 4)])),
            ),
            source_block(
                3,
                4,
                vec![fixture.compare_zero(6, 3)],
                fixture.branch_nonzero_terminator(
                    7,
                    indexed_successor(4, vec![indexed_binding(0, 4)]),
                    indexed_successor(5, Vec::new()),
                ),
            ),
            source_block(
                4,
                5,
                vec![fixture.compare_zero(8, 4)],
                fixture.branch_nonzero_terminator(
                    9,
                    indexed_successor(5, Vec::new()),
                    indexed_successor(5, Vec::new()),
                ),
            ),
            fixture.row_return_unit_block(5, 6, 10, 10),
        ],
    );
    let mut removed = vec![false; function.blocks.len()];
    assert!(super::boolean_branch_fusion::thread_boolean_joins(
        &mut function,
        &[],
        &mut removed,
    ));
    assert!(removed[3], "dead first join J1 should be removed");
    assert!(
        !removed[4],
        "live second join J2 (now targeted by threaded P1) must NOT be removed"
    );
}

#[test]
fn thread_boolean_joins_forwards_live_param_to_matching_branch_and_drops_dead_const() {
    let fixture = JumpTestFixture::macos_arm64();
    let indexed_successor = |block_id: u32, bindings: Vec<SelectedValueBinding>| {
        let source_block_id = u64::from(block_id) + 1;
        semantic_successor(block_id, source_block_id, Some(source_block_id), bindings)
    };
    let indexed_binding = |argument_register: u32, parameter_register: u32| {
        register_binding(
            argument_register,
            u64::from(argument_register) + 1,
            parameter_register,
            u64::from(parameter_register) + 1,
            unsigned_u64(),
        )
    };
    let build_case = |extra_use_of_parameter: bool| {
        let mut true_predecessor_instructions = vec![fixture.materialize_u64(2, 1, 1)];
        let mut virtual_registers = fixture.u64_registers(&[
            (0, entry_origin(0, 1)),
            (1, result_origin(2, 2)),
            (2, result_origin(4, 3)),
            (3, block_parameter_origin(3, 0, 4)),
            (4, block_parameter_origin(4, 0, 5)),
        ]);
        if extra_use_of_parameter {
            true_predecessor_instructions.push(fixture.copy_i64(12, 3, 5));
            virtual_registers.push(fixture.u64_register(5, result_origin(12, 6)));
        }
        build_function(
            virtual_registers,
            vec![
                source_block(
                    0,
                    1,
                    vec![fixture.compare_zero(0, 0)],
                    fixture.branch_nonzero_terminator(
                        1,
                        indexed_successor(1, Vec::new()),
                        indexed_successor(2, Vec::new()),
                    ),
                ),
                source_block(
                    1,
                    2,
                    true_predecessor_instructions,
                    fixture.jump_terminator(3, indexed_successor(3, vec![indexed_binding(1, 3)])),
                ),
                source_block(
                    2,
                    3,
                    vec![fixture.materialize_u64(4, 0, 2)],
                    fixture.jump_terminator(5, indexed_successor(3, vec![indexed_binding(2, 3)])),
                ),
                source_block(
                    3,
                    4,
                    vec![fixture.compare_zero(6, 3)],
                    fixture.branch_nonzero_terminator(
                        7,
                        indexed_successor(4, vec![indexed_binding(3, 4)]),
                        indexed_successor(5, Vec::new()),
                    ),
                ),
                fixture.row_return_unit_block(4, 5, 8, 8),
                fixture.row_return_unit_block(5, 6, 9, 9),
            ],
        )
    };

    // Positive: B1 keeps const 1 and substitutes v1 into B4's binding; B2 drops const 0 and jumps to B5.
    let mut threaded_fn = build_case(false);
    let mut removed = vec![false; threaded_fn.blocks.len()];
    assert!(super::boolean_branch_fusion::thread_boolean_joins(
        &mut threaded_fn,
        &[],
        &mut removed,
    ));
    assert!(removed[3], "join B3 should be dead after both arms thread");
    assert_eq!(
        threaded_fn.blocks[1].instructions.len(),
        1,
        "B1 must keep const 1 for B4"
    );
    let SelectedTerminator::Jump { successor, .. } = &threaded_fn.blocks[1].terminator else {
        panic!(
            "expected jump to B4, got {:?}",
            threaded_fn.blocks[1].terminator
        );
    };
    assert_eq!(successor.block, SelectedBlockId(4));
    assert_eq!(successor.bindings.len(), 1);
    assert_eq!(
        successor.bindings[0].transport,
        SelectedValueTransport::Registers {
            argument: VirtualRegisterId(1),
            parameter: VirtualRegisterId(4),
        }
    );
    assert!(
        threaded_fn.blocks[2].instructions.is_empty(),
        "B2 must drop dead const 0"
    );
    let SelectedTerminator::Jump { successor, .. } = &threaded_fn.blocks[2].terminator else {
        panic!(
            "expected jump to B5, got {:?}",
            threaded_fn.blocks[2].terminator
        );
    };
    assert_eq!(successor.block, SelectedBlockId(5));

    // Negative: extra unrelated use of join parameter blocks threading.
    let mut blocked_fn = build_case(true);
    let mut blocked_removed = vec![false; blocked_fn.blocks.len()];
    assert!(!super::boolean_branch_fusion::thread_boolean_joins(
        &mut blocked_fn,
        &[],
        &mut blocked_removed,
    ));
    assert!(!blocked_removed[3]);
}

#[test]
fn jump_contraction_preserves_edge_settlements_and_blocks_parallel_copy_hazards() {
    let fixture = JumpTestFixture::linux_x64();

    let build_settlement = |block_id: u32, instruction_index: u32| SelectedBoundarySettlement {
        block: SelectedBlockId(block_id),
        instruction_index,
        settlement: SelectedBoundarySettlementPayload::HostedExitProcessI32 {
            edge: EdgeId::new(100 + u64::from(block_id) * 10 + u64::from(instruction_index))
                .unwrap(),
            execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
            ),
            boundary: BoundaryMachineId::new(1).unwrap(),
            source: ValueId::new(1).unwrap(),
        },
    };
    let unedged_successor =
        |block_id: u32, role: SelectedSuccessorRole, bindings: Vec<SelectedValueBinding>| {
            successor_with_role(
                role,
                block_id,
                u64::from(block_id) + 1,
                None,
                bindings,
                false,
            )
        };

    // 1. BypassEmptyEdge: an empty EdgeTransfer block with a boundary settlement must NOT be
    // bypassed and deleted, whereas without a settlement it bypasses cleanly.
    let build_empty_edge = |with_settlement: bool| {
        let mut contracts = function_contracts(1, Vec::new());
        if with_settlement {
            contracts.boundary_settlements = vec![build_settlement(1, 0)];
        }
        build_function_with_contracts(
            contracts,
            vec![
                source_block(
                    0,
                    1,
                    Vec::new(),
                    fixture.branch_nonzero_terminator(
                        0,
                        unedged_successor(4, SelectedSuccessorRole::Semantic, Vec::new()),
                        unedged_successor(3, SelectedSuccessorRole::Semantic, Vec::new()),
                    ),
                ),
                source_block(
                    4,
                    4,
                    Vec::new(),
                    fixture.jump_terminator(
                        1,
                        unedged_successor(1, SelectedSuccessorRole::Semantic, Vec::new()),
                    ),
                ),
                edge_transfer_block(
                    1,
                    10,
                    2,
                    Vec::new(),
                    fixture.jump_terminator(
                        2,
                        unedged_successor(
                            2,
                            SelectedSuccessorRole::EdgeTransferContinuation,
                            Vec::new(),
                        ),
                    ),
                ),
                // Extra reachable predecessor keeps block 2 at pred_count == 2 so BypassEmptyEdge is tested.
                source_block(
                    3,
                    3,
                    Vec::new(),
                    fixture.jump_terminator(
                        3,
                        unedged_successor(2, SelectedSuccessorRole::Semantic, Vec::new()),
                    ),
                ),
                fixture.plain_return_unit_block(2, 2, 4, 1),
            ],
        )
    };

    let mut settled_empty = build_empty_edge(true);
    fixture.contract(&mut settled_empty).unwrap();
    assert!(
        settled_empty
            .boundary_settlements
            .iter()
            .all(|settlement| settled_empty
                .blocks
                .iter()
                .any(|block| block.id == settlement.block)),
        "BypassEmptyEdge must never leave a dangling boundary settlement on deleted EdgeTransfer"
    );
    assert!(
        settled_empty
            .blocks
            .iter()
            .any(|block| matches!(block.origin, SelectedBlockOrigin::EdgeTransfer { .. })),
        "EdgeTransfer block holding a boundary settlement must remain live"
    );

    let mut plain_empty = build_empty_edge(false);
    fixture.contract(&mut plain_empty).unwrap();
    assert!(
        !plain_empty
            .blocks
            .iter()
            .any(|block| matches!(block.origin, SelectedBlockOrigin::EdgeTransfer { .. })),
        "empty EdgeTransfer block without settlement should be bypassed"
    );

    // 2. FoldThroughEdge: interior settlement on E shifts to A at `a_orig_len + idx`, while
    // a terminator settlement on E blocks folding.
    let build_through_edge = |settlement_index: u32| {
        let mut contracts = function_contracts(
            2,
            fixture.u64_registers(&[(0, result_origin(0, 1)), (1, result_origin(2, 2))]),
        );
        contracts.boundary_settlements = vec![build_settlement(1, settlement_index)];
        build_function_with_contracts(
            contracts,
            vec![
                source_block(
                    0,
                    1,
                    vec![fixture.materialize_u64(0, 11, 0)],
                    fixture.jump_terminator(
                        1,
                        unedged_successor(1, SelectedSuccessorRole::Semantic, Vec::new()),
                    ),
                ),
                edge_transfer_block(
                    1,
                    10,
                    2,
                    vec![fixture.copy_i64(2, 0, 1)],
                    fixture.jump_terminator(
                        3,
                        unedged_successor(
                            2,
                            SelectedSuccessorRole::EdgeTransferContinuation,
                            Vec::new(),
                        ),
                    ),
                ),
                fixture.plain_return_unit_block(2, 2, 4, 1),
            ],
        )
    };

    let mut interior_settled = build_through_edge(0);
    fixture.contract(&mut interior_settled).unwrap();
    assert_eq!(
        interior_settled.blocks.len(),
        1,
        "FoldThroughEdge should fold E with an interior settlement into A"
    );
    assert_eq!(interior_settled.boundary_settlements.len(), 1);
    assert_eq!(
        interior_settled.boundary_settlements[0].block,
        SelectedBlockId(0)
    );
    assert_eq!(
        interior_settled.boundary_settlements[0].instruction_index, 1,
        "interior settlement from E[0] must shift by A's original instruction count (1)"
    );

    let mut terminator_settled = build_through_edge(1);
    fixture.contract(&mut terminator_settled).unwrap();
    assert!(
        terminator_settled.blocks.len() >= 2
            && terminator_settled
                .boundary_settlements
                .iter()
                .all(|settlement| terminator_settled
                    .blocks
                    .iter()
                    .any(|block| block.id == settlement.block)),
        "FoldThroughEdge must not delete E when a settlement is anchored on E's Jump terminator"
    );

    // 3. FoldDirect: parallel-copy read-after-write hazard `[(v0 -> v1), (v1 -> v2)]` must
    // block folding, while safe write-after-read `[(v1 -> v2), (v0 -> v1)]` folds cleanly.
    let build_parallel_bindings = |hazard_order: bool| {
        let parallel_binding = |argument_register: u32, parameter_register: u32, value: u64| {
            register_binding(
                argument_register,
                value + 10,
                parameter_register,
                value,
                unsigned_u64(),
            )
        };
        let bindings = if hazard_order {
            vec![parallel_binding(0, 1, 1), parallel_binding(1, 2, 2)]
        } else {
            vec![parallel_binding(1, 2, 2), parallel_binding(0, 1, 1)]
        };
        let contracts = function_contracts(
            3,
            fixture.u64_registers(&[
                (0, entry_origin(0, 11)),
                (1, block_parameter_origin(1, 0, 1)),
                (2, block_parameter_origin(1, 1, 2)),
            ]),
        );
        build_function_with_contracts(
            contracts,
            vec![
                source_block(
                    0,
                    1,
                    vec![fixture.materialize_u64(0, 77, 1)],
                    fixture.jump_terminator(
                        1,
                        unedged_successor(1, SelectedSuccessorRole::Semantic, bindings),
                    ),
                ),
                source_block(1, 2, Vec::new(), fixture.return_scalar_terminator(2, 2, 2)),
            ],
        )
    };

    let mut hazard_function = build_parallel_bindings(true);
    fixture.contract(&mut hazard_function).unwrap();
    assert_eq!(
        hazard_function.blocks.len(),
        2,
        "read-after-write binding order `[(v0 -> v1), (v1 -> v2)]` must not fold into sequential copies"
    );

    let mut safe_function = build_parallel_bindings(false);
    fixture.contract(&mut safe_function).unwrap();
    assert_eq!(
        safe_function.blocks.len(),
        1,
        "write-after-read binding order `[(v1 -> v2), (v0 -> v1)]` is sequentially equivalent and should fold"
    );
}

#[test]
fn tail_duplicate_empty_returns_guards_conflicting_fixed_views_and_early_clobber() {
    let fixture = JumpTestFixture::linux_x64();
    let return_view = super::row(fixture.catalog(), fixture.keys.return_i64)
        .unwrap()
        .operands[0]
        .fixed_view
        .expect("linux_x64 return_i64 carries fixed rax view");
    let conflicting_view = fixture
        .physical()
        .model()
        .view_named("rsi")
        .expect("rsi view")
        .id;
    assert_ne!(return_view, conflicting_view);

    // Negative twin 1: trailing `CopyI64(entry_rsi -> tmp)` must not collapse `tmp` directly into
    // `ReturnScalar(fixed rax)`, which would assign conflicting fixed views to `entry_rsi`.
    let mut conflict_function = build_function_with_contracts(
        function_contracts(
            1,
            vec![
                fixture.entry_register(0, unsigned_u64(), 0, 1, Some(conflicting_view)),
                fixture.u64_register(1, result_origin(0, 2)),
            ],
        ),
        vec![
            source_block(
                0,
                1,
                vec![fixture.copy_i64(0, 0, 1)],
                fixture.jump_terminator(1, unedged_semantic(1, 2)),
            ),
            source_block(1, 2, Vec::new(), fixture.return_scalar_terminator(2, 1, 1)),
        ],
    );
    let mut removed = vec![false; conflict_function.blocks.len()];
    let mut next_instruction_id = 10u32;
    assert!(super::tail_duplicate_empty_returns(
        &mut conflict_function,
        &[],
        &mut removed,
        &mut next_instruction_id,
    ));
    assert_eq!(
        conflict_function.blocks[0].instructions.len(),
        1,
        "copy from entry register in conflicting fixed view (rsi vs rax) must be preserved"
    );
    let SelectedTerminator::Return { instruction, .. } = &conflict_function.blocks[0].terminator
    else {
        panic!("expected tail-duplicated Return");
    };
    assert_eq!(
        instruction.operands[0].virtual_register,
        VirtualRegisterId(1)
    );

    // Negative twin 2: return block carrying an `early_clobber` CopyI64 must not be tail-duplicated
    // by dropping that copy.
    let mut early_clobber_copy = fixture.copy_i64(2, 0, 1);
    early_clobber_copy.operands[1].early_clobber = true;
    let mut early_clobber_function = build_function_with_contracts(
        function_contracts(
            2,
            fixture.u64_registers(&[(0, result_origin(0, 1)), (1, result_origin(2, 2))]),
        ),
        vec![
            source_block(
                0,
                1,
                vec![fixture.materialize_u64(0, 5, 0)],
                fixture.jump_terminator(1, unedged_semantic(1, 2)),
            ),
            source_block(
                1,
                2,
                vec![early_clobber_copy],
                fixture.return_scalar_terminator(3, 1, 1),
            ),
        ],
    );
    let mut removed_early_clobber = vec![false; early_clobber_function.blocks.len()];
    let mut next_early_clobber_id = 10u32;
    assert!(
        !super::tail_duplicate_empty_returns(
            &mut early_clobber_function,
            &[],
            &mut removed_early_clobber,
            &mut next_early_clobber_id,
        ),
        "early_clobber copy inside return block must block tail duplication"
    );

    // Positive twin: clean unpinned CopyI64 inside return block tail-duplicates cleanly.
    early_clobber_function.blocks[1].instructions[0].operands[1].early_clobber = false;
    assert!(super::tail_duplicate_empty_returns(
        &mut early_clobber_function,
        &[],
        &mut removed_early_clobber,
        &mut next_early_clobber_id,
    ));
    let SelectedTerminator::Return { instruction, .. } =
        &early_clobber_function.blocks[0].terminator
    else {
        panic!("expected tail-duplicated Return");
    };
    assert_eq!(
        instruction.operands[0].virtual_register,
        VirtualRegisterId(0)
    );
}

#[test]
fn forward_fixed_views_preserves_foreign_call_defining_copy_and_early_clobber() {
    let fixture = JumpTestFixture::linux_x64();
    let rax_view = super::row(fixture.catalog(), fixture.keys.return_i64)
        .unwrap()
        .operands[0]
        .fixed_view
        .expect("linux_x64 return_i64 fixed rax view");
    let foreign_operation = OperationId::new(77).unwrap();

    let build_foreign_call = || {
        let target_profile = TargetProfile::LinuxX64;
        let entry_plan = calling_conventions::evaluate_ordinary_boundary_entry_plan(
            calling_conventions::CallingPolicy::native_for_target(target_profile.native_target()),
            &calling_conventions::CallSignature {
                parameters: Vec::new(),
                result: None,
            },
        )
        .unwrap()
        .plan()
        .clone();
        let locator = target::normalize_foreign_locator(
            ForeignLocatorCandidate::ElfVersioned {
                object: b"libc.so.6".to_vec(),
                symbol: b"memcpy".to_vec(),
                version: b"GLIBC_2.14".to_vec(),
            },
            target_profile,
        )
        .unwrap();
        SelectedNormalizedForeignCall {
            transport: Default::default(),
            instruction: SelectedInstructionId(99),
            invocation_site: foreign_operation.into(),
            call: target_vocabulary::LegalizedNormalizedForeignCall {
                suspension_crossing: None,
                boundary: BoundaryMachineId::new(1).unwrap(),
                provider_execution: target_vocabulary::ExternalExecutionBinding::NativeBinding(
                    target_vocabulary::NativeBindingExecution::from_commitments(
                        [1; 32], [2; 32], [3; 32],
                    )
                    .unwrap(),
                ),
                binding: target_vocabulary::NormalizedForeignCallBinding {
                    boundary_entry_plan: entry_plan,
                    mechanism: target_vocabulary::NormalizedForeignCallMechanism::BuildImport {
                        stack: target_vocabulary::NativeBindingStack::Hosted,
                        locator,
                        receipt: [1; 32],
                        requirement_identity: "TestForeign::copy".into(),
                    },
                },
                scalar_arguments: Arc::from([]),
                structural_arguments: Arc::from([]),
                structural_indices: Arc::from([]),
                descriptor_input: None,
                result: target_vocabulary::TargetBoundaryResult::Unit,
                callbacks: Arc::from([]),
            },
            effect: operation_evidence::provenance::EffectLink {
                input: 1,
                output: 2,
            },
            ownership: Vec::new(),
        }
    };

    let build_case = |protect_foreign: bool, early_clobber_copy: bool| {
        let mut first_copy_provenance = SelectedInstructionProvenance::default();
        if protect_foreign {
            first_copy_provenance.push_operation(foreign_operation);
        }
        let mut first_copy = fixture.instruction_with_provenance(
            0,
            Kind::CopyI64,
            fixture.keys.copy_i64,
            &[0, 1],
            first_copy_provenance,
        );
        if early_clobber_copy {
            first_copy.operands[1].early_clobber = true;
        }
        let mut contracts = function_contracts(
            1,
            vec![
                fixture.entry_register(0, unsigned_u64(), 0, 1, Some(rax_view)),
                fixture.u64_register(1, result_origin(0, 2)),
                fixture.u64_register(2, result_origin(1, 3)),
            ],
        );
        if protect_foreign {
            contracts.normalized_foreign_calls = vec![build_foreign_call()];
        }
        build_function_with_contracts(
            contracts,
            vec![source_block(
                0,
                1,
                vec![first_copy, fixture.copy_i64(1, 1, 2)],
                fixture.return_scalar_terminator(2, 2, 1),
            )],
        )
    };

    // Negative twin 1: protected foreign-call defining copy must not be deleted even after forwarding.
    let mut foreign_function = build_case(true, false);
    super::forward_fixed_views(&mut foreign_function, fixture.physical(), None, None);
    assert_eq!(
        foreign_function.blocks[0].instructions.len(),
        2,
        "copy tagged with a normalized foreign-call operation must not be deleted"
    );

    // Negative twin 2: early_clobber copy must not be forwarded.
    let mut early_clobber_function = build_case(false, true);
    super::forward_fixed_views(&mut early_clobber_function, fixture.physical(), None, None);
    assert_eq!(early_clobber_function.blocks[0].instructions.len(), 2);
    assert_eq!(
        early_clobber_function.blocks[0].instructions[1].operands[0].virtual_register,
        VirtualRegisterId(1),
        "early_clobber copy must not be treated as a pure forwarding copy"
    );

    // Positive twin: plain copy forwards and deletes the dead intermediate copy.
    let mut plain_function = build_case(false, false);
    super::forward_fixed_views(&mut plain_function, fixture.physical(), None, None);
    assert_eq!(
        plain_function.blocks[0].instructions.len(),
        1,
        "unprotected dead alias copy should be removed after forwarding"
    );
    assert_eq!(
        plain_function.blocks[0].instructions[0].operands[0].virtual_register,
        VirtualRegisterId(0)
    );
}

#[test]
fn rotate_right_32_tracks_u32_cleanliness_through_bitwise_xor_immediate() {
    let fixture = JumpTestFixture::linux_arm64();
    let extend_key = fixture.keys.extend_integer_word;

    let build_case = |mask: u64, normalize_entry_integers: bool| {
        let mut function = build_function(
            vec![
                fixture.register(0, unsigned_u32(), entry_origin(0, 1)),
                fixture.u64_register(1, result_origin(0, 2)),
                fixture.u64_register(2, result_origin(1, 3)),
                fixture.u64_register(3, result_origin(2, 4)),
                fixture.u64_register(4, result_origin(3, 5)),
                fixture.u64_register(5, result_origin(4, 6)),
            ],
            vec![source_block(
                0,
                1,
                vec![
                    fixture.instruction(
                        0,
                        Kind::BitwiseXorI64Immediate { mask },
                        extend_key,
                        &[0, 1],
                    ),
                    fixture.instruction(
                        1,
                        Kind::ShiftLeftI64Immediate { shift: 24 },
                        extend_key,
                        &[1, 2],
                    ),
                    fixture.instruction(2, Kind::ZeroExtendU32, extend_key, &[2, 3]),
                    fixture.instruction(
                        3,
                        Kind::ShiftRightU64Immediate { shift: 8 },
                        extend_key,
                        &[1, 4],
                    ),
                    fixture.instruction(
                        4,
                        Kind::BitwiseXorI64,
                        fixture.keys.subtract_i64,
                        &[3, 4, 5],
                    ),
                ],
                fixture.return_scalar_terminator(5, 5, 1),
            )],
        );
        let mut register_flags = vec![true; 6];
        super::peephole_fusion::fuse_rotate_right(
            &mut function,
            &fixture.keys,
            fixture.catalog(),
            Some(&mut register_flags),
            normalize_entry_integers,
        )
        .expect("fuse_rotate_right succeeds");
        function
    };

    let positive = build_case(0x40, false);
    assert!(
        positive.blocks[0]
            .instructions
            .iter()
            .any(|instruction| matches!(
                instruction.kind,
                Kind::RotateRightI32Immediate { shift: 8 }
            )),
        "expected RotateRightI32Immediate when entry u32 is normalized and BitwiseXorI64Immediate mask fits u32"
    );

    let negative_mask = build_case(0x1_0000_0040, false);
    assert!(
        !negative_mask.blocks[0]
            .instructions
            .iter()
            .any(|instruction| matches!(instruction.kind, Kind::RotateRightI32Immediate { .. })),
        "must not fuse RotateRightI32Immediate when BitwiseXorI64Immediate mask sets upper 32 bits"
    );

    let negative_unmasked_entry = build_case(0x40, true);
    assert!(
        !negative_unmasked_entry.blocks[0]
            .instructions
            .iter()
            .any(|instruction| matches!(instruction.kind, Kind::RotateRightI32Immediate { .. })),
        "must not fuse RotateRightI32Immediate when normalize_entry_integers is true and EntryParameter(u32) is unmasked"
    );
}
