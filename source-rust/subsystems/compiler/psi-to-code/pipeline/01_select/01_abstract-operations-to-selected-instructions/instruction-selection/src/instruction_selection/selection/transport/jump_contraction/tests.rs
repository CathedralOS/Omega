// Unit tests for jump contraction, branch fusion, fallthrough block ordering,
// fixed-view forwarding, leaf return tail-duplication, and rotate/madd fusion.

fn contract(
    function: &mut SelectedFunction,
    constraints: &selected_instructions::SelectedConstraintKeys,
    catalog: &register_model::PreparedRegisterConstraintCatalog,
) -> Result<(), crate::instruction_selection::SelectedInstructionError> {
    super::contract(function, constraints, catalog, None, None)
}
use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
use selected_instructions::{
    SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunction,
    SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionProvenance, SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator,
};
use semantic_vocabulary::{BlockId, EdgeId, MachineId};

fn jump_inst(
    id: u32,
    key: register_model::RegisterConstraintKey,
    catalog: &register_model::PreparedRegisterConstraintCatalog,
) -> SelectedInstruction {
    let row = crate::instruction_selection::selection::constraints::row(catalog, key)
        .expect("jump constraint row");
    SelectedInstruction {
        id: SelectedInstructionId(id),
        kind: SelectedInstructionKind::Jump,
        constraint: key,
        operands: Default::default(),
        implicit_uses: row.implicit_uses.as_slice().into(),
        implicit_defs: row.implicit_defs.as_slice().into(),
        clobbers: row.clobbers.as_slice().into(),
        provenance: SelectedInstructionProvenance::default(),
    }
}

fn ret_inst(id: u32, key: register_model::RegisterConstraintKey) -> SelectedInstruction {
    SelectedInstruction {
        id: SelectedInstructionId(id),
        kind: SelectedInstructionKind::ReturnUnit,
        constraint: key,
        operands: Default::default(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: SelectedInstructionProvenance::default(),
    }
}

fn jump_edge(target: u32, source_target: u64, edge: u64) -> SelectedSuccessor {
    let psi_edge = EdgeId::new(edge).unwrap();
    SelectedSuccessor {
        role: SelectedSuccessorRole::Semantic,
        psi_edge: Some(psi_edge),
        block: SelectedBlockId(target),
        source_target: BlockId::new(source_target).unwrap(),
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        structural_case: None,
        work: vec![WorkSettlement {
            site: PsiProvenance::Edge(psi_edge),
            units: 1,
        }],
    }
}

#[test]
fn contracts_single_predecessor_jump_chain_preserving_work_and_edges() {
    let env = register_environment::baseline_target_register_environment(
        target::NativeTarget::macos_arm64(),
    )
    .expect("baseline target register environment");
    let constraints = env.selected_keys();
    let keys = &constraints;
    let catalog = env.constraints();
    let blocks = vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Jump {
                instruction: jump_inst(0, keys.jump, catalog),
                successor: jump_edge(1, 2, 10),
            },
        },
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Jump {
                instruction: jump_inst(1, keys.jump, catalog),
                successor: jump_edge(2, 3, 11),
            },
        },
        SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Return {
                instruction: ret_inst(2, keys.return_unit),
                psi_return_edge: EdgeId::new(12).unwrap(),
            },
        },
    ];
    let mut function = SelectedFunction {
        contracts: std::sync::Arc::new(SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            structural: None,
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: Vec::new(),
        }),
        entry_block: SelectedBlockId(0),
        blocks: blocks.into(),
    };

    contract(&mut function, &constraints, catalog).expect("contraction succeeds");

    assert_eq!(function.blocks.len(), 1);
    assert!(function.ids_are_positions());
    let SelectedTerminator::Return { instruction, .. } = &function.blocks[0].terminator else {
        panic!("expected contracted Return terminator");
    };
    assert_eq!(
        instruction.provenance.edges,
        vec![EdgeId::new(10).unwrap(), EdgeId::new(11).unwrap()]
    );
    assert_eq!(instruction.provenance.work.len(), 2);
    assert!(instruction.provenance.work_settles_only_claimed_sites());
}

#[test]
fn threads_short_circuit_boolean_join_and_fuses_trailing_materialized_branch() {
    use operation_operands::values::ValueBinding;
    use selected_instructions::{
        SelectedValueBinding, SelectedValueTransport, VirtualRegister, VirtualRegisterId,
        VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{IntegerValue, ScalarType, ValueId};

    let env = register_environment::baseline_target_register_environment(
        target::NativeTarget::macos_arm64(),
    )
    .expect("baseline target register environment");
    let constraints = env.selected_keys();
    let keys = &constraints;
    let catalog = env.constraints();
    let gpr_class =
        crate::instruction_selection::selection::constraints::row(catalog, keys.copy_i64)
            .unwrap()
            .operands[0]
            .class;
    let inst = |id: u32,
                kind: SelectedInstructionKind,
                key: register_model::RegisterConstraintKey,
                ops: &[VirtualRegisterId]| {
        crate::instruction_selection::selection::constraints::instruction(
            SelectedInstructionId(id),
            kind,
            key,
            ops,
            SelectedInstructionProvenance::default(),
            catalog,
        )
        .unwrap()
    };

    // v0: entry parameter `c`
    // v1: MaterializeI64(1) in E1 (id=2)
    // v2: CopyI64(v1 -> v2) in E1 (id=3)
    // v3: MaterializeBooleanEqual in arm2 (id=6)
    // v4: BlockParameter of J (block 3)
    let v0 = VirtualRegisterId(0);
    let v1 = VirtualRegisterId(1);
    let v2 = VirtualRegisterId(2);
    let v3 = VirtualRegisterId(3);
    let v4 = VirtualRegisterId(4);
    let vregs = vec![
        VirtualRegister {
            id: v0,
            scalar_type: ScalarType::Boolean,
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v1,
            scalar_type: ScalarType::Boolean,
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(2),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v2,
            scalar_type: ScalarType::Boolean,
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(3),
                source_value: ValueId::new(2).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v3,
            scalar_type: ScalarType::Boolean,
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(6),
                source_value: ValueId::new(3).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v4,
            scalar_type: ScalarType::Boolean,
            class: gpr_class,
            origin: VirtualRegisterOrigin::BlockParameter {
                source_value: ValueId::new(4).unwrap(),
                block: SelectedBlockId(3),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];

    let mut e1_to_j = jump_edge(3, 4, 12);
    e1_to_j.role = SelectedSuccessorRole::EdgeTransferContinuation;
    e1_to_j.bindings.push(SelectedValueBinding {
        semantic: ValueBinding {
            parameter: ValueId::new(4).unwrap(),
            argument: ValueId::new(2).unwrap(),
            scalar_type: ScalarType::Boolean,
        },
        transport: SelectedValueTransport::Registers {
            argument: v2,
            parameter: v4,
        },
    });
    let mut arm2_to_j = jump_edge(3, 4, 13);
    arm2_to_j.bindings.push(SelectedValueBinding {
        semantic: ValueBinding {
            parameter: ValueId::new(4).unwrap(),
            argument: ValueId::new(3).unwrap(),
            scalar_type: ScalarType::Boolean,
        },
        transport: SelectedValueTransport::Registers {
            argument: v3,
            parameter: v4,
        },
    });

    let blocks = vec![
        // Block 0 (arm1): cmp c, #32; b.eq E1 (block 1) else arm2 (block 2)
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![inst(
                0,
                SelectedInstructionKind::CompareI64Immediate {
                    immediate: IntegerValue::Unsigned(32),
                },
                keys.compare_i64_immediate,
                &[v0],
            )],
            terminator: SelectedTerminator::ConditionalBranchZero {
                instruction: inst(
                    1,
                    SelectedInstructionKind::ConditionalBranchZero,
                    keys.conditional_branch,
                    &[],
                ),
                when_zero: jump_edge(1, 4, 10),
                when_nonzero: jump_edge(2, 2, 11),
            },
        },
        // Block 1 (E1): EdgeTransfer materializing `true` -> CopyI64 -> Jump J
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::EdgeTransfer {
                edge: EdgeId::new(10).unwrap(),
                target: BlockId::new(4).unwrap(),
            },
            instructions: vec![
                inst(
                    2,
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(1),
                    },
                    keys.materialize_i64,
                    &[v1],
                ),
                inst(
                    3,
                    SelectedInstructionKind::CopyI64,
                    keys.copy_i64,
                    &[v1, v2],
                ),
            ],
            terminator: SelectedTerminator::Jump {
                instruction: jump_inst(4, keys.jump, catalog),
                successor: e1_to_j,
            },
        },
        // Block 2 (arm2): cmp c, #13; cset eq v3; Jump J(v3 -> v4)
        SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![
                inst(
                    5,
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(13),
                    },
                    keys.compare_i64_immediate,
                    &[v0],
                ),
                inst(
                    6,
                    SelectedInstructionKind::MaterializeBooleanEqual,
                    keys.materialize_boolean,
                    &[v3],
                ),
            ],
            terminator: SelectedTerminator::Jump {
                instruction: jump_inst(7, keys.jump, catalog),
                successor: arm2_to_j,
            },
        },
        // Block 3 (J): cmp v4, #0; b.ne T (block 4) else F (block 5)
        SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
            instructions: vec![inst(
                8,
                SelectedInstructionKind::CompareI64Zero,
                keys.compare_i64_zero,
                &[v4],
            )],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: inst(
                    9,
                    SelectedInstructionKind::ConditionalBranchNonZero,
                    keys.conditional_branch,
                    &[],
                ),
                when_nonzero: jump_edge(4, 5, 14),
                when_zero: jump_edge(5, 6, 15),
            },
        },
        // Block 4 (T)
        SelectedBlock {
            id: SelectedBlockId(4),
            origin: SelectedBlockOrigin::Source(BlockId::new(5).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Return {
                instruction: ret_inst(10, keys.return_unit),
                psi_return_edge: EdgeId::new(16).unwrap(),
            },
        },
        // Block 5 (F)
        SelectedBlock {
            id: SelectedBlockId(5),
            origin: SelectedBlockOrigin::Source(BlockId::new(6).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Return {
                instruction: ret_inst(11, keys.return_unit),
                psi_return_edge: EdgeId::new(17).unwrap(),
            },
        },
    ];

    let mut function = SelectedFunction {
        contracts: std::sync::Arc::new(SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            structural: None,
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vregs,
        }),
        entry_block: SelectedBlockId(0),
        blocks: blocks.into(),
    };

    contract(&mut function, &constraints, catalog).expect("contraction succeeds");

    // E1 and J are eliminated; fallthrough ordering places arm1 (0) -> arm2 (1) -> F (2), then T (3).
    assert_eq!(function.blocks.len(), 4);
    assert!(function.ids_are_positions());
    // arm1 jumps straight to T (block 3) with all three edge-work items kept on the taken edge.
    let SelectedTerminator::ConditionalBranchZero {
        instruction: arm1_term,
        when_zero: arm1_taken,
        when_nonzero: arm1_fallthrough,
    } = &function.blocks[0].terminator
    else {
        panic!("expected arm1 ConditionalBranchZero");
    };
    assert_eq!(arm1_taken.block, SelectedBlockId(3));
    assert_eq!(arm1_fallthrough.block, SelectedBlockId(1));
    assert!(arm1_term.provenance.work.is_empty());
    assert_eq!(arm1_taken.work.len(), 3);

    // arm2 fused away MaterializeBooleanEqual + CopyI64 + CompareI64Zero into ConditionalBranchZero.
    assert_eq!(function.blocks[1].instructions.len(), 1);
    assert!(matches!(
        function.blocks[1].instructions[0].kind,
        SelectedInstructionKind::CompareI64Immediate {
            immediate: IntegerValue::Unsigned(13)
        }
    ));
    let SelectedTerminator::ConditionalBranchZero {
        when_zero: arm2_taken,
        when_nonzero: arm2_fallthrough,
        ..
    } = &function.blocks[1].terminator
    else {
        panic!(
            "expected fused arm2 ConditionalBranchZero, got {:?}",
            function.blocks[1].terminator
        );
    };
    assert_eq!(arm2_taken.block, SelectedBlockId(3));
    assert_eq!(arm2_fallthrough.block, SelectedBlockId(2));
    // Dead temporary vregs (v1, v2, v3, v4) were pruned cleanly, leaving only entry parameter v0.
    assert_eq!(function.virtual_registers.len(), 1);
}

#[test]
fn preserves_fallthrough_polarity_and_live_boolean_uses_when_fusing() {
    use operation_operands::values::ValueBinding;
    use selected_instructions::{
        SelectedValueBinding, SelectedValueTransport, VirtualRegister, VirtualRegisterId,
        VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{IntegerValue, ScalarType, ValueId};

    let env = register_environment::baseline_target_register_environment(
        target::NativeTarget::macos_arm64(),
    )
    .expect("baseline target register environment");
    let constraints = env.selected_keys();
    let keys = &constraints;
    let catalog = env.constraints();
    let gpr_class =
        crate::instruction_selection::selection::constraints::row(catalog, keys.copy_i64)
            .unwrap()
            .operands[0]
            .class;
    let inst = |id: u32,
                kind: SelectedInstructionKind,
                key: register_model::RegisterConstraintKey,
                ops: &[VirtualRegisterId]| {
        crate::instruction_selection::selection::constraints::instruction(
            SelectedInstructionId(id),
            kind,
            key,
            ops,
            SelectedInstructionProvenance::default(),
            catalog,
        )
        .unwrap()
    };

    // Case 1 (positive): `x <= 5` with `ConditionalBranchZero` (fallthrough = T)
    // must bump immediate to `6` and invert to `ConditionalBranchU64GreaterOrEqual`
    // so `T` stays in the fallthrough slot (`when_less`).
    let v0 = VirtualRegisterId(0);
    let v1 = VirtualRegisterId(1);
    let mut function = SelectedFunction {
        contracts: std::sync::Arc::new(SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            structural: None,
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vec![
                VirtualRegister {
                    id: v0,
                    scalar_type: ScalarType::Boolean,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v1,
                    scalar_type: ScalarType::Boolean,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(1),
                        source_value: ValueId::new(2).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ],
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    inst(
                        0,
                        SelectedInstructionKind::CompareI64Immediate {
                            immediate: IntegerValue::Unsigned(5),
                        },
                        keys.compare_i64_immediate,
                        &[v0],
                    ),
                    inst(
                        1,
                        SelectedInstructionKind::MaterializeBooleanU64LessOrEqual,
                        keys.materialize_boolean,
                        &[v1],
                    ),
                    inst(
                        2,
                        SelectedInstructionKind::CompareI64Zero,
                        keys.compare_i64_zero,
                        &[v1],
                    ),
                ],
                terminator: SelectedTerminator::ConditionalBranchZero {
                    instruction: inst(
                        3,
                        SelectedInstructionKind::ConditionalBranchZero,
                        keys.conditional_branch,
                        &[],
                    ),
                    when_zero: jump_edge(2, 3, 10),
                    when_nonzero: jump_edge(1, 2, 11),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: ret_inst(4, keys.return_unit),
                    psi_return_edge: EdgeId::new(12).unwrap(),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: ret_inst(5, keys.return_unit),
                    psi_return_edge: EdgeId::new(13).unwrap(),
                },
            },
        ]
        .into(),
    };

    contract(&mut function, &constraints, catalog).expect("contraction succeeds");
    assert!(function.ids_are_positions());
    assert_eq!(function.blocks[0].instructions.len(), 1);
    assert!(matches!(
        function.blocks[0].instructions[0].kind,
        SelectedInstructionKind::CompareI64Immediate {
            immediate: IntegerValue::Unsigned(6)
        }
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
    let v2 = VirtualRegisterId(2);
    let mut live_edge = jump_edge(1, 2, 20);
    live_edge.bindings.push(SelectedValueBinding {
        semantic: ValueBinding {
            parameter: ValueId::new(3).unwrap(),
            argument: ValueId::new(2).unwrap(),
            scalar_type: ScalarType::Boolean,
        },
        transport: SelectedValueTransport::Registers {
            argument: v1,
            parameter: v2,
        },
    });
    let mut live_fn = SelectedFunction {
        contracts: std::sync::Arc::new(SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            structural: None,
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vec![
                VirtualRegister {
                    id: v0,
                    scalar_type: ScalarType::Boolean,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v1,
                    scalar_type: ScalarType::Boolean,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(1),
                        source_value: ValueId::new(2).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v2,
                    scalar_type: ScalarType::Boolean,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::BlockParameter {
                        source_value: ValueId::new(3).unwrap(),
                        block: SelectedBlockId(1),
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ],
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    inst(
                        0,
                        SelectedInstructionKind::CompareI64Immediate {
                            immediate: IntegerValue::Unsigned(7),
                        },
                        keys.compare_i64_immediate,
                        &[v0],
                    ),
                    inst(
                        1,
                        SelectedInstructionKind::MaterializeBooleanEqual,
                        keys.materialize_boolean,
                        &[v1],
                    ),
                    inst(
                        2,
                        SelectedInstructionKind::CompareI64Zero,
                        keys.compare_i64_zero,
                        &[v1],
                    ),
                ],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: inst(
                        3,
                        SelectedInstructionKind::ConditionalBranchNonZero,
                        keys.conditional_branch,
                        &[],
                    ),
                    when_nonzero: live_edge,
                    when_zero: jump_edge(2, 3, 21),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: ret_inst(4, keys.return_unit),
                    psi_return_edge: EdgeId::new(22).unwrap(),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: ret_inst(5, keys.return_unit),
                    psi_return_edge: EdgeId::new(23).unwrap(),
                },
            },
        ]
        .into(),
    };

    contract(&mut live_fn, &constraints, catalog).expect("contraction succeeds");
    assert!(live_fn.ids_are_positions());
    assert_eq!(live_fn.blocks[0].instructions.len(), 2);
    assert_eq!(
        live_fn.blocks[0].instructions[1].kind,
        SelectedInstructionKind::MaterializeBooleanEqual
    );
    assert!(matches!(
        live_fn.blocks[0].terminator,
        SelectedTerminator::ConditionalBranchZero { .. }
    ));
}

#[test]
fn orders_edge_transfer_immediately_after_unconditional_jump_predecessor() {
    use std::sync::Arc;

    let env = register_environment::baseline_target_register_environment(
        target::NativeTarget::macos_arm64(),
    )
    .expect("aarch64 env");
    let constraints = env.selected_keys();
    let keys = &constraints;
    let catalog = env.constraints();

    let branch = |id: u32| {
        crate::instruction_selection::selection::constraints::instruction(
            SelectedInstructionId(id),
            SelectedInstructionKind::ConditionalBranchNonZero,
            keys.conditional_branch,
            &[],
            SelectedInstructionProvenance::default(),
            catalog,
        )
        .expect("branch")
    };

    // Entry (0) branches to Taken (1) or falls through to Fall (2).
    // Taken (1) unconditionally jumps to EdgeTransfer (4) -> Join (3).
    // Fall (2) unconditionally jumps to EdgeTransfer (5) -> Join (3).
    // `edge_transfers::prepare` appends EdgeTransfer blocks (4, 5) at the end,
    // forcing double-hop jumps unless `order_blocks_for_fallthrough` pairs
    // each EdgeTransfer right after its unconditional-jump predecessor.
    let mut e4_succ = jump_edge(3, 4, 14);
    e4_succ.role = SelectedSuccessorRole::EdgeTransferContinuation;
    let mut e5_succ = jump_edge(3, 4, 15);
    e5_succ.role = SelectedSuccessorRole::EdgeTransferContinuation;

    let mut function = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            structural: None,
            structural_block_parameters: Vec::new(),
            outgoing_arguments: Vec::new(),
            local_storage_slots: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: Vec::new(),
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![
            // 0: Entry -> taken=1, fallthrough=2
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: branch(0),
                    when_nonzero: jump_edge(1, 2, 10),
                    when_zero: jump_edge(2, 3, 11),
                },
            },
            // 1: Taken -> Jump -> 4 (EdgeTransfer)
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Jump {
                    instruction: jump_inst(1, keys.jump, catalog),
                    successor: jump_edge(4, 4, 12),
                },
            },
            // 2: Fall -> Jump -> 5 (EdgeTransfer)
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Jump {
                    instruction: jump_inst(2, keys.jump, catalog),
                    successor: jump_edge(5, 4, 13),
                },
            },
            // 3: Join -> Return
            SelectedBlock {
                id: SelectedBlockId(3),
                origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: ret_inst(3, keys.return_unit),
                    psi_return_edge: EdgeId::new(16).unwrap(),
                },
            },
            // 4: EdgeTransfer for Taken
            SelectedBlock {
                id: SelectedBlockId(4),
                origin: SelectedBlockOrigin::EdgeTransfer {
                    edge: EdgeId::new(14).unwrap(),
                    target: BlockId::new(4).unwrap(),
                },
                instructions: Vec::new(),
                terminator: SelectedTerminator::Jump {
                    instruction: jump_inst(4, keys.jump, catalog),
                    successor: e4_succ,
                },
            },
            // 5: EdgeTransfer for Fall
            SelectedBlock {
                id: SelectedBlockId(5),
                origin: SelectedBlockOrigin::EdgeTransfer {
                    edge: EdgeId::new(15).unwrap(),
                    target: BlockId::new(4).unwrap(),
                },
                instructions: Vec::new(),
                terminator: SelectedTerminator::Jump {
                    instruction: jump_inst(5, keys.jump, catalog),
                    successor: e5_succ,
                },
            },
        ]
        .into(),
    };

    assert!(super::order_blocks_for_fallthrough(&mut function));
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
    use register_model::{RegisterOperandAccess, RegisterViewId};
    use selected_instructions::{
        SelectedOperand, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType, ValueId};
    use std::sync::Arc;

    let env = register_environment::baseline_target_register_environment(
        target::NativeTarget::macos_arm64(),
    )
    .expect("aarch64 env");
    let constraints = env.selected_keys();
    let keys = &constraints;
    let catalog = env.constraints();
    let gpr_class =
        crate::instruction_selection::selection::constraints::row(catalog, keys.copy_i64)
            .unwrap()
            .operands[0]
            .class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let fixed_x0 = RegisterViewId(0);
    let fixed_x1 = RegisterViewId(1);

    let build_case = |target_view: RegisterViewId, add_post_use: bool| {
        let v_entry = VirtualRegisterId(0);
        let v_saved = VirtualRegisterId(1);
        let v_arg = VirtualRegisterId(2);
        let v_post = VirtualRegisterId(3);
        let copy_entry = crate::instruction_selection::selection::constraints::instruction(
            SelectedInstructionId(0),
            SelectedInstructionKind::CopyI64,
            keys.copy_i64,
            &[v_entry, v_saved],
            SelectedInstructionProvenance::default(),
            catalog,
        )
        .expect("copy entry");
        let copy_arg = crate::instruction_selection::selection::constraints::instruction(
            SelectedInstructionId(1),
            SelectedInstructionKind::CopyI64,
            keys.copy_i64,
            &[v_saved, v_arg],
            SelectedInstructionProvenance::default(),
            catalog,
        )
        .expect("copy arg");
        // Synthetic call-like fixed-view consumer with a clobber.
        let mut consumer = crate::instruction_selection::selection::constraints::instruction(
            SelectedInstructionId(2),
            SelectedInstructionKind::CopyI64,
            keys.copy_i64,
            &[v_arg, v_post],
            SelectedInstructionProvenance::default(),
            catalog,
        )
        .expect("consumer");
        consumer.operands[0].fixed_view = Some(target_view);
        consumer.clobbers.push(env.physical().model().units[0].id);

        let mut insts = vec![copy_entry, copy_arg, consumer];
        let mut vregs = vec![
            VirtualRegister {
                id: v_entry,
                scalar_type: u64_ty,
                class: gpr_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: Some(fixed_x0),
            },
            VirtualRegister {
                id: v_saved,
                scalar_type: u64_ty,
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(0),
                    source_value: ValueId::new(1).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: v_arg,
                scalar_type: u64_ty,
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(1),
                    source_value: ValueId::new(1).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: v_post,
                scalar_type: u64_ty,
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(2),
                    source_value: ValueId::new(2).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ];
        let ret_id = if add_post_use {
            let v_after = VirtualRegisterId(4);
            let after = crate::instruction_selection::selection::constraints::instruction(
                SelectedInstructionId(3),
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                &[v_saved, v_after],
                SelectedInstructionProvenance::default(),
                catalog,
            )
            .expect("after");
            insts.push(after);
            vregs.push(VirtualRegister {
                id: v_after,
                scalar_type: u64_ty,
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(3),
                    source_value: ValueId::new(3).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            });
            4
        } else {
            3
        };
        let mut ret = ret_inst(ret_id, keys.return_unit);
        ret.operands.push(SelectedOperand {
            operand: 0,
            virtual_register: v_post,
            class: gpr_class,
            access: RegisterOperandAccess::Use,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        });
        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                outgoing_arguments: Vec::new(),
                local_storage_slots: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vregs,
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: insts,
                terminator: SelectedTerminator::Return {
                    instruction: ret,
                    psi_return_edge: EdgeId::new(10).unwrap(),
                },
            }]
            .into(),
        }
    };

    // Positive case (with post-call use of `v_saved`): rewrites `copy_arg` to
    // read `v_entry` directly while keeping `copy_entry` for the post-call use.
    let mut positive = build_case(fixed_x0, true);
    super::forward_fixed_views(&mut positive, env.physical(), None, None);
    assert_eq!(positive.blocks[0].instructions.len(), 4);
    assert_eq!(
        positive.blocks[0].instructions[1].operands[0].virtual_register,
        VirtualRegisterId(0)
    );
    // Post-call copy still reads `v_saved` (clobber stopped forwarding).
    assert_eq!(
        positive.blocks[0].instructions[3].operands[0].virtual_register,
        VirtualRegisterId(1)
    );

    // Positive case (no post-call use): forwards AND drops the dead entry save copy.
    let mut wrapper = build_case(fixed_x0, false);
    super::forward_fixed_views(&mut wrapper, env.physical(), None, None);
    assert!(wrapper.ids_are_positions());
    assert_eq!(wrapper.blocks[0].instructions.len(), 2);
    assert_eq!(
        wrapper.blocks[0].instructions[0].operands[0].virtual_register,
        VirtualRegisterId(0)
    );

    // Negative case: consumer requires a different fixed view (`fixed_x1 != fixed_x0`),
    // so `copy_arg` must keep reading `v_saved`.
    let mut mismatched = build_case(fixed_x1, true);
    super::forward_fixed_views(&mut mismatched, env.physical(), None, None);
    assert_eq!(
        mismatched.blocks[0].instructions[1].operands[0].virtual_register,
        VirtualRegisterId(1)
    );
}

#[test]
fn forward_fixed_views_rewrites_post_call_result_copies_and_respects_unit_clobbers() {
    use register_model::RegisterOperandAccess;
    use selected_instructions::{
        SelectedOperand, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType, ValueId};
    use std::sync::Arc;

    let env =
        register_environment::baseline_target_register_environment(target::NativeTarget::host())
            .expect("baseline target register environment");
    let constraints = env.selected_keys();
    let keys = &constraints;
    let catalog = env.constraints();
    let gpr_class =
        crate::instruction_selection::selection::constraints::row(catalog, keys.copy_i64)
            .expect("copy_i64 row")
            .operands[0]
            .class;
    let class_views = &env
        .physical()
        .model()
        .class(gpr_class)
        .expect("gpr class")
        .views;
    let fixed_x0 = class_views[0];
    let fixed_x1 = class_views[1];
    let x0_unit = env
        .physical()
        .model()
        .view(fixed_x0)
        .expect("x0 view")
        .units[0];
    let x1_unit = env
        .physical()
        .model()
        .view(fixed_x1)
        .expect("x1 view")
        .units[0];
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    // Build a 2-block function where the non-entry block (block 1) executes:
    //   producer: defines v_ret with fixed_view = x0 (e.g. a call result)
    //   save:     v_saved = CopyI64 v_ret
    //   mid:      optional intervening instruction clobbering `mid_clobber`
    //   reload:   v_arg = CopyI64 v_saved
    //   consumer: reads v_arg with fixed_view = target_view
    //   post:     optional post-consumer use of v_saved
    let build_case =
        |target_view, mid_clobber: Option<register_model::RegisterUnitId>, add_post_use: bool| {
            let v_seed = VirtualRegisterId(0);
            let v_ret = VirtualRegisterId(1);
            let v_saved = VirtualRegisterId(2);
            let v_arg = VirtualRegisterId(3);
            let v_post = VirtualRegisterId(4);
            let v_mid = VirtualRegisterId(5);

            let mut producer = crate::instruction_selection::selection::constraints::instruction(
                SelectedInstructionId(1),
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                &[v_seed, v_ret],
                SelectedInstructionProvenance::default(),
                catalog,
            )
            .expect("producer");
            producer.operands[1].fixed_view = Some(fixed_x0);

            let save = crate::instruction_selection::selection::constraints::instruction(
                SelectedInstructionId(2),
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                &[v_ret, v_saved],
                SelectedInstructionProvenance::default(),
                catalog,
            )
            .expect("save");

            let mut mid = crate::instruction_selection::selection::constraints::instruction(
                SelectedInstructionId(3),
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                &[v_seed, v_mid],
                SelectedInstructionProvenance::default(),
                catalog,
            )
            .expect("mid");
            if let Some(unit) = mid_clobber {
                mid.clobbers.push(unit);
            }

            let reload = crate::instruction_selection::selection::constraints::instruction(
                SelectedInstructionId(4),
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                &[v_saved, v_arg],
                SelectedInstructionProvenance::default(),
                catalog,
            )
            .expect("reload");

            let mut consumer = crate::instruction_selection::selection::constraints::instruction(
                SelectedInstructionId(5),
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                &[v_arg, v_post],
                SelectedInstructionProvenance::default(),
                catalog,
            )
            .expect("consumer");
            consumer.operands[0].fixed_view = Some(target_view);
            consumer.clobbers.push(x0_unit);

            let mut insts = vec![producer, save, mid, reload, consumer];
            let mut vregs = vec![
                VirtualRegister {
                    id: v_seed,
                    scalar_type: u64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: Some(fixed_x1),
                },
                VirtualRegister {
                    id: v_ret,
                    scalar_type: u64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(1),
                        source_value: ValueId::new(2).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_saved,
                    scalar_type: u64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(2),
                        source_value: ValueId::new(2).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_arg,
                    scalar_type: u64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(4),
                        source_value: ValueId::new(2).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_post,
                    scalar_type: u64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(5),
                        source_value: ValueId::new(3).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_mid,
                    scalar_type: u64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(3),
                        source_value: ValueId::new(4).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ];

            let ret_id = if add_post_use {
                let v_after = VirtualRegisterId(6);
                let after = crate::instruction_selection::selection::constraints::instruction(
                    SelectedInstructionId(6),
                    SelectedInstructionKind::CopyI64,
                    keys.copy_i64,
                    &[v_saved, v_after],
                    SelectedInstructionProvenance::default(),
                    catalog,
                )
                .expect("after");
                insts.push(after);
                vregs.push(VirtualRegister {
                    id: v_after,
                    scalar_type: u64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(6),
                        source_value: ValueId::new(5).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                });
                7
            } else {
                6
            };

            let mut ret = ret_inst(ret_id, keys.return_unit);
            ret.operands.push(SelectedOperand {
                operand: 0,
                virtual_register: v_post,
                class: gpr_class,
                access: RegisterOperandAccess::Use,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            });

            let entry_jump = SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::Jump,
                constraint: keys.jump,
                operands: Default::default(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            };

            SelectedFunction {
                contracts: Arc::new(SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: Default::default(),
                    structural: None,
                    structural_block_parameters: Vec::new(),
                    outgoing_arguments: Vec::new(),
                    local_storage_slots: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    virtual_registers: vregs,
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![
                    SelectedBlock {
                        id: SelectedBlockId(0),
                        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                        instructions: Vec::new(),
                        terminator: SelectedTerminator::Jump {
                            instruction: entry_jump,
                            successor: jump_edge(1, 2, 1),
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(1),
                        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                        instructions: insts,
                        terminator: SelectedTerminator::Return {
                            instruction: ret,
                            psi_return_edge: EdgeId::new(10).unwrap(),
                        },
                    },
                ]
                .into(),
            }
        };

    // Positive (non-overlapping clobber `x1_unit` + post-call use of `v_saved`):
    // forwards `reload` to read `v_ret` directly while keeping `save`.
    let mut keep_save = build_case(fixed_x0, Some(x1_unit), true);
    super::forward_fixed_views(&mut keep_save, env.physical(), None, None);
    assert_eq!(keep_save.blocks[1].instructions.len(), 6);
    assert_eq!(
        keep_save.blocks[1].instructions[3].operands[0].virtual_register,
        VirtualRegisterId(1)
    );
    assert_eq!(
        keep_save.blocks[1].instructions[5].operands[0].virtual_register,
        VirtualRegisterId(2)
    );

    // Positive (no post-call use of `v_saved`): forwards AND drops the dead `save` copy.
    let mut drop_save = build_case(fixed_x0, Some(x1_unit), false);
    super::forward_fixed_views(&mut drop_save, env.physical(), None, None);
    assert!(drop_save.ids_are_positions());
    assert_eq!(drop_save.blocks[1].instructions.len(), 4);
    assert_eq!(
        drop_save.blocks[1].instructions[2].operands[0].virtual_register,
        VirtualRegisterId(1)
    );

    // Negative (intervening clobber overlaps `x0_unit`): must NOT forward `reload`.
    let mut clobbered = build_case(fixed_x0, Some(x0_unit), true);
    super::forward_fixed_views(&mut clobbered, env.physical(), None, None);
    assert_eq!(
        clobbered.blocks[1].instructions[3].operands[0].virtual_register,
        VirtualRegisterId(2)
    );

    // Negative (consumer expects `fixed_x1 != fixed_x0`): must NOT forward `reload`.
    let mut mismatched = build_case(fixed_x1, None, true);
    super::forward_fixed_views(&mut mismatched, env.physical(), None, None);
    assert_eq!(
        mismatched.blocks[1].instructions[3].operands[0].virtual_register,
        VirtualRegisterId(2)
    );
}

#[test]
fn tail_duplicates_empty_return_in_leaf_function_and_skips_framed_function() {
    use operation_operands::values::ValueBinding;
    use register_model::RegisterOperandAccess;
    use selected_instructions::{
        LocalStorageSlotId, SelectedInstructionProvenanceData, SelectedLocalStorageSlot,
        SelectedOperand, SelectedValueBinding, SelectedValueTransport, VirtualRegister,
        VirtualRegisterId, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{
        IntegerSign, IntegerType, IntegerValue, OperationId, PlaceId, ScalarType, ValueId,
    };
    use std::sync::Arc;

    let env =
        register_environment::baseline_target_register_environment(target::NativeTarget::host())
            .expect("baseline target register environment");
    let constraints = env.selected_keys();
    let keys = &constraints;
    let catalog = env.constraints();
    let gpr_class =
        crate::instruction_selection::selection::constraints::row(catalog, keys.copy_i64)
            .unwrap()
            .operands[0]
            .class;
    let inst = |id: u32,
                kind: SelectedInstructionKind,
                key: register_model::RegisterConstraintKey,
                ops: &[VirtualRegisterId]| {
        crate::instruction_selection::selection::constraints::instruction(
            SelectedInstructionId(id),
            kind,
            key,
            ops,
            SelectedInstructionProvenance::default(),
            catalog,
        )
        .unwrap()
    };
    let i64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());

    let build_case = |has_local_slot: bool| -> SelectedFunction {
        let b0 = SelectedBlockId(0);
        let b1 = SelectedBlockId(1);
        let b2 = SelectedBlockId(2);
        let b3 = SelectedBlockId(3);

        let v_in = VirtualRegisterId(0);
        let v_c1 = VirtualRegisterId(1);
        let v_c0 = VirtualRegisterId(2);
        let v_param = VirtualRegisterId(3);
        let v_ret = VirtualRegisterId(4);

        let vregs = vec![
            VirtualRegister {
                id: v_in,
                scalar_type: i64_scalar,
                class: gpr_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    parameter_index: 0,
                    source_value: ValueId::new(1).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: v_c1,
                scalar_type: i64_scalar,
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(2),
                    source_value: ValueId::new(2).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: v_c0,
                scalar_type: i64_scalar,
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(4),
                    source_value: ValueId::new(3).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: v_param,
                scalar_type: i64_scalar,
                class: gpr_class,
                origin: VirtualRegisterOrigin::BlockParameter {
                    block: b3,
                    parameter_index: 0,
                    source_value: ValueId::new(4).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: v_ret,
                scalar_type: i64_scalar,
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(6),
                    source_value: ValueId::new(4).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ];

        let cmp_zero = inst(
            0,
            SelectedInstructionKind::CompareI64Zero,
            keys.compare_i64_zero,
            &[v_in],
        );
        let branch = inst(
            1,
            SelectedInstructionKind::ConditionalBranchZero,
            keys.conditional_branch,
            &[],
        );
        let mat1 = inst(
            2,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(1),
            },
            keys.materialize_i64,
            &[v_c1],
        );
        let jmp1 = jump_inst(3, keys.jump, catalog);
        let mat0 = inst(
            4,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(0),
            },
            keys.materialize_i64,
            &[v_c0],
        );
        let jmp0 = jump_inst(5, keys.jump, catalog);
        let copy_ret = inst(
            6,
            SelectedInstructionKind::CopyI64,
            keys.copy_i64,
            &[v_param, v_ret],
        );
        let ret_edge = EdgeId::new(30).unwrap();
        let ret = SelectedInstruction {
            id: SelectedInstructionId(7),
            kind: SelectedInstructionKind::ReturnScalar,
            constraint: keys.return_i64,
            operands: (vec![SelectedOperand {
                operand: 0,
                virtual_register: v_ret,
                class: gpr_class,
                access: RegisterOperandAccess::Use,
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
                    edges: vec![ret_edge],
                    work: vec![WorkSettlement {
                        site: PsiProvenance::Edge(ret_edge),
                        units: 1,
                    }],
                    ..Default::default()
                },
            ),
        };

        let make_join_succ = |edge_id: u64, arg_val: u64, arg_vreg: VirtualRegisterId| {
            let mut succ = jump_edge(3, 4, edge_id);
            succ.bindings.push(SelectedValueBinding {
                semantic: ValueBinding {
                    parameter: ValueId::new(4).unwrap(),
                    argument: ValueId::new(arg_val).unwrap(),
                    scalar_type: i64_scalar,
                },
                transport: SelectedValueTransport::Registers {
                    argument: arg_vreg,
                    parameter: v_param,
                },
            });
            succ
        };

        let local_storage_slots = if has_local_slot {
            vec![SelectedLocalStorageSlot {
                id: LocalStorageSlotId::Structural {
                    operation: OperationId::new(1).unwrap(),
                    place: PlaceId::new(1).unwrap(),
                },
                byte_size: 16,
                alignment: 8,
                reason: selected_instructions::StackSlotReason::for_test_slot(
                    LocalStorageSlotId::Structural {
                        operation: OperationId::new(1).unwrap(),
                        place: PlaceId::new(1).unwrap(),
                    },
                ),
            }]
        } else {
            Vec::new()
        };

        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                outgoing_arguments: Vec::new(),
                local_storage_slots,
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vregs,
            }),
            entry_block: b0,
            blocks: vec![
                SelectedBlock {
                    id: b0,
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![cmp_zero],
                    terminator: SelectedTerminator::ConditionalBranchZero {
                        instruction: branch,
                        when_zero: SelectedSuccessor {
                            block: b1,
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(EdgeId::new(10).unwrap()),
                            source_target: BlockId::new(2).unwrap(),
                            bindings: Vec::new(),
                            structural_bindings: Vec::new(),
                            structural_case: None,
                            work: Vec::new(),
                        },
                        when_nonzero: SelectedSuccessor {
                            block: b2,
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(EdgeId::new(11).unwrap()),
                            source_target: BlockId::new(3).unwrap(),
                            bindings: Vec::new(),
                            structural_bindings: Vec::new(),
                            structural_case: None,
                            work: Vec::new(),
                        },
                    },
                },
                SelectedBlock {
                    id: b1,
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: vec![mat1],
                    terminator: SelectedTerminator::Jump {
                        instruction: jmp1,
                        successor: make_join_succ(20, 2, v_c1),
                    },
                },
                SelectedBlock {
                    id: b2,
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: vec![mat0],
                    terminator: SelectedTerminator::Jump {
                        instruction: jmp0,
                        successor: make_join_succ(21, 3, v_c0),
                    },
                },
                SelectedBlock {
                    id: b3,
                    origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                    instructions: vec![copy_ret],
                    terminator: SelectedTerminator::Return {
                        instruction: ret,
                        psi_return_edge: ret_edge,
                    },
                },
            ]
            .into(),
        }
    };

    // Positive: frameless leaf function duplicates the shared `[CopyI64, ReturnScalar]`
    // block directly into both arms, eliminates the dead join block and its BlockParameter,
    // and preserves work provenance on every surviving return.
    let mut leaf = build_case(false);
    contract(&mut leaf, &constraints, catalog).expect("leaf contraction succeeds");
    assert!(leaf.ids_are_positions());
    assert_eq!(leaf.blocks.len(), 3);
    for arm in leaf.blocks.iter().skip(1) {
        let SelectedTerminator::Return { instruction, .. } = &arm.terminator else {
            panic!("expected arm to end directly in Return");
        };
        assert_eq!(instruction.kind, SelectedInstructionKind::ReturnScalar);
        assert!(instruction.provenance.work_settles_only_claimed_sites());
        assert_eq!(instruction.provenance.work.len(), 2);
    }

    // Negative: function with local storage keeps the shared return block so
    // epilogue code is not duplicated.
    let mut framed = build_case(true);
    contract(&mut framed, &constraints, catalog).expect("framed contraction succeeds");
    assert!(framed.ids_are_positions());
    assert_eq!(framed.blocks.len(), 4);
}

#[test]
fn fuse_compare_zero_branches_fuses_on_aarch64_and_skips_nonzero_or_x86_64() {
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedConstraintKeys,
        SelectedFunction, SelectedFunctionContracts, SelectedInstructionId,
        SelectedInstructionKind, SelectedInstructionProvenance, SelectedInstructionProvenanceData,
        SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator, VirtualRegister,
        VirtualRegisterId, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, IntegerValue, MachineId, ScalarType, ValueId,
    };
    use std::sync::Arc;
    use target::NativeTarget;

    let build = |target: NativeTarget,
                 cmp_kind: SelectedInstructionKind,
                 branch_on_zero: bool|
     -> (
        SelectedFunction,
        SelectedConstraintKeys,
        register_model::PreparedRegisterConstraintCatalog,
    ) {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let catalog = env.constraints().clone();
        let keys = env.selected_keys();
        let constraints = keys.clone();
        let gpr_class = super::row(&catalog, keys.copy_i64).unwrap().operands[0].class;
        let i64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let v_in = VirtualRegisterId(0);
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "test dispatches over full 595+ variant SelectedInstructionKind ISA catalog"
        )]
        let cmp_key = match cmp_kind {
            SelectedInstructionKind::CompareI64Zero => keys.compare_i64_zero,
            SelectedInstructionKind::CompareI64Immediate { .. } => keys.compare_i64_immediate,
            _ => unreachable!(),
        };
        let cmp = crate::instruction_selection::selection::constraints::instruction(
            SelectedInstructionId(0),
            cmp_kind,
            cmp_key,
            &[v_in],
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                values: vec![ValueId::new(1).unwrap()],
                ..Default::default()
            }),
            &catalog,
        )
        .unwrap();
        let branch_inst = crate::instruction_selection::selection::constraints::instruction(
            SelectedInstructionId(1),
            if branch_on_zero {
                SelectedInstructionKind::ConditionalBranchZero
            } else {
                SelectedInstructionKind::ConditionalBranchNonZero
            },
            keys.conditional_branch,
            &[],
            SelectedInstructionProvenance::default(),
            &catalog,
        )
        .unwrap();
        let succ = |blk: u32, edge: u64, src_blk: u64| SelectedSuccessor {
            block: SelectedBlockId(blk),
            role: SelectedSuccessorRole::Semantic,
            psi_edge: Some(EdgeId::new(edge).unwrap()),
            source_target: BlockId::new(src_blk).unwrap(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        };
        let ret_inst = |id: u32| {
            crate::instruction_selection::selection::constraints::instruction(
                SelectedInstructionId(id),
                SelectedInstructionKind::ReturnUnit,
                keys.return_unit,
                &[],
                SelectedInstructionProvenance::default(),
                &catalog,
            )
            .unwrap()
        };
        let terminator = if branch_on_zero {
            SelectedTerminator::ConditionalBranchZero {
                instruction: branch_inst,
                when_zero: succ(1, 10, 2),
                when_nonzero: succ(2, 11, 3),
            }
        } else {
            SelectedTerminator::ConditionalBranch {
                instruction: branch_inst,
                when_nonzero: succ(1, 10, 2),
                when_zero: succ(2, 11, 3),
            }
        };
        let func = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                outgoing_arguments: Vec::new(),
                local_storage_slots: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![VirtualRegister {
                    id: v_in,
                    scalar_type: i64_scalar,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        parameter_index: 0,
                        source_value: ValueId::new(1).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                }],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![cmp],
                    terminator,
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: ret_inst(2),
                        psi_return_edge: EdgeId::new(12).unwrap(),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: ret_inst(3),
                        psi_return_edge: EdgeId::new(13).unwrap(),
                    },
                },
            ]
            .into(),
        };
        (func, constraints, catalog)
    };

    // Positive 1: AArch64 CompareI64Zero + ConditionalBranchZero -> BranchIfZeroI64 (cbz).
    let (mut cbz_fn, c, cat) = build(
        NativeTarget::macos_arm64(),
        SelectedInstructionKind::CompareI64Zero,
        true,
    );
    super::fuse_compare_zero_branches(&mut cbz_fn, &c, &cat).unwrap();
    assert!(cbz_fn.blocks[0].instructions.is_empty());
    let SelectedTerminator::ConditionalBranchZero { instruction, .. } =
        &cbz_fn.blocks[0].terminator
    else {
        panic!("expected ConditionalBranchZero");
    };
    assert_eq!(instruction.kind, SelectedInstructionKind::BranchIfZeroI64);
    assert_eq!(instruction.operands.len(), 1);
    assert_eq!(
        instruction.operands[0].virtual_register,
        VirtualRegisterId(0)
    );
    assert_eq!(instruction.constraint, c.branch_if_zero.unwrap());
    let expected_row = super::row(&cat, c.branch_if_zero.unwrap()).unwrap();
    assert_eq!(instruction.implicit_uses, expected_row.implicit_uses);
    assert_eq!(instruction.implicit_defs, expected_row.implicit_defs);
    assert_eq!(instruction.clobbers, expected_row.clobbers);

    // Positive 2: AArch64 CompareI64Immediate(0) + ConditionalBranchNonZero -> BranchIfNonZeroI64 (cbnz).
    let (mut cbnz_fn, c, cat) = build(
        NativeTarget::macos_arm64(),
        SelectedInstructionKind::CompareI64Immediate {
            immediate: IntegerValue::Unsigned(0),
        },
        false,
    );
    super::fuse_compare_zero_branches(&mut cbnz_fn, &c, &cat).unwrap();
    assert!(cbnz_fn.blocks[0].instructions.is_empty());
    let SelectedTerminator::ConditionalBranch { instruction, .. } = &cbnz_fn.blocks[0].terminator
    else {
        panic!("expected ConditionalBranch");
    };
    assert_eq!(
        instruction.kind,
        SelectedInstructionKind::BranchIfNonZeroI64
    );
    assert_eq!(instruction.operands.len(), 1);

    // Negative 1: AArch64 CompareI64Immediate(5) must not fuse.
    let (mut nonzero_fn, c, cat) = build(
        NativeTarget::macos_arm64(),
        SelectedInstructionKind::CompareI64Immediate {
            immediate: IntegerValue::Unsigned(5),
        },
        true,
    );
    super::fuse_compare_zero_branches(&mut nonzero_fn, &c, &cat).unwrap();
    assert_eq!(nonzero_fn.blocks[0].instructions.len(), 1);
    assert_eq!(
        selected_instructions::terminator_instruction(&nonzero_fn.blocks[0].terminator).kind,
        SelectedInstructionKind::ConditionalBranchZero
    );

    // Negative 2: x86-64 has no branch_if_zero key so CompareI64Zero stays untouched.
    let (mut x86_fn, c, cat) = build(
        NativeTarget::linux_x64(),
        SelectedInstructionKind::CompareI64Zero,
        true,
    );
    super::fuse_compare_zero_branches(&mut x86_fn, &c, &cat).unwrap();
    assert_eq!(x86_fn.blocks[0].instructions.len(), 1);
    assert_eq!(
        selected_instructions::terminator_instruction(&x86_fn.blocks[0].terminator).kind,
        SelectedInstructionKind::ConditionalBranchZero
    );
}

#[test]
fn fuse_multiply_add_fuses_single_use_on_aarch64_and_skips_multi_use_or_x86_64() {
    use selected_instructions::{
        SelectedFunctionContracts, SelectedInstructionProvenance, VirtualRegister,
        VirtualRegisterId, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ScalarType, ValueId,
    };
    use std::sync::Arc;
    use target::NativeTarget;

    let build = |target: NativeTarget, extra_prod_use: bool| {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let catalog = env.constraints().clone();
        let keys = env.selected_keys();
        let constraints = keys.clone();
        let gpr_class = super::row(&catalog, keys.copy_i64).unwrap().operands[0].class;
        let i64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let v = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
            id: VirtualRegisterId(id),
            scalar_type: i64_scalar,
            class: gpr_class,
            origin,
            definition_site: None,
            entry_fixed_view: None,
        };
        let mul = crate::instruction_selection::selection::constraints::instruction(
            SelectedInstructionId(0),
            SelectedInstructionKind::WrappingMultiplyI64,
            keys.multiply_i64,
            &[
                VirtualRegisterId(0),
                VirtualRegisterId(1),
                VirtualRegisterId(3),
            ],
            SelectedInstructionProvenance::default(),
            &catalog,
        )
        .unwrap();
        let add = crate::instruction_selection::selection::constraints::instruction(
            SelectedInstructionId(1),
            SelectedInstructionKind::WrappingAddI64,
            keys.add_i64,
            &[
                VirtualRegisterId(2),
                VirtualRegisterId(3),
                VirtualRegisterId(4),
            ],
            SelectedInstructionProvenance::default(),
            &catalog,
        )
        .unwrap();
        let mut instructions = vec![mul, add];
        let mut virtual_registers = vec![
            v(
                0,
                VirtualRegisterOrigin::EntryParameter {
                    parameter_index: 0,
                    source_value: ValueId::new(1).unwrap(),
                },
            ),
            v(
                1,
                VirtualRegisterOrigin::EntryParameter {
                    parameter_index: 1,
                    source_value: ValueId::new(2).unwrap(),
                },
            ),
            v(
                2,
                VirtualRegisterOrigin::EntryParameter {
                    parameter_index: 2,
                    source_value: ValueId::new(3).unwrap(),
                },
            ),
            v(
                3,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(0),
                    operand: 2,
                },
            ),
            v(
                4,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(1),
                    operand: 2,
                },
            ),
        ];
        if extra_prod_use {
            let add2 = crate::instruction_selection::selection::constraints::instruction(
                SelectedInstructionId(2),
                SelectedInstructionKind::WrappingAddI64,
                keys.add_i64,
                &[
                    VirtualRegisterId(4),
                    VirtualRegisterId(3),
                    VirtualRegisterId(5),
                ],
                SelectedInstructionProvenance::default(),
                &catalog,
            )
            .unwrap();
            instructions.push(add2);
            virtual_registers.push(v(
                5,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(2),
                    operand: 2,
                },
            ));
        }
        let ret_reg = VirtualRegisterId(if extra_prod_use { 5 } else { 4 });
        let ret_inst = crate::instruction_selection::selection::constraints::instruction(
            SelectedInstructionId(instructions.len() as u32),
            SelectedInstructionKind::ReturnScalar,
            keys.return_i64,
            &[ret_reg],
            SelectedInstructionProvenance::default(),
            &catalog,
        )
        .unwrap();
        let func = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                outgoing_arguments: Vec::new(),
                local_storage_slots: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers,
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions,
                terminator: SelectedTerminator::Return {
                    instruction: ret_inst,
                    psi_return_edge: EdgeId::new(10).unwrap(),
                },
            }]
            .into(),
        };
        (func, constraints, catalog)
    };

    // Positive: AArch64 single-use mul + add -> MultiplyAddI64 (madd).
    let (mut fused, c, cat) = build(NativeTarget::macos_arm64(), false);
    super::fuse_multiply_add(&mut fused, &c, &cat, None).unwrap();
    assert_eq!(fused.blocks[0].instructions.len(), 1);
    let inst = &fused.blocks[0].instructions[0];
    assert_eq!(inst.kind, SelectedInstructionKind::MultiplyAddI64);
    assert_eq!(inst.constraint, c.multiply_add_i64.unwrap());
    assert_eq!(inst.operands.len(), 4);
    assert_eq!(inst.operands[0].virtual_register, VirtualRegisterId(0));
    assert_eq!(inst.operands[1].virtual_register, VirtualRegisterId(1));
    assert_eq!(inst.operands[2].virtual_register, VirtualRegisterId(2));

    // Negative 1: AArch64 multi-use product must stay unfused.
    let (mut multi_use, c, cat) = build(NativeTarget::macos_arm64(), true);
    super::fuse_multiply_add(&mut multi_use, &c, &cat, None).unwrap();
    assert_eq!(multi_use.blocks[0].instructions.len(), 3);
    assert_eq!(
        multi_use.blocks[0].instructions[0].kind,
        SelectedInstructionKind::WrappingMultiplyI64
    );

    // Negative 2: x86-64 has no multiply_add_i64 key so mul + add stays unfused.
    let (mut x86_fn, c, cat) = build(NativeTarget::linux_x64(), false);
    super::fuse_multiply_add(&mut x86_fn, &c, &cat, None).unwrap();
    assert_eq!(x86_fn.blocks[0].instructions.len(), 2);
    assert_eq!(
        x86_fn.blocks[0].instructions[0].kind,
        SelectedInstructionKind::WrappingMultiplyI64
    );
}

#[test]
fn promotes_surviving_threaded_edge_transfer_to_source_and_skips_case_dispatch_fusion() {
    use operation_operands::values::ValueBinding;
    use selected_instructions::{
        SelectedValueBinding, SelectedValueTransport, VirtualRegister, VirtualRegisterId,
        VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarType, ValueId};

    let env = register_environment::baseline_target_register_environment(
        target::NativeTarget::macos_arm64(),
    )
    .expect("baseline target register environment");
    let constraints = env.selected_keys();
    let keys = &constraints;
    let catalog = env.constraints();
    let gpr_class =
        crate::instruction_selection::selection::constraints::row(catalog, keys.copy_i64)
            .unwrap()
            .operands[0]
            .class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let inst = |id: u32,
                kind: SelectedInstructionKind,
                key: register_model::RegisterConstraintKey,
                ops: &[VirtualRegisterId]| {
        crate::instruction_selection::selection::constraints::instruction(
            SelectedInstructionId(id),
            kind,
            key,
            ops,
            SelectedInstructionProvenance::default(),
            catalog,
        )
        .unwrap()
    };
    let ret_inst = |id: u32| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind: SelectedInstructionKind::ReturnUnit,
        constraint: keys.return_unit,
        operands: Default::default(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let jump_edge = |block: u32, src: u64, edge: u64| SelectedSuccessor {
        role: SelectedSuccessorRole::Semantic,
        psi_edge: Some(EdgeId::new(edge).unwrap()),
        block: SelectedBlockId(block),
        source_target: BlockId::new(src).unwrap(),
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        structural_case: None,
        work: Vec::new(),
    };

    // Part 1: EdgeTransfer E1 threads through boolean join J onto T, which carries a live
    // BlockParameter binding so BypassEmptyBranchEdge cannot delete E1. Surviving E1 must be
    // promoted from EdgeTransfer to Source(target) so validate_transports accepts its Semantic jump.
    let (v0, v1, v2, v3, v4, v5) = (
        VirtualRegisterId(0),
        VirtualRegisterId(1),
        VirtualRegisterId(2),
        VirtualRegisterId(3),
        VirtualRegisterId(4),
        VirtualRegisterId(5),
    );
    let vregs = vec![
        VirtualRegister {
            id: v0,
            scalar_type: u64_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v1,
            scalar_type: ScalarType::Boolean,
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(2),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v2,
            scalar_type: ScalarType::Boolean,
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(3),
                source_value: ValueId::new(2).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v3,
            scalar_type: ScalarType::Boolean,
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(6),
                source_value: ValueId::new(3).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v4,
            scalar_type: ScalarType::Boolean,
            class: gpr_class,
            origin: VirtualRegisterOrigin::BlockParameter {
                source_value: ValueId::new(4).unwrap(),
                block: SelectedBlockId(3),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v5,
            scalar_type: u64_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::BlockParameter {
                source_value: ValueId::new(5).unwrap(),
                block: SelectedBlockId(4),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];
    let mut e1_to_j = jump_edge(3, 4, 10);
    e1_to_j.role = SelectedSuccessorRole::EdgeTransferContinuation;
    e1_to_j.bindings.push(SelectedValueBinding {
        semantic: ValueBinding {
            parameter: ValueId::new(4).unwrap(),
            argument: ValueId::new(2).unwrap(),
            scalar_type: ScalarType::Boolean,
        },
        transport: SelectedValueTransport::Registers {
            argument: v2,
            parameter: v4,
        },
    });
    let mut arm2_to_j = jump_edge(3, 4, 13);
    arm2_to_j.bindings.push(SelectedValueBinding {
        semantic: ValueBinding {
            parameter: ValueId::new(4).unwrap(),
            argument: ValueId::new(3).unwrap(),
            scalar_type: ScalarType::Boolean,
        },
        transport: SelectedValueTransport::Registers {
            argument: v3,
            parameter: v4,
        },
    });
    let mut j_to_t = jump_edge(4, 5, 14);
    j_to_t.bindings.push(SelectedValueBinding {
        semantic: ValueBinding {
            parameter: ValueId::new(5).unwrap(),
            argument: ValueId::new(1).unwrap(),
            scalar_type: u64_ty,
        },
        transport: SelectedValueTransport::Registers {
            argument: v0,
            parameter: v5,
        },
    });
    let mut func = SelectedFunction {
        contracts: std::sync::Arc::new(SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            structural: None,
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vregs,
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![inst(
                    0,
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(32),
                    },
                    keys.compare_i64_immediate,
                    &[v0],
                )],
                terminator: SelectedTerminator::ConditionalBranchZero {
                    instruction: inst(
                        1,
                        SelectedInstructionKind::ConditionalBranchZero,
                        keys.conditional_branch,
                        &[],
                    ),
                    when_zero: jump_edge(1, 4, 10),
                    when_nonzero: jump_edge(2, 2, 11),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::EdgeTransfer {
                    edge: EdgeId::new(10).unwrap(),
                    target: BlockId::new(4).unwrap(),
                },
                instructions: vec![
                    inst(
                        2,
                        SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Unsigned(1),
                        },
                        keys.materialize_i64,
                        &[v1],
                    ),
                    inst(
                        3,
                        SelectedInstructionKind::CopyI64,
                        keys.copy_i64,
                        &[v1, v2],
                    ),
                ],
                terminator: SelectedTerminator::Jump {
                    instruction: jump_inst(4, keys.jump, catalog),
                    successor: e1_to_j,
                },
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: vec![
                    inst(
                        5,
                        SelectedInstructionKind::CompareI64Immediate {
                            immediate: IntegerValue::Unsigned(13),
                        },
                        keys.compare_i64_immediate,
                        &[v0],
                    ),
                    inst(
                        6,
                        SelectedInstructionKind::MaterializeBooleanEqual,
                        keys.materialize_boolean,
                        &[v3],
                    ),
                ],
                terminator: SelectedTerminator::Jump {
                    instruction: jump_inst(7, keys.jump, catalog),
                    successor: arm2_to_j,
                },
            },
            SelectedBlock {
                id: SelectedBlockId(3),
                origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                instructions: vec![inst(
                    8,
                    SelectedInstructionKind::CompareI64Zero,
                    keys.compare_i64_zero,
                    &[v4],
                )],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: inst(
                        9,
                        SelectedInstructionKind::ConditionalBranchNonZero,
                        keys.conditional_branch,
                        &[],
                    ),
                    when_nonzero: j_to_t,
                    when_zero: jump_edge(5, 6, 15),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(4),
                origin: SelectedBlockOrigin::Source(BlockId::new(5).unwrap()),
                instructions: vec![inst(
                    12,
                    SelectedInstructionKind::CompareI64Zero,
                    keys.compare_i64_zero,
                    &[v5],
                )],
                terminator: SelectedTerminator::Return {
                    instruction: ret_inst(10),
                    psi_return_edge: EdgeId::new(16).unwrap(),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(5),
                origin: SelectedBlockOrigin::Source(BlockId::new(6).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: ret_inst(11),
                    psi_return_edge: EdgeId::new(17).unwrap(),
                },
            },
        ]
        .into(),
    };
    contract(&mut func, &constraints, catalog).expect("contraction succeeds");
    for block in func.blocks.iter() {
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
        func.blocks.iter().any(|b| {
            b.origin == SelectedBlockOrigin::Source(BlockId::new(4).unwrap())
                && matches!(
                    &b.terminator,
                    SelectedTerminator::Jump { successor, .. }
                        if successor.role == SelectedSuccessorRole::Semantic
                            && !successor.bindings.is_empty()
                )
        }),
        "threaded E1 block with live target bindings must survive as Source(4)"
    );

    // Part 2: fuse_materialized_boolean_branches must not fuse a CaseDispatchContinuation branch
    // into ConditionalBranchU64LessThan.
    let mut cd_edge = jump_edge(2, 1, 12);
    cd_edge.role = SelectedSuccessorRole::CaseDispatchContinuation;
    let mut cd_fn = SelectedFunction {
        contracts: std::sync::Arc::new(SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            structural: None,
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vec![
                VirtualRegister {
                    id: v0,
                    scalar_type: u64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v1,
                    scalar_type: ScalarType::Boolean,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(1),
                        source_value: ValueId::new(2).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ],
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    inst(
                        0,
                        SelectedInstructionKind::CompareI64Immediate {
                            immediate: IntegerValue::Unsigned(5),
                        },
                        keys.compare_i64_immediate,
                        &[v0],
                    ),
                    inst(
                        1,
                        SelectedInstructionKind::MaterializeBooleanU64LessThan,
                        keys.materialize_boolean,
                        &[v1],
                    ),
                    inst(
                        2,
                        SelectedInstructionKind::CompareI64Zero,
                        keys.compare_i64_zero,
                        &[v1],
                    ),
                ],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: inst(
                        3,
                        SelectedInstructionKind::ConditionalBranchNonZero,
                        keys.conditional_branch,
                        &[],
                    ),
                    when_nonzero: jump_edge(1, 2, 11),
                    when_zero: cd_edge,
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: ret_inst(4),
                    psi_return_edge: EdgeId::new(13).unwrap(),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::CaseDispatch {
                    source: BlockId::new(1).unwrap(),
                    case_ordinal: 1,
                },
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: ret_inst(5),
                    psi_return_edge: EdgeId::new(14).unwrap(),
                },
            },
        ]
        .into(),
    };
    contract(&mut cd_fn, &constraints, catalog).expect("contraction succeeds");
    assert!(
        matches!(
            cd_fn.blocks[0].terminator,
            SelectedTerminator::ConditionalBranch { .. }
        ),
        "CaseDispatchContinuation branch must remain ConditionalBranch: {:?}",
        cd_fn.blocks[0].terminator
    );
}

#[test]
fn fuses_complementary_shifts_into_rotate_right_and_skips_invalid_forms() {
    use selected_instructions::{
        SelectedFunctionContracts, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType, ValueId};
    use std::sync::Arc;
    use target::NativeTarget;

    let build = |native: NativeTarget,
                 shl: u8,
                 shr: u8,
                 signed_shr: bool,
                 combiner: SelectedInstructionKind| {
        let env = register_environment::baseline_target_register_environment(native).unwrap();
        let catalog = env.constraints().clone();
        let keys = env.selected_keys();
        let constraints = keys.clone();
        let gpr_class = super::row(&catalog, keys.copy_i64).unwrap().operands[0].class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let v = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
            id: VirtualRegisterId(id),
            scalar_type: u64_ty,
            class: gpr_class,
            origin,
            definition_site: None,
            entry_fixed_view: None,
        };
        let i0 = crate::instruction_selection::selection::constraints::instruction(
            SelectedInstructionId(0),
            SelectedInstructionKind::ShiftLeftI64Immediate { shift: shl },
            keys.extend_integer_word,
            &[VirtualRegisterId(0), VirtualRegisterId(1)],
            SelectedInstructionProvenance::default(),
            &catalog,
        )
        .unwrap();
        let shr_kind = if signed_shr {
            SelectedInstructionKind::ShiftRightI64Immediate { shift: shr }
        } else {
            SelectedInstructionKind::ShiftRightU64Immediate { shift: shr }
        };
        let i1 = crate::instruction_selection::selection::constraints::instruction(
            SelectedInstructionId(1),
            shr_kind,
            keys.extend_integer_word,
            &[VirtualRegisterId(0), VirtualRegisterId(2)],
            SelectedInstructionProvenance::default(),
            &catalog,
        )
        .unwrap();
        #[allow(
            clippy::wildcard_enum_match_arm,
            reason = "test dispatches over full 595+ variant SelectedInstructionKind ISA catalog"
        )]
        let comb_key = match combiner {
            SelectedInstructionKind::WrappingAddI64 => keys.add_i64,
            _ => keys.subtract_i64,
        };
        let i2 = crate::instruction_selection::selection::constraints::instruction(
            SelectedInstructionId(2),
            combiner,
            comb_key,
            &[
                VirtualRegisterId(1),
                VirtualRegisterId(2),
                VirtualRegisterId(3),
            ],
            SelectedInstructionProvenance::default(),
            &catalog,
        )
        .unwrap();
        let ret = crate::instruction_selection::selection::constraints::instruction(
            SelectedInstructionId(3),
            SelectedInstructionKind::ReturnScalar,
            keys.return_i64,
            &[VirtualRegisterId(3)],
            SelectedInstructionProvenance::default(),
            &catalog,
        )
        .unwrap();
        let func = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                outgoing_arguments: Vec::new(),
                local_storage_slots: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![
                    v(
                        0,
                        VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(1).unwrap(),
                            parameter_index: 0,
                        },
                    ),
                    v(
                        1,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(0),
                            operand: 1,
                        },
                    ),
                    v(
                        2,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(1),
                            operand: 1,
                        },
                    ),
                    v(
                        3,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(2),
                            operand: 2,
                        },
                    ),
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![i0, i1, i2],
                terminator: SelectedTerminator::Return {
                    instruction: ret,
                    psi_return_edge: EdgeId::new(10).unwrap(),
                },
            }]
            .into(),
        };
        (func, constraints, catalog)
    };

    for native in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        for combiner in [
            SelectedInstructionKind::BitwiseOrI64,
            SelectedInstructionKind::BitwiseXorI64,
            SelectedInstructionKind::WrappingAddI64,
        ] {
            let (mut func, c, cat) = build(native, 13, 51, false, combiner);
            super::fuse_rotate_right(&mut func, &c, &cat, None).unwrap();
            assert_eq!(func.blocks[0].instructions.len(), 1);
            assert_eq!(
                func.blocks[0].instructions[0].kind,
                SelectedInstructionKind::RotateRightI64Immediate { shift: 51 }
            );
            assert_eq!(
                func.blocks[0].instructions[0].operands[0].virtual_register,
                VirtualRegisterId(0)
            );
        }

        // Negative 1: non-complementary shifts (13 + 50 != 64) stay unfused.
        let (mut bad_sum, c, cat) =
            build(native, 13, 50, false, SelectedInstructionKind::BitwiseOrI64);
        super::fuse_rotate_right(&mut bad_sum, &c, &cat, None).unwrap();
        assert_eq!(bad_sum.blocks[0].instructions.len(), 3);

        // Negative 2: arithmetic right shift (sign-extending) must never fuse into rotate.
        let (mut arith_shr, c, cat) =
            build(native, 13, 51, true, SelectedInstructionKind::BitwiseOrI64);
        super::fuse_rotate_right(&mut arith_shr, &c, &cat, None).unwrap();
        assert_eq!(arith_shr.blocks[0].instructions.len(), 3);
    }
}

#[test]
fn fuses_masked_32bit_shifts_into_rotate_right_i32_and_skips_unmasked() {
    use selected_instructions::{
        SelectedFunctionContracts, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType, ValueId};
    use std::sync::Arc;
    use target::NativeTarget;

    let build = |native: NativeTarget, lead_mask: bool, tail_mask: bool| {
        let env = register_environment::baseline_target_register_environment(native).unwrap();
        let catalog = env.constraints().clone();
        let keys = env.selected_keys();
        let constraints = keys.clone();
        let gpr_class = super::row(&catalog, keys.copy_i64).unwrap().operands[0].class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let v = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
            id: VirtualRegisterId(id),
            scalar_type: u64_ty,
            class: gpr_class,
            origin,
            definition_site: None,
            entry_fixed_view: None,
        };
        let mk = |id: u32, kind: SelectedInstructionKind, key, regs: &[u32]| {
            let vregs: Vec<_> = regs.iter().copied().map(VirtualRegisterId).collect();
            crate::instruction_selection::selection::constraints::instruction(
                SelectedInstructionId(id),
                kind,
                key,
                &vregs,
                SelectedInstructionProvenance::default(),
                &catalog,
            )
            .unwrap()
        };
        let mut instructions = Vec::new();
        let src_vr = if lead_mask {
            instructions.push(mk(
                0,
                SelectedInstructionKind::ZeroExtendU32,
                keys.extend_integer_word,
                &[0, 1],
            ));
            1
        } else {
            0
        };
        instructions.push(mk(
            1,
            SelectedInstructionKind::ShiftLeftI64Immediate { shift: 7 },
            keys.extend_integer_word,
            &[src_vr, 2],
        ));
        instructions.push(mk(
            2,
            SelectedInstructionKind::ShiftRightU64Immediate { shift: 25 },
            keys.extend_integer_word,
            &[src_vr, 3],
        ));
        instructions.push(mk(
            3,
            SelectedInstructionKind::BitwiseOrI64,
            keys.subtract_i64,
            &[2, 3, 4],
        ));
        let ret_vr = if tail_mask {
            instructions.push(mk(
                4,
                SelectedInstructionKind::ZeroExtendU32,
                keys.extend_integer_word,
                &[4, 5],
            ));
            5
        } else {
            4
        };
        let ret = mk(
            5,
            SelectedInstructionKind::ReturnScalar,
            keys.return_i64,
            &[ret_vr],
        );
        let func = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                outgoing_arguments: Vec::new(),
                local_storage_slots: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![
                    v(
                        0,
                        VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(1).unwrap(),
                            parameter_index: 0,
                        },
                    ),
                    v(
                        1,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(0),
                            operand: 1,
                        },
                    ),
                    v(
                        2,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(1),
                            operand: 1,
                        },
                    ),
                    v(
                        3,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(2),
                            operand: 1,
                        },
                    ),
                    v(
                        4,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(3),
                            operand: 2,
                        },
                    ),
                    v(
                        5,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(4),
                            operand: 1,
                        },
                    ),
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions,
                terminator: SelectedTerminator::Return {
                    instruction: ret,
                    psi_return_edge: EdgeId::new(10).unwrap(),
                },
            }]
            .into(),
        };
        (func, constraints, catalog)
    };

    for native in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let (mut func, c, cat) = build(native, true, true);
        super::fuse_rotate_right(&mut func, &c, &cat, None).unwrap();
        assert_eq!(func.blocks[0].instructions.len(), 1);
        assert_eq!(
            func.blocks[0].instructions[0].kind,
            SelectedInstructionKind::RotateRightI32Immediate { shift: 25 }
        );
        assert_eq!(
            func.blocks[0].instructions[0].operands[0].virtual_register,
            VirtualRegisterId(0)
        );

        let (mut no_lead, c, cat) = build(native, false, true);
        super::fuse_rotate_right(&mut no_lead, &c, &cat, None).unwrap();
        assert_eq!(no_lead.blocks[0].instructions.len(), 4);

        let (mut no_tail, c, cat) = build(native, true, false);
        super::fuse_rotate_right(&mut no_tail, &c, &cat, None).unwrap();
        assert_eq!(no_tail.blocks[0].instructions.len(), 4);
    }
}

#[test]
fn merge_provenance_preserves_inlined_obligations_and_coalesces_work() {
    use semantic_vocabulary::{ObligationId, OperationId};

    let op1 = OperationId::new(1).unwrap();
    let mut target = SelectedInstructionProvenance::default();
    target.operations.push(op1);
    target.work.push(WorkSettlement {
        site: PsiProvenance::Operation(op1),
        units: 2,
    });
    target.push_inlined_obligation(MachineId::new(4).unwrap(), ObligationId::new(8).unwrap());

    let mut extra = SelectedInstructionProvenance::default();
    extra.operations.push(op1);
    extra.work.push(WorkSettlement {
        site: PsiProvenance::Operation(op1),
        units: 5,
    });
    extra.push_inlined_obligation(MachineId::new(9).unwrap(), ObligationId::new(12).unwrap());

    super::merge_provenance(&mut target, &extra);
    assert!(target.work_settles_only_claimed_sites());
    assert_eq!(target.work.len(), 1);
    assert_eq!(target.work[0].units, 7);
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
    use crate::instruction_selection::selection::constraints::{instruction, row};
    use register_model::RegisterOperandAccess;
    use selected_instructions::{VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin};
    use semantic_vocabulary::{
        IntegerSign, IntegerType, ObligationId, OperationId, ScalarType, ValueId,
    };
    use std::sync::Arc;
    use target::NativeTarget;

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let catalog = env.constraints().clone();
    let keys = env.selected_keys();
    let constraints = keys.clone();
    let gpr_class = row(&catalog, keys.copy_i64).unwrap().operands[0].class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let build = |mid: Option<SelectedInstruction>| {
        let v = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
            id: VirtualRegisterId(id),
            scalar_type: u64_ty,
            class: gpr_class,
            origin,
            definition_site: None,
            entry_fixed_view: None,
        };
        let i_mul = instruction(
            SelectedInstructionId(0),
            SelectedInstructionKind::WrappingMultiplyI64,
            keys.multiply_i64,
            &[
                VirtualRegisterId(0),
                VirtualRegisterId(1),
                VirtualRegisterId(3),
            ],
            SelectedInstructionProvenance::default(),
            &catalog,
        )
        .unwrap();
        let i_add = instruction(
            SelectedInstructionId(1),
            SelectedInstructionKind::WrappingAddI64,
            keys.add_i64,
            &[
                VirtualRegisterId(3),
                VirtualRegisterId(2),
                VirtualRegisterId(4),
            ],
            SelectedInstructionProvenance::default(),
            &catalog,
        )
        .unwrap();
        let mut instructions = vec![i_mul];
        let mut virtual_registers = vec![
            v(
                0,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
            ),
            v(
                1,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(2).unwrap(),
                    parameter_index: 1,
                },
            ),
            v(
                2,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(3).unwrap(),
                    parameter_index: 2,
                },
            ),
            v(
                3,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(0),
                    operand: 2,
                },
            ),
            v(
                4,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(1),
                    operand: 2,
                },
            ),
        ];
        if let Some(m) = mid {
            virtual_registers.push(v(
                5,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: m.id,
                    operand: 2,
                },
            ));
            instructions.push(m);
        }
        instructions.push(i_add);
        let ret = instruction(
            SelectedInstructionId(10),
            SelectedInstructionKind::ReturnScalar,
            keys.return_i64,
            &[VirtualRegisterId(4)],
            SelectedInstructionProvenance::default(),
            &catalog,
        )
        .unwrap();
        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                outgoing_arguments: Vec::new(),
                local_storage_slots: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers,
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions,
                terminator: SelectedTerminator::Return {
                    instruction: ret,
                    psi_return_edge: EdgeId::new(10).unwrap(),
                },
            }]
            .into(),
        }
    };

    // 1. Positive: preserves inlined obligations on both mul and add, saturating work.
    let mut ok_fn = build(None);
    let op1 = OperationId::new(1).unwrap();
    ok_fn.blocks[0].instructions[0]
        .provenance
        .operations
        .push(op1);
    ok_fn.blocks[0].instructions[0]
        .provenance
        .work
        .push(WorkSettlement {
            site: PsiProvenance::Operation(op1),
            units: 2,
        });
    ok_fn.blocks[0].instructions[0]
        .provenance
        .push_inlined_obligation(MachineId::new(3).unwrap(), ObligationId::new(7).unwrap());
    ok_fn.blocks[0].instructions[1]
        .provenance
        .operations
        .push(op1);
    ok_fn.blocks[0].instructions[1]
        .provenance
        .work
        .push(WorkSettlement {
            site: PsiProvenance::Operation(op1),
            units: 4,
        });
    ok_fn.blocks[0].instructions[1]
        .provenance
        .push_inlined_obligation(MachineId::new(5).unwrap(), ObligationId::new(9).unwrap());
    super::fuse_multiply_add(&mut ok_fn, &constraints, &catalog, None).unwrap();
    assert_eq!(ok_fn.blocks[0].instructions.len(), 1);
    assert_eq!(
        ok_fn.blocks[0].instructions[0].kind,
        SelectedInstructionKind::MultiplyAddI64
    );
    assert_eq!(ok_fn.blocks[0].instructions[0].provenance.work.len(), 1);
    assert_eq!(ok_fn.blocks[0].instructions[0].provenance.work[0].units, 6);
    assert_eq!(
        ok_fn.blocks[0].instructions[0]
            .provenance
            .inlined_obligations()
            .len(),
        2
    );

    // 2. Negative: mul with inlined obligation must not cross trapping ExactRemainderI64.
    let trap_mid = SelectedInstruction {
        id: SelectedInstructionId(99),
        kind: SelectedInstructionKind::ExactRemainderI64 {
            obligation: ObligationId::new(1).unwrap(),
            accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32]),
        },
        constraint: keys.add_i64,
        operands: (vec![
            selected_instructions::SelectedOperand {
                operand: 0,
                virtual_register: VirtualRegisterId(0),
                access: RegisterOperandAccess::Use,
                class: gpr_class,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            },
            selected_instructions::SelectedOperand {
                operand: 1,
                virtual_register: VirtualRegisterId(1),
                access: RegisterOperandAccess::Use,
                class: gpr_class,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            },
            selected_instructions::SelectedOperand {
                operand: 2,
                virtual_register: VirtualRegisterId(5),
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
        provenance: SelectedInstructionProvenance::default(),
    };
    let mut trap_fn = build(Some(trap_mid));
    trap_fn.blocks[0].instructions[0]
        .provenance
        .push_inlined_obligation(MachineId::new(3).unwrap(), ObligationId::new(7).unwrap());
    super::fuse_multiply_add(&mut trap_fn, &constraints, &catalog, None).unwrap();
    assert_eq!(trap_fn.blocks[0].instructions.len(), 3);

    // 3. Negative: mul with unclaimed work settlement site must not fuse.
    let mut unclaimed_fn = build(None);
    unclaimed_fn.blocks[0].instructions[0]
        .provenance
        .work
        .push(WorkSettlement {
            site: PsiProvenance::Operation(OperationId::new(99).unwrap()),
            units: 1,
        });
    super::fuse_multiply_add(&mut unclaimed_fn, &constraints, &catalog, None).unwrap();
    assert_eq!(unclaimed_fn.blocks[0].instructions.len(), 2);
}

#[test]
fn fuse_compare_zero_and_boolean_branch_guard_inlined_obligations_and_unclaimed_work() {
    use crate::instruction_selection::selection::constraints::{instruction, row};
    use selected_instructions::{VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin};
    use semantic_vocabulary::{IntegerSign, IntegerType, ObligationId, ScalarType, ValueId};
    use std::sync::Arc;
    use target::NativeTarget;

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let catalog = env.constraints().clone();
    let keys = env.selected_keys();
    let constraints = keys.clone();
    let gpr_class = row(&catalog, keys.copy_i64).unwrap().operands[0].class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let make_succ = |target: u32, src: u64| SelectedSuccessor {
        role: SelectedSuccessorRole::Semantic,
        psi_edge: None,
        block: SelectedBlockId(target),
        source_target: BlockId::new(src).unwrap(),
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        structural_case: None,
        work: Vec::new(),
    };

    // CompareI64Zero with inlined_obligation must NOT fuse into BranchIfNonZeroI64.
    let cmp_zero = instruction(
        SelectedInstructionId(0),
        SelectedInstructionKind::CompareI64Zero,
        keys.compare_i64_zero,
        &[VirtualRegisterId(0)],
        SelectedInstructionProvenance::default(),
        &catalog,
    )
    .unwrap();
    let br = instruction(
        SelectedInstructionId(1),
        SelectedInstructionKind::ConditionalBranchNonZero,
        keys.conditional_branch,
        &[],
        SelectedInstructionProvenance::default(),
        &catalog,
    )
    .unwrap();
    let ret = instruction(
        SelectedInstructionId(2),
        SelectedInstructionKind::ReturnScalar,
        keys.return_i64,
        &[VirtualRegisterId(0)],
        SelectedInstructionProvenance::default(),
        &catalog,
    )
    .unwrap();
    let mut func = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            structural: None,
            structural_block_parameters: Vec::new(),
            outgoing_arguments: Vec::new(),
            local_storage_slots: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vec![VirtualRegister {
                id: VirtualRegisterId(0),
                scalar_type: u64_ty,
                class: gpr_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            }],
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![cmp_zero],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: br,
                    when_nonzero: make_succ(1, 2),
                    when_zero: make_succ(1, 2),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: ret,
                    psi_return_edge: EdgeId::new(10).unwrap(),
                },
            },
        ]
        .into(),
    };
    func.blocks[0].instructions[0]
        .provenance
        .push_inlined_obligation(MachineId::new(4).unwrap(), ObligationId::new(8).unwrap());
    super::fuse_compare_zero_branches(&mut func, &constraints, &catalog).unwrap();
    assert_eq!(func.blocks[0].instructions.len(), 1);
    assert_eq!(
        func.blocks[0].instructions[0].kind,
        SelectedInstructionKind::CompareI64Zero
    );
}

#[test]
fn fuse_materialized_boolean_branches_guards_branch_kind_operands_obligations_and_clobbers() {
    use crate::instruction_selection::selection::constraints::{instruction, row};
    use selected_instructions::{VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin};
    use semantic_vocabulary::{IntegerSign, IntegerType, ObligationId, ScalarType, ValueId};
    use std::sync::Arc;
    use target::NativeTarget;

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let catalog = env.constraints().clone();
    let keys = env.selected_keys();
    let gpr_class = row(&catalog, keys.copy_i64).unwrap().operands[0].class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let make_succ = |target: u32, src: u64| SelectedSuccessor {
        role: SelectedSuccessorRole::Semantic,
        psi_edge: None,
        block: SelectedBlockId(target),
        source_target: BlockId::new(src).unwrap(),
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        structural_case: None,
        work: Vec::new(),
    };

    let build = |branch_inst: SelectedInstruction| -> SelectedFunction {
        let cmp = instruction(
            SelectedInstructionId(0),
            SelectedInstructionKind::CompareI64,
            keys.compare_i64,
            &[VirtualRegisterId(0), VirtualRegisterId(1)],
            SelectedInstructionProvenance::default(),
            &catalog,
        )
        .unwrap();
        let mat = instruction(
            SelectedInstructionId(1),
            SelectedInstructionKind::MaterializeBooleanU64LessThan,
            keys.materialize_boolean,
            &[VirtualRegisterId(2)],
            SelectedInstructionProvenance::default(),
            &catalog,
        )
        .unwrap();
        let cmp_zero = instruction(
            SelectedInstructionId(2),
            SelectedInstructionKind::CompareI64Zero,
            keys.compare_i64_zero,
            &[VirtualRegisterId(2)],
            SelectedInstructionProvenance::default(),
            &catalog,
        )
        .unwrap();
        let ret = instruction(
            SelectedInstructionId(4),
            SelectedInstructionKind::ReturnScalar,
            keys.return_i64,
            &[VirtualRegisterId(0)],
            SelectedInstructionProvenance::default(),
            &catalog,
        )
        .unwrap();
        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                outgoing_arguments: Vec::new(),
                local_storage_slots: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![
                    VirtualRegister {
                        id: VirtualRegisterId(0),
                        scalar_type: u64_ty,
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(1).unwrap(),
                            parameter_index: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(1),
                        scalar_type: u64_ty,
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(2).unwrap(),
                            parameter_index: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(2),
                        scalar_type: u64_ty,
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(1),
                            source_value: ValueId::new(3).unwrap(),
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![cmp, mat, cmp_zero],
                    terminator: SelectedTerminator::ConditionalBranch {
                        instruction: branch_inst,
                        when_nonzero: make_succ(1, 2),
                        when_zero: make_succ(1, 2),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: ret,
                        psi_return_edge: EdgeId::new(10).unwrap(),
                    },
                },
            ]
            .into(),
        }
    };

    // 1. Positive: plain flags-reading ConditionalBranchNonZero fuses cleanly.
    let plain_br = instruction(
        SelectedInstructionId(3),
        SelectedInstructionKind::ConditionalBranchNonZero,
        keys.conditional_branch,
        &[],
        SelectedInstructionProvenance::default(),
        &catalog,
    )
    .unwrap();
    let mut ok_fn = build(plain_br.clone());
    assert!(
        super::boolean_branch_fusion::fuse_materialized_boolean_branches(
            &mut ok_fn,
            &[false, false],
        )
    );
    assert_eq!(ok_fn.blocks[0].instructions.len(), 1);
    assert!(matches!(
        ok_fn.blocks[0].terminator,
        SelectedTerminator::ConditionalBranchU64LessThan { .. }
    ));

    // 2. Negative: register-operand BranchIfNonZeroI64 inside ConditionalBranch must NOT fuse.
    let cbnz_br = instruction(
        SelectedInstructionId(3),
        SelectedInstructionKind::BranchIfNonZeroI64,
        keys.branch_if_zero.unwrap(),
        &[VirtualRegisterId(0)],
        SelectedInstructionProvenance::default(),
        &catalog,
    )
    .unwrap();
    let mut cbnz_fn = build(cbnz_br);
    assert!(
        !super::boolean_branch_fusion::fuse_materialized_boolean_branches(
            &mut cbnz_fn,
            &[false, false],
        )
    );
    assert_eq!(cbnz_fn.blocks[0].instructions.len(), 3);

    // 3. Negative: MaterializeBoolean with flag clobber must NOT fuse.
    let mut clobber_fn = build(plain_br.clone());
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
    let mut obl_cmp_fn = build(plain_br.clone());
    obl_cmp_fn.blocks[0].instructions[2]
        .provenance
        .push_inlined_obligation(MachineId::new(3).unwrap(), ObligationId::new(9).unwrap());
    assert!(
        !super::boolean_branch_fusion::fuse_materialized_boolean_branches(
            &mut obl_cmp_fn,
            &[false, false],
        )
    );
    assert_eq!(obl_cmp_fn.blocks[0].instructions.len(), 3);

    let mut obl_term_br = plain_br;
    obl_term_br
        .provenance
        .push_inlined_obligation(MachineId::new(3).unwrap(), ObligationId::new(10).unwrap());
    let mut obl_term_fn = build(obl_term_br);
    assert!(
        !super::boolean_branch_fusion::fuse_materialized_boolean_branches(
            &mut obl_term_fn,
            &[false, false],
        )
    );
    assert_eq!(obl_term_fn.blocks[0].instructions.len(), 3);

    // 5. Negative: mismatched implicit_uses on MaterializeBoolean must NOT fuse.
    let mut mismatch_flags_fn = build(
        instruction(
            SelectedInstructionId(3),
            SelectedInstructionKind::ConditionalBranchNonZero,
            keys.conditional_branch,
            &[],
            SelectedInstructionProvenance::default(),
            &catalog,
        )
        .unwrap(),
    );
    mismatch_flags_fn.blocks[0].instructions[1]
        .implicit_uses
        .push(register_model::RegisterUnitId(255));
    assert!(
        !super::boolean_branch_fusion::fuse_materialized_boolean_branches(
            &mut mismatch_flags_fn,
            &[false, false],
        )
    );
    assert_eq!(mismatch_flags_fn.blocks[0].instructions.len(), 3);
}

#[test]
fn fuse_multiply_add_and_rotate_right_rehome_scratch_origins_and_guard_overwrites() {
    use crate::instruction_selection::selection::constraints::{instruction, row};
    use selected_instructions::{
        SelectedInvariantScratch, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
        verify_selected_function_invariants_with_scratch,
    };
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType, ValueId};
    use std::sync::Arc;

    let env = register_environment::baseline_target_register_environment(
        target::NativeTarget::macos_arm64(),
    )
    .unwrap();
    let catalog = env.constraints().clone();
    let keys = env.selected_keys();
    let constraints = keys.clone();
    let gpr_class = row(&catalog, keys.copy_i64).unwrap().operands[0].class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let mk_vreg = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
        id: VirtualRegisterId(id),
        scalar_type: u64_ty,
        class: gpr_class,
        origin,
        definition_site: None,
        entry_fixed_view: None,
    };

    // 1. fuse_multiply_add must rehome InstructionScratch operand 2 -> 3.
    let mul = instruction(
        SelectedInstructionId(0),
        SelectedInstructionKind::WrappingMultiplyI64,
        keys.multiply_i64,
        &[
            VirtualRegisterId(0),
            VirtualRegisterId(1),
            VirtualRegisterId(3),
        ],
        SelectedInstructionProvenance::default(),
        &catalog,
    )
    .unwrap();
    let add = instruction(
        SelectedInstructionId(1),
        SelectedInstructionKind::WrappingAddI64,
        keys.add_i64,
        &[
            VirtualRegisterId(3),
            VirtualRegisterId(2),
            VirtualRegisterId(4),
        ],
        SelectedInstructionProvenance::default(),
        &catalog,
    )
    .unwrap();
    let ret = instruction(
        SelectedInstructionId(2),
        SelectedInstructionKind::ReturnScalar,
        keys.return_i64,
        &[VirtualRegisterId(4)],
        SelectedInstructionProvenance::default(),
        &catalog,
    )
    .unwrap();
    let mut madd_fn = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            structural: None,
            structural_block_parameters: Vec::new(),
            outgoing_arguments: Vec::new(),
            local_storage_slots: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vec![
                mk_vreg(
                    0,
                    VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                ),
                mk_vreg(
                    1,
                    VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(2).unwrap(),
                        parameter_index: 1,
                    },
                ),
                mk_vreg(
                    2,
                    VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(3).unwrap(),
                        parameter_index: 2,
                    },
                ),
                mk_vreg(
                    3,
                    VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(0),
                        operand: 2,
                    },
                ),
                mk_vreg(
                    4,
                    VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(1),
                        operand: 2,
                    },
                ),
            ],
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![mul, add],
            terminator: SelectedTerminator::Return {
                instruction: ret,
                psi_return_edge: EdgeId::new(10).unwrap(),
            },
        }]
        .into(),
    };
    let mut madd_ec = madd_fn.clone();
    madd_ec.blocks[0].instructions[1].operands[2].early_clobber = true;
    super::fuse_multiply_add(&mut madd_ec, &constraints, &catalog, None).unwrap();
    assert_eq!(madd_ec.blocks[0].instructions.len(), 2);

    super::fuse_multiply_add(&mut madd_fn, &constraints, &catalog, None).unwrap();
    assert_eq!(madd_fn.blocks[0].instructions.len(), 1);
    assert_eq!(
        madd_fn.blocks[0].instructions[0].kind,
        SelectedInstructionKind::MultiplyAddI64
    );
    verify_selected_function_invariants_with_scratch(
        &madd_fn,
        &mut SelectedInvariantScratch::new(),
    )
    .expect("rehomed InstructionScratch operand 3 must satisfy invariants");

    // 2. fuse_rotate_right must rehome InstructionScratch operand 2 -> 1.
    let shl = instruction(
        SelectedInstructionId(0),
        SelectedInstructionKind::ShiftLeftI64Immediate { shift: 24 },
        keys.copy_i64,
        &[VirtualRegisterId(0), VirtualRegisterId(1)],
        SelectedInstructionProvenance::default(),
        &catalog,
    )
    .unwrap();
    let shr = instruction(
        SelectedInstructionId(1),
        SelectedInstructionKind::ShiftRightU64Immediate { shift: 40 },
        keys.copy_i64,
        &[VirtualRegisterId(0), VirtualRegisterId(2)],
        SelectedInstructionProvenance::default(),
        &catalog,
    )
    .unwrap();
    let or_inst = instruction(
        SelectedInstructionId(2),
        SelectedInstructionKind::BitwiseOrI64,
        keys.subtract_i64,
        &[
            VirtualRegisterId(1),
            VirtualRegisterId(2),
            VirtualRegisterId(3),
        ],
        SelectedInstructionProvenance::default(),
        &catalog,
    )
    .unwrap();
    let ret_ror = instruction(
        SelectedInstructionId(3),
        SelectedInstructionKind::ReturnScalar,
        keys.return_i64,
        &[VirtualRegisterId(3)],
        SelectedInstructionProvenance::default(),
        &catalog,
    )
    .unwrap();
    let mut ror_fn = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            structural: None,
            structural_block_parameters: Vec::new(),
            outgoing_arguments: Vec::new(),
            local_storage_slots: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vec![
                mk_vreg(
                    0,
                    VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                ),
                mk_vreg(
                    1,
                    VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(0),
                        operand: 1,
                    },
                ),
                mk_vreg(
                    2,
                    VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(1),
                        operand: 1,
                    },
                ),
                mk_vreg(
                    3,
                    VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(2),
                        operand: 2,
                    },
                ),
            ],
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![shl, shr, or_inst],
            terminator: SelectedTerminator::Return {
                instruction: ret_ror,
                psi_return_edge: EdgeId::new(10).unwrap(),
            },
        }]
        .into(),
    };
    super::fuse_rotate_right(&mut ror_fn, &constraints, &catalog, None).unwrap();
    assert_eq!(ror_fn.blocks[0].instructions.len(), 1);
    assert_eq!(
        ror_fn.blocks[0].instructions[0].kind,
        SelectedInstructionKind::RotateRightI64Immediate { shift: 40 }
    );
    verify_selected_function_invariants_with_scratch(&ror_fn, &mut SelectedInvariantScratch::new())
        .expect("rehomed InstructionScratch operand 1 must satisfy invariants");

    // 3. 32-bit rotate mask scan must stop when a 3-operand instruction overwrites the mask vreg.
    let mat_mask = instruction(
        SelectedInstructionId(0),
        SelectedInstructionKind::MaterializeI64 {
            value: semantic_vocabulary::IntegerValue::Unsigned(0xffff_ffff),
        },
        keys.materialize_i64,
        &[VirtualRegisterId(1)],
        SelectedInstructionProvenance::default(),
        &catalog,
    )
    .unwrap();
    let clobber_mask = instruction(
        SelectedInstructionId(1),
        SelectedInstructionKind::WrappingAddI64,
        keys.add_i64,
        &[
            VirtualRegisterId(0),
            VirtualRegisterId(1),
            VirtualRegisterId(1),
        ],
        SelectedInstructionProvenance::default(),
        &catalog,
    )
    .unwrap();
    let zext_src = instruction(
        SelectedInstructionId(2),
        SelectedInstructionKind::ZeroExtendU32,
        keys.copy_i64,
        &[VirtualRegisterId(0), VirtualRegisterId(2)],
        SelectedInstructionProvenance::default(),
        &catalog,
    )
    .unwrap();
    let shl32 = instruction(
        SelectedInstructionId(3),
        SelectedInstructionKind::ShiftLeftI64Immediate { shift: 12 },
        keys.copy_i64,
        &[VirtualRegisterId(2), VirtualRegisterId(3)],
        SelectedInstructionProvenance::default(),
        &catalog,
    )
    .unwrap();
    let shr32 = instruction(
        SelectedInstructionId(4),
        SelectedInstructionKind::ShiftRightU64Immediate { shift: 20 },
        keys.copy_i64,
        &[VirtualRegisterId(2), VirtualRegisterId(4)],
        SelectedInstructionProvenance::default(),
        &catalog,
    )
    .unwrap();
    let or32 = instruction(
        SelectedInstructionId(5),
        SelectedInstructionKind::BitwiseOrI64,
        keys.subtract_i64,
        &[
            VirtualRegisterId(3),
            VirtualRegisterId(4),
            VirtualRegisterId(5),
        ],
        SelectedInstructionProvenance::default(),
        &catalog,
    )
    .unwrap();
    let fake_and = instruction(
        SelectedInstructionId(6),
        SelectedInstructionKind::BitwiseAndI64,
        keys.subtract_i64,
        &[
            VirtualRegisterId(5),
            VirtualRegisterId(1),
            VirtualRegisterId(6),
        ],
        SelectedInstructionProvenance::default(),
        &catalog,
    )
    .unwrap();
    let ret32 = instruction(
        SelectedInstructionId(7),
        SelectedInstructionKind::ReturnScalar,
        keys.return_i64,
        &[VirtualRegisterId(6)],
        SelectedInstructionProvenance::default(),
        &catalog,
    )
    .unwrap();
    let mut ror32_clobbered = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            structural: None,
            structural_block_parameters: Vec::new(),
            outgoing_arguments: Vec::new(),
            local_storage_slots: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vec![
                mk_vreg(
                    0,
                    VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                ),
                mk_vreg(
                    1,
                    VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(0),
                        operand: 0,
                    },
                ),
                mk_vreg(
                    2,
                    VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(2),
                        operand: 1,
                    },
                ),
                mk_vreg(
                    3,
                    VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(3),
                        operand: 1,
                    },
                ),
                mk_vreg(
                    4,
                    VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(4),
                        operand: 1,
                    },
                ),
                mk_vreg(
                    5,
                    VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(5),
                        operand: 2,
                    },
                ),
                mk_vreg(
                    6,
                    VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(6),
                        operand: 2,
                    },
                ),
            ],
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![
                mat_mask,
                clobber_mask,
                zext_src,
                shl32,
                shr32,
                or32,
                fake_and,
            ],
            terminator: SelectedTerminator::Return {
                instruction: ret32,
                psi_return_edge: EdgeId::new(10).unwrap(),
            },
        }]
        .into(),
    };
    super::fuse_rotate_right(&mut ror32_clobbered, &constraints, &catalog, None).unwrap();
    assert_eq!(
        ror32_clobbered.blocks[0].instructions.len(),
        7,
        "overwritten 0xffff_ffff mask register must not be mistaken for a constant 32-bit mask"
    );
}

#[test]
fn thread_boolean_joins_tracks_redirected_predecessor_counts_and_join_origins() {
    use crate::instruction_selection::selection::constraints::{instruction, row};
    use selected_instructions::{
        SelectedValueTransport, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType, ValueId};
    use std::sync::Arc;
    use target_vocabulary::ValueBinding;
    let env = register_environment::baseline_target_register_environment(
        target::NativeTarget::macos_arm64(),
    )
    .unwrap();
    let catalog = env.constraints().clone();
    let keys = env.selected_keys();
    let gpr_class = row(&catalog, keys.copy_i64).unwrap().operands[0].class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let mk_vreg = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
        id: VirtualRegisterId(id),
        scalar_type: u64_ty,
        class: gpr_class,
        origin,
        definition_site: None,
        entry_fixed_view: None,
    };
    let mk_succ = |block: u32, bindings: Vec<selected_instructions::SelectedValueBinding>| {
        SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: Some(EdgeId::new(u64::from(block) + 1).unwrap()),
            block: SelectedBlockId(block),
            source_target: BlockId::new(u64::from(block) + 1).unwrap(),
            bindings,
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        }
    };
    let mk_bind = |arg: u32, param: u32| selected_instructions::SelectedValueBinding {
        semantic: ValueBinding {
            parameter: ValueId::new(u64::from(param) + 1).unwrap(),
            argument: ValueId::new(u64::from(arg) + 1).unwrap(),
            scalar_type: u64_ty,
        },
        transport: SelectedValueTransport::Registers {
            argument: VirtualRegisterId(arg),
            parameter: VirtualRegisterId(param),
        },
    };

    // Chained joins: B0 (entry) branches to P1 (B1) and P2 (B2).
    // P1 passes const 1 to J1 (B3). J1 branches on p1: true -> J2 (B4, binding v_dyn -> p2), false -> Exit (B5).
    // P2 passes const 0 to J2 (B4). J2 branches on p2: true -> Exit (B5), false -> Exit (B5).
    // When P1 threads past J1 to J2, J2 gains P1 as a predecessor; when P2 threads past J2,
    // J2 still has P1 jumping to it and MUST NOT be marked removed!
    let mut func = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            structural: None,
            structural_block_parameters: Vec::new(),
            outgoing_arguments: Vec::new(),
            local_storage_slots: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vec![
                mk_vreg(
                    0,
                    VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                ),
                mk_vreg(
                    1,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(2),
                        source_value: ValueId::new(2).unwrap(),
                    },
                ),
                mk_vreg(
                    2,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(4),
                        source_value: ValueId::new(3).unwrap(),
                    },
                ),
                mk_vreg(
                    3,
                    VirtualRegisterOrigin::BlockParameter {
                        block: SelectedBlockId(3),
                        parameter_index: 0,
                        source_value: ValueId::new(4).unwrap(),
                    },
                ),
                mk_vreg(
                    4,
                    VirtualRegisterOrigin::BlockParameter {
                        block: SelectedBlockId(4),
                        parameter_index: 0,
                        source_value: ValueId::new(5).unwrap(),
                    },
                ),
            ],
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    instruction(
                        SelectedInstructionId(0),
                        SelectedInstructionKind::CompareI64Zero,
                        keys.compare_i64_zero,
                        &[VirtualRegisterId(0)],
                        SelectedInstructionProvenance::default(),
                        &catalog,
                    )
                    .unwrap(),
                ],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: instruction(
                        SelectedInstructionId(1),
                        SelectedInstructionKind::ConditionalBranchNonZero,
                        keys.conditional_branch,
                        &[],
                        SelectedInstructionProvenance::default(),
                        &catalog,
                    )
                    .unwrap(),
                    when_nonzero: mk_succ(1, Vec::new()),
                    when_zero: mk_succ(2, Vec::new()),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: vec![
                    instruction(
                        SelectedInstructionId(2),
                        SelectedInstructionKind::MaterializeI64 {
                            value: semantic_vocabulary::IntegerValue::Unsigned(1),
                        },
                        keys.materialize_i64,
                        &[VirtualRegisterId(1)],
                        SelectedInstructionProvenance::default(),
                        &catalog,
                    )
                    .unwrap(),
                ],
                terminator: SelectedTerminator::Jump {
                    instruction: instruction(
                        SelectedInstructionId(3),
                        SelectedInstructionKind::Jump,
                        keys.jump,
                        &[],
                        SelectedInstructionProvenance::default(),
                        &catalog,
                    )
                    .unwrap(),
                    successor: mk_succ(3, vec![mk_bind(1, 3)]),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                instructions: vec![
                    instruction(
                        SelectedInstructionId(4),
                        SelectedInstructionKind::MaterializeI64 {
                            value: semantic_vocabulary::IntegerValue::Unsigned(0),
                        },
                        keys.materialize_i64,
                        &[VirtualRegisterId(2)],
                        SelectedInstructionProvenance::default(),
                        &catalog,
                    )
                    .unwrap(),
                ],
                terminator: SelectedTerminator::Jump {
                    instruction: instruction(
                        SelectedInstructionId(5),
                        SelectedInstructionKind::Jump,
                        keys.jump,
                        &[],
                        SelectedInstructionProvenance::default(),
                        &catalog,
                    )
                    .unwrap(),
                    successor: mk_succ(4, vec![mk_bind(2, 4)]),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(3),
                origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                instructions: vec![
                    instruction(
                        SelectedInstructionId(6),
                        SelectedInstructionKind::CompareI64Zero,
                        keys.compare_i64_zero,
                        &[VirtualRegisterId(3)],
                        SelectedInstructionProvenance::default(),
                        &catalog,
                    )
                    .unwrap(),
                ],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: instruction(
                        SelectedInstructionId(7),
                        SelectedInstructionKind::ConditionalBranchNonZero,
                        keys.conditional_branch,
                        &[],
                        SelectedInstructionProvenance::default(),
                        &catalog,
                    )
                    .unwrap(),
                    when_nonzero: mk_succ(4, vec![mk_bind(0, 4)]),
                    when_zero: mk_succ(5, Vec::new()),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(4),
                origin: SelectedBlockOrigin::Source(BlockId::new(5).unwrap()),
                instructions: vec![
                    instruction(
                        SelectedInstructionId(8),
                        SelectedInstructionKind::CompareI64Zero,
                        keys.compare_i64_zero,
                        &[VirtualRegisterId(4)],
                        SelectedInstructionProvenance::default(),
                        &catalog,
                    )
                    .unwrap(),
                ],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: instruction(
                        SelectedInstructionId(9),
                        SelectedInstructionKind::ConditionalBranchNonZero,
                        keys.conditional_branch,
                        &[],
                        SelectedInstructionProvenance::default(),
                        &catalog,
                    )
                    .unwrap(),
                    when_nonzero: mk_succ(5, Vec::new()),
                    when_zero: mk_succ(5, Vec::new()),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(5),
                origin: SelectedBlockOrigin::Source(BlockId::new(6).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: instruction(
                        SelectedInstructionId(10),
                        SelectedInstructionKind::ReturnUnit,
                        keys.return_unit,
                        &[],
                        SelectedInstructionProvenance::default(),
                        &catalog,
                    )
                    .unwrap(),
                    psi_return_edge: EdgeId::new(10).unwrap(),
                },
            },
        ]
        .into(),
    };
    let mut removed = vec![false; func.blocks.len()];
    assert!(super::boolean_branch_fusion::thread_boolean_joins(
        &mut func,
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
    use crate::instruction_selection::selection::constraints::{instruction, row};
    use selected_instructions::{
        SelectedValueTransport, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarType, ValueId};
    use std::sync::Arc;
    use target_vocabulary::ValueBinding;

    let env = register_environment::baseline_target_register_environment(
        target::NativeTarget::macos_arm64(),
    )
    .unwrap();
    let catalog = env.constraints().clone();
    let keys = env.selected_keys();
    let gpr_class = row(&catalog, keys.copy_i64).unwrap().operands[0].class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let mk_vreg = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
        id: VirtualRegisterId(id),
        scalar_type: u64_ty,
        class: gpr_class,
        origin,
        definition_site: None,
        entry_fixed_view: None,
    };
    let mk_succ = |block: u32, bindings: Vec<selected_instructions::SelectedValueBinding>| {
        SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: Some(EdgeId::new(u64::from(block) + 1).unwrap()),
            block: SelectedBlockId(block),
            source_target: BlockId::new(u64::from(block) + 1).unwrap(),
            bindings,
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        }
    };
    let mk_bind = |arg: u32, param: u32| selected_instructions::SelectedValueBinding {
        semantic: ValueBinding {
            parameter: ValueId::new(u64::from(param) + 1).unwrap(),
            argument: ValueId::new(u64::from(arg) + 1).unwrap(),
            scalar_type: u64_ty,
        },
        transport: SelectedValueTransport::Registers {
            argument: VirtualRegisterId(arg),
            parameter: VirtualRegisterId(param),
        },
    };
    let build = |extra_use_of_param: bool| {
        let mut p_true_insts = vec![
            instruction(
                SelectedInstructionId(2),
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(1),
                },
                keys.materialize_i64,
                &[VirtualRegisterId(1)],
                SelectedInstructionProvenance::default(),
                &catalog,
            )
            .unwrap(),
        ];
        let mut vregs = vec![
            mk_vreg(
                0,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
            ),
            mk_vreg(
                1,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(2),
                    source_value: ValueId::new(2).unwrap(),
                },
            ),
            mk_vreg(
                2,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(4),
                    source_value: ValueId::new(3).unwrap(),
                },
            ),
            mk_vreg(
                3,
                VirtualRegisterOrigin::BlockParameter {
                    block: SelectedBlockId(3),
                    parameter_index: 0,
                    source_value: ValueId::new(4).unwrap(),
                },
            ),
            mk_vreg(
                4,
                VirtualRegisterOrigin::BlockParameter {
                    block: SelectedBlockId(4),
                    parameter_index: 0,
                    source_value: ValueId::new(5).unwrap(),
                },
            ),
        ];
        if extra_use_of_param {
            p_true_insts.push(
                instruction(
                    SelectedInstructionId(12),
                    SelectedInstructionKind::CopyI64,
                    keys.copy_i64,
                    &[VirtualRegisterId(3), VirtualRegisterId(5)],
                    SelectedInstructionProvenance::default(),
                    &catalog,
                )
                .unwrap(),
            );
            vregs.push(mk_vreg(
                5,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(12),
                    source_value: ValueId::new(6).unwrap(),
                },
            ));
        }
        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                outgoing_arguments: Vec::new(),
                local_storage_slots: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vregs,
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![
                // B0: branches to B1 (const 1) or B2 (const 0)
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![
                        instruction(
                            SelectedInstructionId(0),
                            SelectedInstructionKind::CompareI64Zero,
                            keys.compare_i64_zero,
                            &[VirtualRegisterId(0)],
                            SelectedInstructionProvenance::default(),
                            &catalog,
                        )
                        .unwrap(),
                    ],
                    terminator: SelectedTerminator::ConditionalBranch {
                        instruction: instruction(
                            SelectedInstructionId(1),
                            SelectedInstructionKind::ConditionalBranchNonZero,
                            keys.conditional_branch,
                            &[],
                            SelectedInstructionProvenance::default(),
                            &catalog,
                        )
                        .unwrap(),
                        when_nonzero: mk_succ(1, Vec::new()),
                        when_zero: mk_succ(2, Vec::new()),
                    },
                },
                // B1: passes const 1 (v1) to join B3's param (v3)
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: p_true_insts,
                    terminator: SelectedTerminator::Jump {
                        instruction: instruction(
                            SelectedInstructionId(3),
                            SelectedInstructionKind::Jump,
                            keys.jump,
                            &[],
                            SelectedInstructionProvenance::default(),
                            &catalog,
                        )
                        .unwrap(),
                        successor: mk_succ(3, vec![mk_bind(1, 3)]),
                    },
                },
                // B2: passes const 0 (v2) to join B3's param (v3)
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: vec![
                        instruction(
                            SelectedInstructionId(4),
                            SelectedInstructionKind::MaterializeI64 {
                                value: IntegerValue::Unsigned(0),
                            },
                            keys.materialize_i64,
                            &[VirtualRegisterId(2)],
                            SelectedInstructionProvenance::default(),
                            &catalog,
                        )
                        .unwrap(),
                    ],
                    terminator: SelectedTerminator::Jump {
                        instruction: instruction(
                            SelectedInstructionId(5),
                            SelectedInstructionKind::Jump,
                            keys.jump,
                            &[],
                            SelectedInstructionProvenance::default(),
                            &catalog,
                        )
                        .unwrap(),
                        successor: mk_succ(3, vec![mk_bind(2, 3)]),
                    },
                },
                // B3 (join): tests v3 and forwards v3 ONLY on when_nonzero -> B4
                SelectedBlock {
                    id: SelectedBlockId(3),
                    origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                    instructions: vec![
                        instruction(
                            SelectedInstructionId(6),
                            SelectedInstructionKind::CompareI64Zero,
                            keys.compare_i64_zero,
                            &[VirtualRegisterId(3)],
                            SelectedInstructionProvenance::default(),
                            &catalog,
                        )
                        .unwrap(),
                    ],
                    terminator: SelectedTerminator::ConditionalBranch {
                        instruction: instruction(
                            SelectedInstructionId(7),
                            SelectedInstructionKind::ConditionalBranchNonZero,
                            keys.conditional_branch,
                            &[],
                            SelectedInstructionProvenance::default(),
                            &catalog,
                        )
                        .unwrap(),
                        when_nonzero: mk_succ(4, vec![mk_bind(3, 4)]),
                        when_zero: mk_succ(5, Vec::new()),
                    },
                },
                // B4: consumes forwarded boolean v4
                SelectedBlock {
                    id: SelectedBlockId(4),
                    origin: SelectedBlockOrigin::Source(BlockId::new(5).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: instruction(
                            SelectedInstructionId(8),
                            SelectedInstructionKind::ReturnUnit,
                            keys.return_unit,
                            &[],
                            SelectedInstructionProvenance::default(),
                            &catalog,
                        )
                        .unwrap(),
                        psi_return_edge: EdgeId::new(8).unwrap(),
                    },
                },
                // B5: does NOT consume v3
                SelectedBlock {
                    id: SelectedBlockId(5),
                    origin: SelectedBlockOrigin::Source(BlockId::new(6).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: instruction(
                            SelectedInstructionId(9),
                            SelectedInstructionKind::ReturnUnit,
                            keys.return_unit,
                            &[],
                            SelectedInstructionProvenance::default(),
                            &catalog,
                        )
                        .unwrap(),
                        psi_return_edge: EdgeId::new(9).unwrap(),
                    },
                },
            ]
            .into(),
        }
    };

    // Positive: B1 keeps const 1 and substitutes v1 into B4's binding; B2 drops const 0 and jumps to B5.
    let mut ok_fn = build(false);
    let mut removed = vec![false; ok_fn.blocks.len()];
    assert!(super::boolean_branch_fusion::thread_boolean_joins(
        &mut ok_fn,
        &[],
        &mut removed,
    ));
    assert!(removed[3], "join B3 should be dead after both arms thread");
    assert_eq!(
        ok_fn.blocks[1].instructions.len(),
        1,
        "B1 must keep const 1 for B4"
    );
    let SelectedTerminator::Jump { successor, .. } = &ok_fn.blocks[1].terminator else {
        panic!("expected jump to B4, got {:?}", ok_fn.blocks[1].terminator);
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
        ok_fn.blocks[2].instructions.is_empty(),
        "B2 must drop dead const 0"
    );
    let SelectedTerminator::Jump { successor, .. } = &ok_fn.blocks[2].terminator else {
        panic!("expected jump to B5, got {:?}", ok_fn.blocks[2].terminator);
    };
    assert_eq!(successor.block, SelectedBlockId(5));

    // Negative: extra unrelated use of join parameter blocks threading.
    let mut blocked_fn = build(true);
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
    use crate::instruction_selection::selection::constraints::{instruction, row};
    use selected_instructions::{
        SelectedBoundarySettlement, SelectedBoundarySettlementPayload, SelectedValueBinding,
        SelectedValueTransport, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{BoundaryMachineId, IntegerSign, IntegerType, ScalarType, ValueId};
    use std::sync::Arc;
    use target::NativeTarget;
    use target_vocabulary::ValueBinding;

    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let catalog = env.constraints().clone();
    let keys = env.selected_keys();
    let constraints = keys.clone();
    let gpr_class = row(&catalog, keys.copy_i64).unwrap().operands[0].class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let mk_settlement = |block: u32, instruction_index: u32| SelectedBoundarySettlement {
        block: SelectedBlockId(block),
        instruction_index,
        settlement: SelectedBoundarySettlementPayload::HostedExitProcessI32 {
            edge: EdgeId::new(100 + u64::from(block) * 10 + u64::from(instruction_index)).unwrap(),
            execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
            ),
            boundary: BoundaryMachineId::new(1).unwrap(),
            source: ValueId::new(1).unwrap(),
        },
    };
    let mk_succ = |block: u32, role: SelectedSuccessorRole, bindings: Vec<SelectedValueBinding>| {
        SelectedSuccessor {
            block: SelectedBlockId(block),
            source_target: BlockId::new(u64::from(block) + 1).unwrap(),
            role,
            psi_edge: None,
            bindings,
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        }
    };
    let mk_contracts = |machine: u64,
                        boundary_settlements: Vec<SelectedBoundarySettlement>,
                        virtual_registers: Vec<VirtualRegister>| {
        Arc::new(SelectedFunctionContracts {
            machine: MachineId::new(machine).unwrap(),
            attachment: None,
            provenance: Default::default(),
            structural: None,
            structural_block_parameters: Vec::new(),
            outgoing_arguments: Vec::new(),
            local_storage_slots: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements,
            virtual_registers,
        })
    };

    // 1. BypassEmptyEdge: an empty EdgeTransfer block with a boundary settlement must NOT be
    // bypassed and deleted, whereas without a settlement it bypasses cleanly.
    let build_empty_edge = |with_settlement: bool| SelectedFunction {
        contracts: mk_contracts(
            1,
            if with_settlement {
                vec![mk_settlement(1, 0)]
            } else {
                Vec::new()
            },
            Vec::new(),
        ),
        entry_block: SelectedBlockId(0),
        blocks: vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: instruction(
                        SelectedInstructionId(0),
                        SelectedInstructionKind::ConditionalBranchNonZero,
                        keys.conditional_branch,
                        &[],
                        SelectedInstructionProvenance::default(),
                        &catalog,
                    )
                    .unwrap(),
                    when_nonzero: mk_succ(4, SelectedSuccessorRole::Semantic, Vec::new()),
                    when_zero: mk_succ(3, SelectedSuccessorRole::Semantic, Vec::new()),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(4),
                origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Jump {
                    instruction: jump_inst(1, keys.jump, &catalog),
                    successor: mk_succ(1, SelectedSuccessorRole::Semantic, Vec::new()),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::EdgeTransfer {
                    edge: EdgeId::new(10).unwrap(),
                    target: BlockId::new(2).unwrap(),
                },
                instructions: Vec::new(),
                terminator: SelectedTerminator::Jump {
                    instruction: jump_inst(2, keys.jump, &catalog),
                    successor: mk_succ(
                        2,
                        SelectedSuccessorRole::EdgeTransferContinuation,
                        Vec::new(),
                    ),
                },
            },
            // Extra reachable predecessor keeps block 2 at pred_count == 2 so BypassEmptyEdge is tested.
            SelectedBlock {
                id: SelectedBlockId(3),
                origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Jump {
                    instruction: jump_inst(3, keys.jump, &catalog),
                    successor: mk_succ(2, SelectedSuccessorRole::Semantic, Vec::new()),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: ret_inst(4, keys.return_unit),
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            },
        ]
        .into(),
    };

    let mut settled_empty = build_empty_edge(true);
    contract(&mut settled_empty, &constraints, &catalog).unwrap();
    assert!(
        settled_empty
            .boundary_settlements
            .iter()
            .all(|s| settled_empty.blocks.iter().any(|b| b.id == s.block)),
        "BypassEmptyEdge must never leave a dangling boundary settlement on deleted EdgeTransfer"
    );
    assert!(
        settled_empty
            .blocks
            .iter()
            .any(|b| matches!(b.origin, SelectedBlockOrigin::EdgeTransfer { .. })),
        "EdgeTransfer block holding a boundary settlement must remain live"
    );

    let mut plain_empty = build_empty_edge(false);
    contract(&mut plain_empty, &constraints, &catalog).unwrap();
    assert!(
        !plain_empty
            .blocks
            .iter()
            .any(|b| matches!(b.origin, SelectedBlockOrigin::EdgeTransfer { .. })),
        "empty EdgeTransfer block without settlement should be bypassed"
    );

    // 2. FoldThroughEdge: interior settlement on E shifts to A at `a_orig_len + idx`, while
    // a terminator settlement on E blocks folding.
    let build_through_edge = |settlement_idx: u32| SelectedFunction {
        contracts: mk_contracts(
            2,
            vec![mk_settlement(1, settlement_idx)],
            vec![
                VirtualRegister {
                    id: VirtualRegisterId(0),
                    scalar_type: u64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(0),
                        source_value: ValueId::new(1).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(1),
                    scalar_type: u64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(2),
                        source_value: ValueId::new(2).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ],
        ),
        entry_block: SelectedBlockId(0),
        blocks: vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    instruction(
                        SelectedInstructionId(0),
                        SelectedInstructionKind::MaterializeI64 {
                            value: semantic_vocabulary::IntegerValue::Unsigned(11),
                        },
                        keys.materialize_i64,
                        &[VirtualRegisterId(0)],
                        SelectedInstructionProvenance::default(),
                        &catalog,
                    )
                    .unwrap(),
                ],
                terminator: SelectedTerminator::Jump {
                    instruction: jump_inst(1, keys.jump, &catalog),
                    successor: mk_succ(1, SelectedSuccessorRole::Semantic, Vec::new()),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::EdgeTransfer {
                    edge: EdgeId::new(10).unwrap(),
                    target: BlockId::new(2).unwrap(),
                },
                instructions: vec![
                    instruction(
                        SelectedInstructionId(2),
                        SelectedInstructionKind::CopyI64,
                        keys.copy_i64,
                        &[VirtualRegisterId(0), VirtualRegisterId(1)],
                        SelectedInstructionProvenance::default(),
                        &catalog,
                    )
                    .unwrap(),
                ],
                terminator: SelectedTerminator::Jump {
                    instruction: jump_inst(3, keys.jump, &catalog),
                    successor: mk_succ(
                        2,
                        SelectedSuccessorRole::EdgeTransferContinuation,
                        Vec::new(),
                    ),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: ret_inst(4, keys.return_unit),
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            },
        ]
        .into(),
    };

    let mut interior_settled = build_through_edge(0);
    contract(&mut interior_settled, &constraints, &catalog).unwrap();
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

    let mut term_settled = build_through_edge(1);
    contract(&mut term_settled, &constraints, &catalog).unwrap();
    assert!(
        term_settled.blocks.len() >= 2
            && term_settled
                .boundary_settlements
                .iter()
                .all(|s| term_settled.blocks.iter().any(|b| b.id == s.block)),
        "FoldThroughEdge must not delete E when a settlement is anchored on E's Jump terminator"
    );

    // 3. FoldDirect: parallel-copy read-after-write hazard `[(v0 -> v1), (v1 -> v2)]` must
    // block folding, while safe write-after-read `[(v1 -> v2), (v0 -> v1)]` folds cleanly.
    let build_parallel_bindings = |hazard_order: bool| {
        let mk_bind = |arg: u32, param: u32, val: u64| SelectedValueBinding {
            semantic: ValueBinding {
                parameter: ValueId::new(val).unwrap(),
                argument: ValueId::new(val + 10).unwrap(),
                scalar_type: u64_ty,
            },
            transport: SelectedValueTransport::Registers {
                argument: VirtualRegisterId(arg),
                parameter: VirtualRegisterId(param),
            },
        };
        let bindings = if hazard_order {
            vec![mk_bind(0, 1, 1), mk_bind(1, 2, 2)]
        } else {
            vec![mk_bind(1, 2, 2), mk_bind(0, 1, 1)]
        };
        SelectedFunction {
            contracts: mk_contracts(
                3,
                Vec::new(),
                vec![
                    VirtualRegister {
                        id: VirtualRegisterId(0),
                        scalar_type: u64_ty,
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(11).unwrap(),
                            parameter_index: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(1),
                        scalar_type: u64_ty,
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::BlockParameter {
                            block: SelectedBlockId(1),
                            parameter_index: 0,
                            source_value: ValueId::new(1).unwrap(),
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(2),
                        scalar_type: u64_ty,
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::BlockParameter {
                            block: SelectedBlockId(1),
                            parameter_index: 1,
                            source_value: ValueId::new(2).unwrap(),
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                ],
            ),
            entry_block: SelectedBlockId(0),
            blocks: vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![
                        instruction(
                            SelectedInstructionId(0),
                            SelectedInstructionKind::MaterializeI64 {
                                value: semantic_vocabulary::IntegerValue::Unsigned(77),
                            },
                            keys.materialize_i64,
                            &[VirtualRegisterId(1)],
                            SelectedInstructionProvenance::default(),
                            &catalog,
                        )
                        .unwrap(),
                    ],
                    terminator: SelectedTerminator::Jump {
                        instruction: jump_inst(1, keys.jump, &catalog),
                        successor: mk_succ(1, SelectedSuccessorRole::Semantic, bindings),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: instruction(
                            SelectedInstructionId(2),
                            SelectedInstructionKind::ReturnScalar,
                            keys.return_i64,
                            &[VirtualRegisterId(2)],
                            SelectedInstructionProvenance::default(),
                            &catalog,
                        )
                        .unwrap(),
                        psi_return_edge: EdgeId::new(2).unwrap(),
                    },
                },
            ]
            .into(),
        }
    };

    let mut hazard_func = build_parallel_bindings(true);
    contract(&mut hazard_func, &constraints, &catalog).unwrap();
    assert_eq!(
        hazard_func.blocks.len(),
        2,
        "read-after-write binding order `[(v0 -> v1), (v1 -> v2)]` must not fold into sequential copies"
    );

    let mut safe_func = build_parallel_bindings(false);
    contract(&mut safe_func, &constraints, &catalog).unwrap();
    assert_eq!(
        safe_func.blocks.len(),
        1,
        "write-after-read binding order `[(v1 -> v2), (v0 -> v1)]` is sequentially equivalent and should fold"
    );
}

#[test]
fn tail_duplicate_empty_returns_guards_conflicting_fixed_views_and_early_clobber() {
    use crate::instruction_selection::selection::constraints::{instruction, row};
    use selected_instructions::{VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin};
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType, ValueId};
    use std::sync::Arc;
    use target::NativeTarget;

    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let catalog = env.constraints().clone();
    let keys = env.selected_keys();
    let gpr_class = row(&catalog, keys.copy_i64).unwrap().operands[0].class;
    let ret_view = row(&catalog, keys.return_i64).unwrap().operands[0]
        .fixed_view
        .expect("linux_x64 return_i64 carries fixed rax view");
    let other_view = env
        .physical()
        .model()
        .view_named("rsi")
        .expect("rsi view")
        .id;
    assert_ne!(ret_view, other_view);
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let mk_succ = |block: u32| SelectedSuccessor {
        block: SelectedBlockId(block),
        source_target: BlockId::new(u64::from(block) + 1).unwrap(),
        role: SelectedSuccessorRole::Semantic,
        psi_edge: None,
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        structural_case: None,
        work: Vec::new(),
    };
    let mk_contracts = |machine: u64, virtual_registers: Vec<VirtualRegister>| {
        Arc::new(SelectedFunctionContracts {
            machine: MachineId::new(machine).unwrap(),
            attachment: None,
            provenance: Default::default(),
            structural: None,
            structural_block_parameters: Vec::new(),
            outgoing_arguments: Vec::new(),
            local_storage_slots: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers,
        })
    };

    // Negative twin 1: trailing `CopyI64(entry_rsi -> tmp)` must not collapse `tmp` directly into
    // `ReturnScalar(fixed rax)`, which would assign conflicting fixed views to `entry_rsi`.
    let mut conflict_func = SelectedFunction {
        contracts: mk_contracts(
            1,
            vec![
                VirtualRegister {
                    id: VirtualRegisterId(0),
                    scalar_type: u64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: Some(other_view),
                },
                VirtualRegister {
                    id: VirtualRegisterId(1),
                    scalar_type: u64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(0),
                        source_value: ValueId::new(2).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ],
        ),
        entry_block: SelectedBlockId(0),
        blocks: vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    instruction(
                        SelectedInstructionId(0),
                        SelectedInstructionKind::CopyI64,
                        keys.copy_i64,
                        &[VirtualRegisterId(0), VirtualRegisterId(1)],
                        SelectedInstructionProvenance::default(),
                        &catalog,
                    )
                    .unwrap(),
                ],
                terminator: SelectedTerminator::Jump {
                    instruction: jump_inst(1, keys.jump, &catalog),
                    successor: mk_succ(1),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: instruction(
                        SelectedInstructionId(2),
                        SelectedInstructionKind::ReturnScalar,
                        keys.return_i64,
                        &[VirtualRegisterId(1)],
                        SelectedInstructionProvenance::default(),
                        &catalog,
                    )
                    .unwrap(),
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            },
        ]
        .into(),
    };
    let mut removed = vec![false; conflict_func.blocks.len()];
    let mut next_inst_id = 10u32;
    assert!(super::tail_duplicate_empty_returns(
        &mut conflict_func,
        &[],
        &mut removed,
        &mut next_inst_id,
    ));
    assert_eq!(
        conflict_func.blocks[0].instructions.len(),
        1,
        "copy from entry register in conflicting fixed view (rsi vs rax) must be preserved"
    );
    let SelectedTerminator::Return {
        instruction: ret, ..
    } = &conflict_func.blocks[0].terminator
    else {
        panic!("expected tail-duplicated Return");
    };
    assert_eq!(ret.operands[0].virtual_register, VirtualRegisterId(1));

    // Negative twin 2: return block carrying an `early_clobber` CopyI64 must not be tail-duplicated
    // by dropping that copy.
    let mut ec_copy = instruction(
        SelectedInstructionId(2),
        SelectedInstructionKind::CopyI64,
        keys.copy_i64,
        &[VirtualRegisterId(0), VirtualRegisterId(1)],
        SelectedInstructionProvenance::default(),
        &catalog,
    )
    .unwrap();
    ec_copy.operands[1].early_clobber = true;
    let mut ec_func = SelectedFunction {
        contracts: mk_contracts(
            2,
            vec![
                VirtualRegister {
                    id: VirtualRegisterId(0),
                    scalar_type: u64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(0),
                        source_value: ValueId::new(1).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(1),
                    scalar_type: u64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(2),
                        source_value: ValueId::new(2).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ],
        ),
        entry_block: SelectedBlockId(0),
        blocks: vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    instruction(
                        SelectedInstructionId(0),
                        SelectedInstructionKind::MaterializeI64 {
                            value: semantic_vocabulary::IntegerValue::Unsigned(5),
                        },
                        keys.materialize_i64,
                        &[VirtualRegisterId(0)],
                        SelectedInstructionProvenance::default(),
                        &catalog,
                    )
                    .unwrap(),
                ],
                terminator: SelectedTerminator::Jump {
                    instruction: jump_inst(1, keys.jump, &catalog),
                    successor: mk_succ(1),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: vec![ec_copy],
                terminator: SelectedTerminator::Return {
                    instruction: instruction(
                        SelectedInstructionId(3),
                        SelectedInstructionKind::ReturnScalar,
                        keys.return_i64,
                        &[VirtualRegisterId(1)],
                        SelectedInstructionProvenance::default(),
                        &catalog,
                    )
                    .unwrap(),
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            },
        ]
        .into(),
    };
    let mut removed_ec = vec![false; ec_func.blocks.len()];
    let mut next_ec_id = 10u32;
    assert!(
        !super::tail_duplicate_empty_returns(&mut ec_func, &[], &mut removed_ec, &mut next_ec_id),
        "early_clobber copy inside return block must block tail duplication"
    );

    // Positive twin: clean unpinned CopyI64 inside return block tail-duplicates cleanly.
    ec_func.blocks[1].instructions[0].operands[1].early_clobber = false;
    assert!(super::tail_duplicate_empty_returns(
        &mut ec_func,
        &[],
        &mut removed_ec,
        &mut next_ec_id,
    ));
    let SelectedTerminator::Return {
        instruction: ret, ..
    } = &ec_func.blocks[0].terminator
    else {
        panic!("expected tail-duplicated Return");
    };
    assert_eq!(ret.operands[0].virtual_register, VirtualRegisterId(0));
}

#[test]
fn forward_fixed_views_preserves_foreign_call_defining_copy_and_early_clobber() {
    use crate::instruction_selection::selection::constraints::{instruction, row};
    use selected_instructions::{
        SelectedNormalizedForeignCall, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{
        BoundaryMachineId, IntegerSign, IntegerType, OperationId, ScalarType, ValueId,
    };
    use std::sync::Arc;
    use target::{ForeignLocatorCandidate, NativeTarget, TargetProfile};

    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let catalog = env.constraints().clone();
    let keys = env.selected_keys();
    let gpr_class = row(&catalog, keys.copy_i64).unwrap().operands[0].class;
    let rax_view = row(&catalog, keys.return_i64).unwrap().operands[0]
        .fixed_view
        .expect("linux_x64 return_i64 fixed rax view");
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let foreign_op = OperationId::new(77).unwrap();

    let make_foreign_call = || {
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
            invocation_site: foreign_op.into(),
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
                scalar_arguments: std::sync::Arc::from([]),
                structural_arguments: std::sync::Arc::from([]),
                structural_indices: std::sync::Arc::from([]),
                descriptor_input: None,
                result: target_vocabulary::TargetBoundaryResult::Unit,
                callbacks: std::sync::Arc::from([]),
            },
            effect: operation_evidence::provenance::EffectLink {
                input: 1,
                output: 2,
            },
            ownership: Vec::new(),
        }
    };

    let build = |protect_foreign: bool, early_clobber_copy: bool| {
        let mut copy1_prov = SelectedInstructionProvenance::default();
        if protect_foreign {
            copy1_prov.operations.push(foreign_op);
        }
        let mut copy1 = instruction(
            SelectedInstructionId(0),
            SelectedInstructionKind::CopyI64,
            keys.copy_i64,
            &[VirtualRegisterId(0), VirtualRegisterId(1)],
            copy1_prov,
            &catalog,
        )
        .unwrap();
        if early_clobber_copy {
            copy1.operands[1].early_clobber = true;
        }
        let copy2 = instruction(
            SelectedInstructionId(1),
            SelectedInstructionKind::CopyI64,
            keys.copy_i64,
            &[VirtualRegisterId(1), VirtualRegisterId(2)],
            SelectedInstructionProvenance::default(),
            &catalog,
        )
        .unwrap();
        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                outgoing_arguments: Vec::new(),
                local_storage_slots: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: if protect_foreign {
                    vec![make_foreign_call()]
                } else {
                    Vec::new()
                },
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![
                    VirtualRegister {
                        id: VirtualRegisterId(0),
                        scalar_type: u64_ty,
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(1).unwrap(),
                            parameter_index: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: Some(rax_view),
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(1),
                        scalar_type: u64_ty,
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(0),
                            source_value: ValueId::new(2).unwrap(),
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(2),
                        scalar_type: u64_ty,
                        class: gpr_class,
                        origin: VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(1),
                            source_value: ValueId::new(3).unwrap(),
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![copy1, copy2],
                terminator: SelectedTerminator::Return {
                    instruction: instruction(
                        SelectedInstructionId(2),
                        SelectedInstructionKind::ReturnScalar,
                        keys.return_i64,
                        &[VirtualRegisterId(2)],
                        SelectedInstructionProvenance::default(),
                        &catalog,
                    )
                    .unwrap(),
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]
            .into(),
        }
    };

    // Negative twin 1: protected foreign-call defining copy must not be deleted even after forwarding.
    let mut foreign_func = build(true, false);
    super::forward_fixed_views(&mut foreign_func, env.physical(), None, None);
    assert_eq!(
        foreign_func.blocks[0].instructions.len(),
        2,
        "copy tagged with a normalized foreign-call operation must not be deleted"
    );

    // Negative twin 2: early_clobber copy must not be forwarded.
    let mut ec_func = build(false, true);
    super::forward_fixed_views(&mut ec_func, env.physical(), None, None);
    assert_eq!(ec_func.blocks[0].instructions.len(), 2);
    assert_eq!(
        ec_func.blocks[0].instructions[1].operands[0].virtual_register,
        VirtualRegisterId(1),
        "early_clobber copy must not be treated as a pure forwarding copy"
    );

    // Positive twin: plain copy forwards and deletes the dead intermediate copy.
    let mut plain_func = build(false, false);
    super::forward_fixed_views(&mut plain_func, env.physical(), None, None);
    assert_eq!(
        plain_func.blocks[0].instructions.len(),
        1,
        "unprotected dead alias copy should be removed after forwarding"
    );
    assert_eq!(
        plain_func.blocks[0].instructions[0].operands[0].virtual_register,
        VirtualRegisterId(0)
    );
}
