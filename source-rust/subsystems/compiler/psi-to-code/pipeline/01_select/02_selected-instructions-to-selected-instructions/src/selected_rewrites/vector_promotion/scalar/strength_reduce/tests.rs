// Unit tests for constant-multiply strength reduction, range-check folding, and shifted ALU fusion.

use super::collect_vreg_gpr_and_uses;
use register_environment::baseline_target_register_environment;
use register_model::RegisterOperandAccess;
use selected_instructions::*;
use semantic_vocabulary::{BlockId, EdgeId, MachineId};
use target::NativeTarget;

#[test]
fn collect_vreg_gpr_and_uses_counts_entry_defined_vregs() {
    let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let keys = env.selected_keys();
    let gpr_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;

    let def_op = |vreg: u32| SelectedOperand {
        operand: 0,
        virtual_register: VirtualRegisterId(vreg),
        access: RegisterOperandAccess::Def,
        class: gpr_class,
        fixed_view: None,
        tied_to: None,
        early_clobber: false,
    };
    let mk_inst = |id: u32,
                   key: register_model::RegisterConstraintKey,
                   kind: SelectedInstructionKind,
                   operands: Vec<SelectedOperand>| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: operands.into(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let u64_ty = semantic_vocabulary::ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .unwrap(),
    );
    let func = SelectedFunction {
        contracts: std::sync::Arc::new(SelectedFunctionContracts {
            structural_block_parameters: vec![],
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: target_vocabulary::TerminalPsiProvenance {
                operations: std::sync::Arc::from([]),
                edges: std::sync::Arc::from([]),
            },
            structural: None,
            local_storage_slots: vec![],
            outgoing_arguments: vec![],
            calls: vec![],
            normalized_foreign_calls: vec![],
            memory_accesses: vec![],
            boundary_settlements: vec![],
            virtual_registers: vec![
                VirtualRegister {
                    id: VirtualRegisterId(0),
                    scalar_type: u64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::ActivationOwner,
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(1),
                    scalar_type: u64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(1),
                        operand: 0,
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
            instructions: vec![
                mk_inst(
                    0,
                    keys.materialize_i64,
                    SelectedInstructionKind::MaterializeI64 {
                        value: semantic_vocabulary::IntegerValue::Unsigned(1),
                    },
                    vec![def_op(0)],
                ),
                mk_inst(
                    1,
                    keys.materialize_i64,
                    SelectedInstructionKind::MaterializeI64 {
                        value: semantic_vocabulary::IntegerValue::Unsigned(2),
                    },
                    vec![def_op(1)],
                ),
            ],
            terminator: SelectedTerminator::Return {
                instruction: mk_inst(
                    2,
                    keys.return_unit,
                    SelectedInstructionKind::ReturnUnit,
                    vec![],
                ),
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        }]
        .into(),
    };

    let (_is_gpr, defs, _uses, _pinned) = collect_vreg_gpr_and_uses(&func, gpr_class);
    assert_eq!(defs[0], 2, "ActivationOwner written once must have 2 defs");
    assert_eq!(
        defs[1], 1,
        "plain InstructionScratch written once has 1 def"
    );
}

#[test]
fn collect_vreg_gpr_and_uses_marks_spill_address_and_spill_slots_used_and_pinned() {
    let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let keys = env.selected_keys();
    let gpr_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let u64_ty = semantic_vocabulary::ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .unwrap(),
    );
    let mk_inst = |id: u32,
                   key: register_model::RegisterConstraintKey,
                   kind: SelectedInstructionKind,
                   operands: Vec<SelectedOperand>| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: operands.into(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let func = SelectedFunction {
        contracts: std::sync::Arc::new(SelectedFunctionContracts {
            structural_block_parameters: vec![],
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: target_vocabulary::TerminalPsiProvenance {
                operations: std::sync::Arc::from([]),
                edges: std::sync::Arc::from([]),
            },
            structural: None,
            local_storage_slots: vec![SelectedLocalStorageSlot {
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
            }],
            outgoing_arguments: vec![],
            calls: vec![],
            normalized_foreign_calls: vec![],
            memory_accesses: vec![],
            boundary_settlements: vec![],
            virtual_registers: vec![
                VirtualRegister {
                    id: VirtualRegisterId(0),
                    scalar_type: u64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(0),
                        operand: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(1),
                    scalar_type: u64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::SpillAddress {
                        instruction: SelectedInstructionId(0),
                        register: VirtualRegisterId(0),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(2),
                    scalar_type: u64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(0),
                        operand: 0,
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
            instructions: vec![],
            terminator: SelectedTerminator::Return {
                instruction: mk_inst(
                    0,
                    keys.return_unit,
                    SelectedInstructionKind::ReturnUnit,
                    vec![],
                ),
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        }]
        .into(),
    };

    let (_is_gpr, _defs, uses, pinned) = collect_vreg_gpr_and_uses(&func, gpr_class);
    assert!(
        uses[0] >= 1 && pinned[0],
        "SpillAddress target must be used and pinned"
    );
    assert!(
        uses[1] >= 1 && pinned[1],
        "SpillAddress vreg must be used and pinned"
    );
    assert!(
        uses[2] >= 1 && pinned[2],
        "Spill local slot register must be used and pinned"
    );
}

#[test]
fn flags_dead_after_respects_cross_block_flag_readers() {
    let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let keys = env.selected_keys();
    let cmp_row = env.constraint(keys.compare_i64).unwrap();
    let flag_units = &cmp_row.implicit_defs;
    assert!(!flag_units.is_empty(), "AArch64 compare must define flags");

    let gpr_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let def_op = |vreg: u32| SelectedOperand {
        operand: 0,
        virtual_register: VirtualRegisterId(vreg),
        access: RegisterOperandAccess::Def,
        class: gpr_class,
        fixed_view: None,
        tied_to: None,
        early_clobber: false,
    };
    let mk_inst = |id: u32,
                   key: register_model::RegisterConstraintKey,
                   kind: SelectedInstructionKind,
                   operands: Vec<SelectedOperand>,
                   implicit_uses: Vec<register_model::RegisterUnitId>,
                   implicit_defs: Vec<register_model::RegisterUnitId>| {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: operands.into(),
            implicit_uses: implicit_uses.into(),
            implicit_defs: implicit_defs.into(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        }
    };

    let jump_to = |target: u32| SelectedTerminator::Jump {
        instruction: mk_inst(
            10,
            keys.jump,
            SelectedInstructionKind::Jump,
            vec![],
            vec![],
            vec![],
        ),
        successor: SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: Some(EdgeId::new(1).unwrap()),
            block: SelectedBlockId(target),
            source_target: BlockId::new(u64::from(target) + 1).unwrap(),
            bindings: vec![],
            structural_bindings: vec![],
            structural_case: None,
            work: vec![],
        },
    };

    let reader_block = SelectedBlock {
        id: SelectedBlockId(1),
        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
        instructions: vec![mk_inst(
            2,
            keys.materialize_boolean,
            SelectedInstructionKind::MaterializeBooleanEqual,
            vec![def_op(0)],
            flag_units.clone(),
            vec![],
        )],
        terminator: SelectedTerminator::Return {
            instruction: mk_inst(
                3,
                keys.return_unit,
                SelectedInstructionKind::ReturnUnit,
                vec![],
                vec![],
                vec![],
            ),
            psi_return_edge: EdgeId::new(2).unwrap(),
        },
    };
    let clobber_block = SelectedBlock {
        id: SelectedBlockId(1),
        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
        instructions: vec![mk_inst(
            2,
            keys.compare_i64,
            SelectedInstructionKind::CompareI64Zero,
            vec![],
            vec![],
            flag_units.clone(),
        )],
        terminator: SelectedTerminator::Return {
            instruction: mk_inst(
                3,
                keys.return_unit,
                SelectedInstructionKind::ReturnUnit,
                vec![],
                vec![],
                vec![],
            ),
            psi_return_edge: EdgeId::new(2).unwrap(),
        },
    };

    let entry_block = SelectedBlock {
        id: SelectedBlockId(0),
        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
        instructions: vec![mk_inst(
            0,
            keys.materialize_i64,
            SelectedInstructionKind::MaterializeI64 {
                value: semantic_vocabulary::IntegerValue::Unsigned(0),
            },
            vec![def_op(0)],
            vec![],
            vec![],
        )],
        terminator: jump_to(1),
    };

    let blocks_live: SelectedBlocks = vec![entry_block.clone(), reader_block].into();
    let live_table = super::compute_flags_live_on_entry(&blocks_live, flag_units);
    assert!(
        live_table[1],
        "successor reading flags must mark entry live"
    );
    assert!(
        !super::flags_dead_after(
            &blocks_live[0].instructions,
            &blocks_live[0].terminator,
            0,
            flag_units,
            &live_table,
        ),
        "flags must not be considered dead when Jump successor reads them"
    );

    let blocks_dead: SelectedBlocks = vec![entry_block, clobber_block].into();
    let dead_table = super::compute_flags_live_on_entry(&blocks_dead, flag_units);
    assert!(
        !dead_table[1],
        "successor overwriting flags first must mark entry dead"
    );
    assert!(
        super::flags_dead_after(
            &blocks_dead[0].instructions,
            &blocks_dead[0].terminator,
            0,
            flag_units,
            &dead_table,
        ),
        "flags are dead when every successor overwrites flags before any read"
    );
}

#[test]
fn fold_branch_range_checks_guards_cross_block_flags_and_settlements() {
    use super::*;
    use semantic_vocabulary::ValueId;
    let env = register_environment::baseline_target_register_environment(
        target::NativeTarget::linux_x64(),
    )
    .unwrap();
    let keys = env.selected_keys();
    let cmp_row = env.constraint(keys.compare_i64_immediate).unwrap();
    let br_row = env.constraint(keys.conditional_branch).unwrap();
    let gpr_class = cmp_row.operands[0].class;
    let flag_units = env
        .physical()
        .model()
        .view_named("condition_flags")
        .unwrap()
        .units
        .clone();
    let ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let make_succ = |b: u32, edge: u32| SelectedSuccessor {
        role: SelectedSuccessorRole::Semantic,
        psi_edge: Some(EdgeId::new(u64::from(edge)).unwrap()),
        block: SelectedBlockId(b),
        source_target: BlockId::new(u64::from(b + 1)).unwrap(),
        bindings: vec![],
        structural_bindings: vec![],
        structural_case: None,
        work: vec![],
    };
    let make_settlement =
        |block: SelectedBlockId| selected_instructions::SelectedBoundarySettlement {
            block,
            instruction_index: 1,
            settlement:
                selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                    edge: EdgeId::new(1).unwrap(),
                    execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                        target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
                    ),
                    boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                    source: ValueId::new(1).unwrap(),
                },
        };
    let make_flag_reader = |inst_id: u32| SelectedInstruction {
        id: SelectedInstructionId(inst_id),
        kind: SelectedInstructionKind::MaterializeBooleanEqual,
        constraint: keys.materialize_boolean,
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
        implicit_uses: (flag_units.clone()).into(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let make_func = |flag_reader_block: Option<u32>, settled_block: Option<u32>| SelectedFunction {
        contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: target_vocabulary::TerminalPsiProvenance::default(),
            structural: None,
            local_storage_slots: vec![],
            outgoing_arguments: vec![],
            calls: vec![],
            normalized_foreign_calls: vec![],
            memory_accesses: vec![],
            boundary_settlements: settled_block
                .into_iter()
                .map(|b| make_settlement(SelectedBlockId(b)))
                .collect(),
            structural_block_parameters: vec![],
            virtual_registers: vec![
                VirtualRegister {
                    id: VirtualRegisterId(0),
                    class: gpr_class,
                    scalar_type: ty,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(1),
                    class: gpr_class,
                    scalar_type: ty,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(20),
                        operand: 0,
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
                instructions: vec![SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(10),
                    },
                    constraint: keys.compare_i64_immediate,
                    operands: make_operands(cmp_row, &[VirtualRegisterId(0)]).into(),
                    implicit_uses: (cmp_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (cmp_row.implicit_defs.as_slice()).into(),
                    clobbers: (cmp_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                }],
                terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::ConditionalBranchU64LessThan,
                        constraint: keys.conditional_branch,
                        operands: Default::default(),
                        implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (br_row.implicit_defs.as_slice()).into(),
                        clobbers: (br_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    when_less: make_succ(2, 1),
                    when_not_less: make_succ(1, 2),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: vec![SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(20),
                    },
                    constraint: keys.compare_i64_immediate,
                    operands: make_operands(cmp_row, &[VirtualRegisterId(0)]).into(),
                    implicit_uses: (cmp_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (cmp_row.implicit_defs.as_slice()).into(),
                    clobbers: (cmp_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                }],
                terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(4),
                        kind: SelectedInstructionKind::ConditionalBranchU64LessThan,
                        constraint: keys.conditional_branch,
                        operands: Default::default(),
                        implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (br_row.implicit_defs.as_slice()).into(),
                        clobbers: (br_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    when_less: make_succ(3, 3),
                    when_not_less: make_succ(2, 4),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                instructions: if flag_reader_block == Some(2) {
                    vec![make_flag_reader(20)]
                } else {
                    vec![]
                },
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(5),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(5).unwrap(),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(3),
                origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                instructions: if flag_reader_block == Some(3) {
                    vec![make_flag_reader(20)]
                } else {
                    vec![]
                },
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(6),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(6).unwrap(),
                },
            },
        ]
        .into(),
    };

    let mut plain = make_func(None, None);
    assert!(
        super::fold_branch_range_checks(&mut plain, &env, &keys, gpr_class),
        "should fold two-block range check when flags are dead and blocks are unsettled"
    );
    assert_eq!(plain.blocks.len(), 3);

    for (label, flag_block, settled_block) in [
        ("shared successor reads flags", Some(2), None),
        ("other successor reads flags", Some(3), None),
        ("first block has settlement", None, Some(0)),
        ("second block has settlement", None, Some(1)),
    ] {
        let mut func = make_func(flag_block, settled_block);
        assert!(
            !super::fold_branch_range_checks(&mut func, &env, &keys, gpr_class),
            "must not fold range check when {label}"
        );
        assert_eq!(func.blocks.len(), 4);
    }

    // Negative twin: non-Semantic successor role on `other2` must refuse folding.
    let mut non_semantic = make_func(None, None);
    if let SelectedTerminator::ConditionalBranchU64LessThan { when_less, .. } =
        &mut non_semantic.blocks[1].terminator
    {
        when_less.role = SelectedSuccessorRole::CaseDispatchContinuation;
    }
    assert!(
        !super::fold_branch_range_checks(&mut non_semantic, &env, &keys, gpr_class),
        "must not fold range check when other2 has a non-Semantic successor role"
    );
    assert_eq!(non_semantic.blocks.len(), 4);
}

#[test]
fn fold_select_range_checks_preserves_intervening_cmp2_flag_reader() {
    use super::*;
    use semantic_vocabulary::ValueId;
    let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let keys = env.selected_keys();
    let select_key = keys.select_i64.unwrap();
    let cmp_row = env.constraint(keys.compare_i64_immediate).unwrap();
    let mat_bool_row = env.constraint(keys.materialize_boolean).unwrap();
    let mat_i64_row = env.constraint(keys.materialize_i64).unwrap();
    let sel_row = env.constraint(select_key).unwrap();
    let gpr_class = cmp_row.operands[0].class;
    let ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let mk_vreg = |id: u32, entry: bool| VirtualRegister {
        id: VirtualRegisterId(id),
        class: gpr_class,
        scalar_type: ty,
        origin: if entry {
            VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            }
        } else {
            VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(id + 100),
                operand: 0,
            }
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let mk_inst = |id: u32,
                   key: register_model::RegisterConstraintKey,
                   row: &RegisterInstructionConstraint,
                   kind: SelectedInstructionKind,
                   regs: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: make_operands(row, regs).into(),
        implicit_uses: (row.implicit_uses.as_slice()).into(),
        implicit_defs: (row.implicit_defs.as_slice()).into(),
        clobbers: (row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let build = |with_intervening_reader: bool| {
        let mut instructions = vec![
            mk_inst(
                1,
                keys.materialize_i64,
                mat_i64_row,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(0),
                },
                &[VirtualRegisterId(2)],
            ),
            mk_inst(
                2,
                keys.compare_i64_immediate,
                cmp_row,
                SelectedInstructionKind::CompareI64Immediate {
                    immediate: IntegerValue::Unsigned(20),
                },
                &[VirtualRegisterId(0)],
            ),
            mk_inst(
                3,
                keys.materialize_boolean,
                mat_bool_row,
                SelectedInstructionKind::MaterializeBooleanU64LessThan,
                &[VirtualRegisterId(1)],
            ),
            mk_inst(
                4,
                keys.compare_i64_immediate,
                cmp_row,
                SelectedInstructionKind::CompareI64Immediate {
                    immediate: IntegerValue::Unsigned(10),
                },
                &[VirtualRegisterId(0)],
            ),
        ];
        if with_intervening_reader {
            instructions.push(mk_inst(
                5,
                keys.materialize_boolean,
                mat_bool_row,
                SelectedInstructionKind::MaterializeBooleanU64LessThan,
                &[VirtualRegisterId(4)],
            ));
        }
        instructions.push(mk_inst(
            6,
            select_key,
            sel_row,
            SelectedInstructionKind::SelectI64 {
                condition: SelectI64Condition::U64GreaterOrEqual,
            },
            &[
                VirtualRegisterId(1),
                VirtualRegisterId(2),
                VirtualRegisterId(3),
            ],
        ));

        SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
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
                virtual_registers: vec![
                    mk_vreg(0, true),
                    mk_vreg(1, false),
                    mk_vreg(2, false),
                    mk_vreg(3, false),
                    mk_vreg(4, false),
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions,
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(9),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]
            .into(),
        }
    };

    let mut plain = build(false);
    assert!(
        super::fold_select_range_checks(&mut plain, &env, &keys, gpr_class),
        "plain select range check should fold"
    );
    assert!(
        plain.blocks[0].instructions.iter().any(|inst| matches!(
            inst.kind,
            SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
        )),
        "folded select range check should materialize u64 <= (width - 1)"
    );

    let mut blocked = build(true);
    let original_len = blocked.blocks[0].instructions.len();
    assert!(
        !super::fold_select_range_checks(&mut blocked, &env, &keys, gpr_class),
        "must not overwrite cmp2 when an instruction between cmp2 and select reads flags"
    );
    assert_eq!(blocked.blocks[0].instructions.len(), original_len);

    // Positive: dst anchored as InstructionScratch { instruction: 6, operand: 2 } is rehomed to operand 0.
    let mut rehomed = build(false);
    std::sync::Arc::make_mut(&mut rehomed.contracts).virtual_registers[3].origin =
        VirtualRegisterOrigin::InstructionScratch {
            instruction: SelectedInstructionId(6),
            operand: 2,
        };
    assert!(super::fold_select_range_checks(
        &mut rehomed,
        &env,
        &keys,
        gpr_class
    ));
    assert_eq!(
        rehomed.virtual_registers[3].origin,
        VirtualRegisterOrigin::InstructionScratch {
            instruction: SelectedInstructionId(6),
            operand: 0,
        },
        "rewritten SelectI64 dst scratch origin must be rehomed from operand 2 to operand 0"
    );

    // Negative 1: another referenced vreg anchored to the SelectI64 instruction blocks folding.
    let mut anchored_other = build(false);
    std::sync::Arc::make_mut(&mut anchored_other.contracts).virtual_registers[2].origin =
        VirtualRegisterOrigin::InstructionScratch {
            instruction: SelectedInstructionId(6),
            operand: 1,
        };
    assert!(
        !super::fold_select_range_checks(&mut anchored_other, &env, &keys, gpr_class),
        "must not rewrite SelectI64 when another virtual register anchors its origin to it"
    );

    // Negative 2: early_clobber operand on SelectI64 blocks folding.
    let mut early_clobber_sel = build(false);
    early_clobber_sel.blocks[0].instructions[4].operands[2].early_clobber = true;
    assert!(
        !super::fold_select_range_checks(&mut early_clobber_sel, &env, &keys, gpr_class),
        "must not fold SelectI64 carrying an early_clobber operand"
    );
}

#[test]
fn fold_select_range_checks_invalidates_local_consts_on_overwrite() {
    use super::*;
    use semantic_vocabulary::ValueId;
    let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let keys = env.selected_keys();
    let select_key = keys.select_i64.unwrap();
    let cmp_row = env.constraint(keys.compare_i64_immediate).unwrap();
    let mat_bool_row = env.constraint(keys.materialize_boolean).unwrap();
    let mat_i64_row = env.constraint(keys.materialize_i64).unwrap();
    let sel_row = env.constraint(select_key).unwrap();
    let gpr_class = cmp_row.operands[0].class;
    let ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let mk_vreg = |id: u32, entry: bool| VirtualRegister {
        id: VirtualRegisterId(id),
        class: gpr_class,
        scalar_type: ty,
        origin: if entry {
            VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            }
        } else {
            VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(id + 200),
                operand: 0,
            }
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let mk_inst = |id: u32,
                   key: register_model::RegisterConstraintKey,
                   row: &RegisterInstructionConstraint,
                   kind: SelectedInstructionKind,
                   regs: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: make_operands(row, regs).into(),
        implicit_uses: (row.implicit_uses.as_slice()).into(),
        implicit_defs: (row.implicit_defs.as_slice()).into(),
        clobbers: (row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let wrap = |instructions: Vec<SelectedInstruction>, num_vregs: u32| SelectedFunction {
        contracts: std::sync::Arc::new(SelectedFunctionContracts {
            machine: MachineId::new(1).unwrap(),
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
            virtual_registers: (0..num_vregs).map(|id| mk_vreg(id, id == 0)).collect(),
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions,
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(99),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: keys.return_unit,
                    operands: Default::default(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        }]
        .into(),
    };

    // Case 1: v2 starts as MaterializeI64(0), is overwritten by MaterializeBoolean,
    // and is then passed as the false arm of SelectI64. It must NOT be treated as 0.
    let mut overwritten_by_mat_bool = wrap(
        vec![
            mk_inst(
                1,
                keys.materialize_i64,
                mat_i64_row,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(0),
                },
                &[VirtualRegisterId(2)],
            ),
            mk_inst(
                2,
                keys.compare_i64_immediate,
                cmp_row,
                SelectedInstructionKind::CompareI64Immediate {
                    immediate: IntegerValue::Unsigned(5),
                },
                &[VirtualRegisterId(0)],
            ),
            mk_inst(
                3,
                keys.materialize_boolean,
                mat_bool_row,
                SelectedInstructionKind::MaterializeBooleanU64LessThan,
                &[VirtualRegisterId(2)],
            ),
            mk_inst(
                4,
                keys.compare_i64_immediate,
                cmp_row,
                SelectedInstructionKind::CompareI64Immediate {
                    immediate: IntegerValue::Unsigned(20),
                },
                &[VirtualRegisterId(0)],
            ),
            mk_inst(
                5,
                keys.materialize_boolean,
                mat_bool_row,
                SelectedInstructionKind::MaterializeBooleanU64LessThan,
                &[VirtualRegisterId(1)],
            ),
            mk_inst(
                6,
                keys.compare_i64_immediate,
                cmp_row,
                SelectedInstructionKind::CompareI64Immediate {
                    immediate: IntegerValue::Unsigned(10),
                },
                &[VirtualRegisterId(0)],
            ),
            mk_inst(
                7,
                select_key,
                sel_row,
                SelectedInstructionKind::SelectI64 {
                    condition: SelectI64Condition::U64GreaterOrEqual,
                },
                &[
                    VirtualRegisterId(1),
                    VirtualRegisterId(2),
                    VirtualRegisterId(3),
                ],
            ),
        ],
        4,
    );
    assert!(
        !super::fold_select_range_checks(&mut overwritten_by_mat_bool, &env, &keys, gpr_class),
        "MaterializeBoolean overwrite must invalidate prior local constant 0"
    );

    // Case 2: v3 starts as MaterializeI64(0), is overwritten by a folded SelectI64,
    // and is then passed as the false arm of a second SelectI64. Only the first folds.
    let mut overwritten_by_select = wrap(
        vec![
            mk_inst(
                1,
                keys.materialize_i64,
                mat_i64_row,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(0),
                },
                &[VirtualRegisterId(2)],
            ),
            mk_inst(
                2,
                keys.materialize_i64,
                mat_i64_row,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(0),
                },
                &[VirtualRegisterId(3)],
            ),
            mk_inst(
                3,
                keys.compare_i64_immediate,
                cmp_row,
                SelectedInstructionKind::CompareI64Immediate {
                    immediate: IntegerValue::Unsigned(20),
                },
                &[VirtualRegisterId(0)],
            ),
            mk_inst(
                4,
                keys.materialize_boolean,
                mat_bool_row,
                SelectedInstructionKind::MaterializeBooleanU64LessThan,
                &[VirtualRegisterId(1)],
            ),
            mk_inst(
                5,
                keys.compare_i64_immediate,
                cmp_row,
                SelectedInstructionKind::CompareI64Immediate {
                    immediate: IntegerValue::Unsigned(10),
                },
                &[VirtualRegisterId(0)],
            ),
            mk_inst(
                6,
                select_key,
                sel_row,
                SelectedInstructionKind::SelectI64 {
                    condition: SelectI64Condition::U64GreaterOrEqual,
                },
                &[
                    VirtualRegisterId(1),
                    VirtualRegisterId(2),
                    VirtualRegisterId(3),
                ],
            ),
            mk_inst(
                7,
                keys.compare_i64_immediate,
                cmp_row,
                SelectedInstructionKind::CompareI64Immediate {
                    immediate: IntegerValue::Unsigned(40),
                },
                &[VirtualRegisterId(0)],
            ),
            mk_inst(
                8,
                keys.materialize_boolean,
                mat_bool_row,
                SelectedInstructionKind::MaterializeBooleanU64LessThan,
                &[VirtualRegisterId(4)],
            ),
            mk_inst(
                9,
                keys.compare_i64_immediate,
                cmp_row,
                SelectedInstructionKind::CompareI64Immediate {
                    immediate: IntegerValue::Unsigned(30),
                },
                &[VirtualRegisterId(0)],
            ),
            mk_inst(
                10,
                select_key,
                sel_row,
                SelectedInstructionKind::SelectI64 {
                    condition: SelectI64Condition::U64GreaterOrEqual,
                },
                &[
                    VirtualRegisterId(4),
                    VirtualRegisterId(3),
                    VirtualRegisterId(5),
                ],
            ),
        ],
        6,
    );
    assert!(
        super::fold_select_range_checks(&mut overwritten_by_select, &env, &keys, gpr_class),
        "first select range check should fold"
    );
    assert!(
        overwritten_by_select.blocks[0]
            .instructions
            .iter()
            .any(|inst| matches!(inst.kind, SelectedInstructionKind::SelectI64 { .. })),
        "second select range check must not fold using stale local constant 0 for v3"
    );
}

#[test]
fn shifted_alu_and_select_range_respect_inlined_obligations_traps_and_unclaimed_work() {
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
    use semantic_vocabulary::{
        IntegerSign, IntegerType, IntegerValue, ObligationId, OperationId, ScalarType, ValueId,
    };

    let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let keys = env.selected_keys();
    let add_row = env.constraint(keys.add_i64).unwrap();
    let ext_row = env.constraint(keys.extend_integer_word).unwrap();
    let mat_i64_row = env.constraint(keys.materialize_i64).unwrap();
    let cmp_row = env.constraint(keys.compare_i64_immediate).unwrap();
    let mat_bool_row = env.constraint(keys.materialize_boolean).unwrap();
    let select_key = keys.for_semantic(MachineSemanticKind::SelectI64).unwrap();
    let sel_row = env.constraint(select_key).unwrap();
    let gpr_class = add_row.operands[0].class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let mk_vreg = |id: u32, entry: bool| VirtualRegister {
        id: VirtualRegisterId(id),
        class: gpr_class,
        scalar_type: u64_ty,
        origin: if entry {
            VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(u64::from(id) + 1).unwrap(),
                parameter_index: id as usize,
            }
        } else {
            VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(id + 50),
                operand: 0,
            }
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let mk_inst =
        |id: u32,
         constraint: register_model::RegisterConstraintKey,
         row: &register_model::RegisterInstructionConstraint,
         kind: SelectedInstructionKind,
         vregs: &[VirtualRegisterId],
         provenance: SelectedInstructionProvenance| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint,
            operands: (super::make_operands(row, vregs)).into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance,
        };
    let wrap = |insts: Vec<SelectedInstruction>, vreg_count: u32| SelectedFunction {
        contracts: std::sync::Arc::new(SelectedFunctionContracts {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: target_vocabulary::TerminalPsiProvenance::default(),
            structural: None,
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            structural_block_parameters: Vec::new(),
            virtual_registers: (0..vreg_count).map(|id| mk_vreg(id, id < 2)).collect(),
        }),
        entry_block: SelectedBlockId(0),
        blocks: SelectedBlocks::from(vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: insts,
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(99),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: keys.return_unit,
                    operands: Default::default(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        }]),
    };

    let claimed_work_prov = || {
        let op_id = OperationId::new(1).unwrap();
        let mut p = SelectedInstructionProvenance::default();
        p.operations.push(op_id);
        p.work.push(WorkSettlement {
            site: PsiProvenance::Operation(op_id),
            units: 1,
        });
        p
    };

    // 1. Shifted-ALU fusion: work-bearing shift must not cross trapping ExactRemainderI64,
    //    must not cross intervening inlined_obligations, and must not merge unclaimed work.
    let build_shift_add = |sh_prov: SelectedInstructionProvenance,
                           mid: Option<SelectedInstruction>| {
        let mut insts = vec![mk_inst(
            1,
            keys.extend_integer_word,
            ext_row,
            SelectedInstructionKind::ShiftLeftI64Immediate { shift: 2 },
            &[VirtualRegisterId(0), VirtualRegisterId(2)],
            sh_prov,
        )];
        if let Some(m) = mid {
            insts.push(m);
        }
        insts.push(mk_inst(
            3,
            keys.add_i64,
            add_row,
            SelectedInstructionKind::WrappingAddI64,
            &[
                VirtualRegisterId(1),
                VirtualRegisterId(2),
                VirtualRegisterId(3),
            ],
            SelectedInstructionProvenance::default(),
        ));
        wrap(insts, 5)
    };

    let mut plain_shift = build_shift_add(claimed_work_prov(), None);
    assert!(
        super::fuse_shifted_alu_and_adds(&mut plain_shift, &env, &keys, gpr_class),
        "work-bearing shift without intervening barriers should fuse"
    );

    let trap_mid = mk_inst(
        2,
        keys.add_i64,
        add_row,
        SelectedInstructionKind::ExactRemainderI64 {
            obligation: ObligationId::new(2).unwrap(),
            accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32]),
        },
        &[
            VirtualRegisterId(0),
            VirtualRegisterId(1),
            VirtualRegisterId(4),
        ],
        SelectedInstructionProvenance::default(),
    );
    let mut trap_shift = build_shift_add(claimed_work_prov(), Some(trap_mid));
    assert!(
        !super::fuse_shifted_alu_and_adds(&mut trap_shift, &env, &keys, gpr_class),
        "work-bearing shift must not fuse across trapping ExactRemainderI64"
    );

    let mut obl_prov = SelectedInstructionProvenance::default();
    obl_prov.push_inlined_obligation(MachineId::new(9).unwrap(), ObligationId::new(1).unwrap());
    let obl_mid = mk_inst(
        2,
        keys.add_i64,
        add_row,
        SelectedInstructionKind::WrappingAddI64,
        &[
            VirtualRegisterId(0),
            VirtualRegisterId(1),
            VirtualRegisterId(4),
        ],
        obl_prov,
    );
    let mut obl_shift = build_shift_add(claimed_work_prov(), Some(obl_mid));
    assert!(
        !super::fuse_shifted_alu_and_adds(&mut obl_shift, &env, &keys, gpr_class),
        "work-bearing shift must not fuse across intervening inlined_obligations"
    );

    let mut unclaimed_work = SelectedInstructionProvenance::default();
    unclaimed_work.work.push(WorkSettlement {
        site: PsiProvenance::Operation(OperationId::new(7).unwrap()),
        units: 1,
    });
    let mut unclaimed_shift = build_shift_add(unclaimed_work, None);
    assert!(
        !super::fuse_shifted_alu_and_adds(&mut unclaimed_shift, &env, &keys, gpr_class),
        "shift with unclaimed work site must not fuse"
    );

    // 2. Select range check folding: inlined_obligations on compare or intervening trap
    //    with work-bearing compare must block folding.
    let build_select_range = |cmp1_prov: SelectedInstructionProvenance, mid_trap: bool| {
        let mut insts = vec![
            mk_inst(
                1,
                keys.materialize_i64,
                mat_i64_row,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(0),
                },
                &[VirtualRegisterId(2)],
                SelectedInstructionProvenance::default(),
            ),
            mk_inst(
                2,
                keys.compare_i64_immediate,
                cmp_row,
                SelectedInstructionKind::CompareI64Immediate {
                    immediate: IntegerValue::Unsigned(20),
                },
                &[VirtualRegisterId(0)],
                cmp1_prov,
            ),
            mk_inst(
                3,
                keys.materialize_boolean,
                mat_bool_row,
                SelectedInstructionKind::MaterializeBooleanU64LessThan,
                &[VirtualRegisterId(3)],
                SelectedInstructionProvenance::default(),
            ),
        ];
        if mid_trap {
            insts.push(mk_inst(
                4,
                keys.add_i64,
                add_row,
                SelectedInstructionKind::ExactRemainderI64 {
                    obligation: ObligationId::new(3).unwrap(),
                    accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes(
                        [1; 32],
                    ),
                },
                &[
                    VirtualRegisterId(0),
                    VirtualRegisterId(1),
                    VirtualRegisterId(5),
                ],
                SelectedInstructionProvenance::default(),
            ));
        }
        insts.push(mk_inst(
            5,
            keys.compare_i64_immediate,
            cmp_row,
            SelectedInstructionKind::CompareI64Immediate {
                immediate: IntegerValue::Unsigned(10),
            },
            &[VirtualRegisterId(0)],
            SelectedInstructionProvenance::default(),
        ));
        insts.push(mk_inst(
            6,
            select_key,
            sel_row,
            SelectedInstructionKind::SelectI64 {
                condition: SelectI64Condition::U64GreaterOrEqual,
            },
            &[
                VirtualRegisterId(3),
                VirtualRegisterId(2),
                VirtualRegisterId(4),
            ],
            SelectedInstructionProvenance::default(),
        ));
        wrap(insts, 6)
    };

    let mut ok_sel = build_select_range(claimed_work_prov(), false);
    assert!(
        super::fold_select_range_checks(&mut ok_sel, &env, &keys, gpr_class),
        "work-bearing select range check without barriers should fold"
    );

    let mut inlined_obl_cmp = SelectedInstructionProvenance::default();
    inlined_obl_cmp
        .push_inlined_obligation(MachineId::new(9).unwrap(), ObligationId::new(1).unwrap());
    let mut obl_sel = build_select_range(inlined_obl_cmp, false);
    assert!(
        !super::fold_select_range_checks(&mut obl_sel, &env, &keys, gpr_class),
        "select range check with inlined_obligations must not fold"
    );

    let mut trap_sel = build_select_range(claimed_work_prov(), true);
    assert!(
        !super::fold_select_range_checks(&mut trap_sel, &env, &keys, gpr_class),
        "work-bearing select range check must not move work across trapping ExactRemainderI64"
    );
}

#[test]
fn signed_remainder_by_power_of_two_preserves_scratch_operand_invariants() {
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, IntegerValue, MachineId, ObligationId,
        ScalarType, ValueId,
    };

    let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let keys = env.selected_keys();
    let mat_row = env.constraint(keys.materialize_i64).unwrap();
    let rem_row = env.constraint(keys.remainder_i64).unwrap();
    let ret_row = env.constraint(keys.return_i64).unwrap();
    let gpr_class = mat_row.operands[0].class;
    let ty = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());

    let mut function = SelectedFunction {
        contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
            machine: MachineId::new(1).unwrap(),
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
            virtual_registers: vec![
                VirtualRegister {
                    id: VirtualRegisterId(0),
                    class: gpr_class,
                    scalar_type: ty,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(1),
                    class: gpr_class,
                    scalar_type: ty,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(1),
                        operand: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(2),
                    class: gpr_class,
                    scalar_type: ty,
                    origin: VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(2),
                        source_value: ValueId::new(2).unwrap(),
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
            instructions: vec![
                SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Signed(8),
                    },
                    constraint: keys.materialize_i64,
                    operands: (super::make_operands(mat_row, &[VirtualRegisterId(1)])).into(),
                    implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                    clobbers: (mat_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::ExactRemainderI64 {
                        obligation: ObligationId::new(1).unwrap(),
                        accepted_fact:
                            optimization_core::AcceptedObligationFactIdentity::from_bytes([7; 32]),
                    },
                    constraint: keys.remainder_i64,
                    operands: (super::make_operands(
                        rem_row,
                        &[
                            VirtualRegisterId(0),
                            VirtualRegisterId(1),
                            VirtualRegisterId(2),
                        ],
                    ))
                    .into(),
                    implicit_uses: (rem_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (rem_row.implicit_defs.as_slice()).into(),
                    clobbers: (rem_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
            ],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::ReturnScalar,
                    constraint: keys.return_i64,
                    operands: (super::make_operands(ret_row, &[VirtualRegisterId(2)])).into(),
                    implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                    clobbers: (ret_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        }]
        .into(),
    };

    assert!(
        super::strength_reduce_constant_multiplies(&mut function, &env, &keys, gpr_class),
        "signed remainder by power of two should strength-reduce"
    );
    assert!(
        function.blocks[0].instructions.iter().any(|inst| matches!(
            inst.kind,
            SelectedInstructionKind::ShiftLeftI64Immediate { shift: 3 }
        )),
        "expected ShiftLeftI64Immediate shift=3 in lowered signed remainder"
    );
    selected_instructions::verify_selected_function_invariants(&function)
        .expect("lowered signed remainder must preserve all InstructionScratch operand bounds");
}

#[test]
fn fuse_shifted_alu_guards_implicit_defs_and_use_early_clobber() {
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ScalarType, ValueId,
    };

    let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let keys = env.selected_keys();
    let ext_row = env.constraint(keys.extend_integer_word).unwrap();
    let add_row = env.constraint(keys.add_i64).unwrap();
    let ret_row = env.constraint(keys.return_i64).unwrap();
    let gpr_class = add_row.operands[0].class;
    let flag_unit = env.constraint(keys.compare_i64).unwrap().implicit_defs[0];
    let ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let build = |add_implicit_def: bool, shift_use_early_clobber: bool| {
        let mut sh_ops =
            super::make_operands(ext_row, &[VirtualRegisterId(0), VirtualRegisterId(2)]);
        if shift_use_early_clobber {
            sh_ops[0].early_clobber = true;
        }
        SelectedFunction {
            contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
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
                virtual_registers: vec![
                    VirtualRegister {
                        id: VirtualRegisterId(0),
                        class: gpr_class,
                        scalar_type: ty,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(1).unwrap(),
                            parameter_index: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(1),
                        class: gpr_class,
                        scalar_type: ty,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(2).unwrap(),
                            parameter_index: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(2),
                        class: gpr_class,
                        scalar_type: ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(1),
                            operand: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(3),
                        class: gpr_class,
                        scalar_type: ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(2),
                            operand: 2,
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
                instructions: vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::ShiftLeftI64Immediate { shift: 2 },
                        constraint: keys.extend_integer_word,
                        operands: (sh_ops).into(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::WrappingAddI64,
                        constraint: keys.add_i64,
                        operands: (super::make_operands(
                            add_row,
                            &[
                                VirtualRegisterId(1),
                                VirtualRegisterId(2),
                                VirtualRegisterId(3),
                            ],
                        ))
                        .into(),
                        implicit_uses: Default::default(),
                        implicit_defs: (if add_implicit_def {
                            vec![flag_unit]
                        } else {
                            vec![]
                        })
                        .into(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::ReturnScalar,
                        constraint: keys.return_i64,
                        operands: (super::make_operands(ret_row, &[VirtualRegisterId(3)])).into(),
                        implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                        clobbers: (ret_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]
            .into(),
        }
    };

    let mut clean = build(false, false);
    assert!(super::fuse_shifted_alu_and_adds(
        &mut clean, &env, &keys, gpr_class
    ));
    let mut implicit_def_add = build(true, false);
    assert!(
        !super::fuse_shifted_alu_and_adds(&mut implicit_def_add, &env, &keys, gpr_class),
        "must not overwrite an add instruction with non-empty implicit_defs"
    );
    let mut early_clobber_shift = build(false, true);
    assert!(
        !super::fuse_shifted_alu_and_adds(&mut early_clobber_shift, &env, &keys, gpr_class),
        "must not fuse across an early_clobber shift Use operand"
    );
}

#[test]
fn strength_reduce_power_of_two_multiplies_to_shift_on_x86_and_aarch64() {
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunction,
        SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
        SelectedInstructionKind, SelectedInstructionProvenance, SelectedTerminator,
        VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, IntegerValue, MachineId, ScalarType, ValueId,
    };

    let i64_type = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());

    for target in [NativeTarget::linux_x64(), NativeTarget::macos_arm64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let gpr_class = env.constraint(keys.add_i64).unwrap().operands[0].class;
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let mul_row = env.constraint(keys.multiply_i64).unwrap();
        let ret_row = env.constraint(keys.return_i64).unwrap();

        let build_function = |virtual_registers: Vec<VirtualRegister>,
                              instructions: Vec<SelectedInstruction>,
                              return_vreg: VirtualRegisterId,
                              return_id: SelectedInstructionId| {
            SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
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
                }),
                entry_block: SelectedBlockId(0),
                blocks: vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions,
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: return_id,
                            kind: SelectedInstructionKind::ReturnScalar,
                            constraint: keys.return_i64,
                            operands: (super::make_operands(ret_row, &[return_vreg])).into(),
                            implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                            implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                            clobbers: (ret_row.clobbers.as_slice()).into(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(1).unwrap(),
                    },
                }]
                .into(),
            }
        };

        let make_mul_vregs = || {
            vec![
                VirtualRegister {
                    id: VirtualRegisterId(0),
                    class: gpr_class,
                    scalar_type: i64_type,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(1),
                    class: gpr_class,
                    scalar_type: i64_type,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(0),
                        operand: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(2),
                    class: gpr_class,
                    scalar_type: i64_type,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(1),
                        operand: 2,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ]
        };

        // Positive twins: WrappingMultiplyI64 by 2, 4, 8, 64 lowers to ShiftLeftI64Immediate.
        for (factor, expected_shift) in [(2u64, 1u8), (4, 2), (8, 3), (64, 6)] {
            let mut function = build_function(
                make_mul_vregs(),
                vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(0),
                        kind: SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Unsigned(u128::from(factor)),
                        },
                        constraint: keys.materialize_i64,
                        operands: (super::make_operands(mat_row, &[VirtualRegisterId(1)])).into(),
                        implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                        clobbers: (mat_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::WrappingMultiplyI64,
                        constraint: keys.multiply_i64,
                        operands: (super::make_operands(
                            mul_row,
                            &[
                                VirtualRegisterId(0),
                                VirtualRegisterId(1),
                                VirtualRegisterId(2),
                            ],
                        ))
                        .into(),
                        implicit_uses: (mul_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (mul_row.implicit_defs.as_slice()).into(),
                        clobbers: (mul_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ],
                VirtualRegisterId(2),
                SelectedInstructionId(2),
            );

            assert!(
                super::strength_reduce_constant_multiplies(&mut function, &env, &keys, gpr_class,),
                "expected strength reduction for factor {factor} on {target:?}"
            );
            assert_eq!(
                function.blocks[0].instructions[1].kind,
                SelectedInstructionKind::ShiftLeftI64Immediate {
                    shift: expected_shift,
                },
                "expected shift {expected_shift} for factor {factor} on {target:?}"
            );
        }

        // Negative twin: non-power-of-2 factor (7) does not lower to ShiftLeftI64Immediate.
        let mut non_pow2_function = build_function(
            make_mul_vregs(),
            vec![
                SelectedInstruction {
                    id: SelectedInstructionId(0),
                    kind: SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(7),
                    },
                    constraint: keys.materialize_i64,
                    operands: (super::make_operands(mat_row, &[VirtualRegisterId(1)])).into(),
                    implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                    clobbers: (mat_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::WrappingMultiplyI64,
                    constraint: keys.multiply_i64,
                    operands: (super::make_operands(
                        mul_row,
                        &[
                            VirtualRegisterId(0),
                            VirtualRegisterId(1),
                            VirtualRegisterId(2),
                        ],
                    ))
                    .into(),
                    implicit_uses: (mul_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (mul_row.implicit_defs.as_slice()).into(),
                    clobbers: (mul_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
            ],
            VirtualRegisterId(2),
            SelectedInstructionId(2),
        );
        super::strength_reduce_constant_multiplies(&mut non_pow2_function, &env, &keys, gpr_class);
        assert!(
            matches!(
                non_pow2_function.blocks[0].instructions[1].kind,
                SelectedInstructionKind::WrappingMultiplyI64
                    | SelectedInstructionKind::WrappingMultiplyI64Immediate { immediate: 7 }
            ),
            "non-power-of-2 multiply must remain a multiply on {target:?}"
        );

        // WrappingMultiplyI64Immediate: power-of-2/0/1 reduces, non-power-of-2 (3, 5, 6, -4) stays multiply.
        if let Some(mul_imm_key) = keys.multiply_i64_immediate
            && let Some(mul_imm_row) = env.constraint(mul_imm_key)
        {
            let build_imm = |immediate: i32| {
                build_function(
                    vec![
                        VirtualRegister {
                            id: VirtualRegisterId(0),
                            class: gpr_class,
                            scalar_type: i64_type,
                            origin: VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(1).unwrap(),
                                parameter_index: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                        VirtualRegister {
                            id: VirtualRegisterId(1),
                            class: gpr_class,
                            scalar_type: i64_type,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(0),
                                operand: 1,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        },
                    ],
                    vec![SelectedInstruction {
                        id: SelectedInstructionId(0),
                        kind: SelectedInstructionKind::WrappingMultiplyI64Immediate { immediate },
                        constraint: mul_imm_key,
                        operands: (super::make_operands(
                            mul_imm_row,
                            &[VirtualRegisterId(0), VirtualRegisterId(1)],
                        ))
                        .into(),
                        implicit_uses: (mul_imm_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (mul_imm_row.implicit_defs.as_slice()).into(),
                        clobbers: (mul_imm_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    }],
                    VirtualRegisterId(1),
                    SelectedInstructionId(1),
                )
            };

            for (immediate, expected_kind) in [
                (
                    0,
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(0),
                    },
                ),
                (1, SelectedInstructionKind::CopyI64),
                (
                    2,
                    SelectedInstructionKind::ShiftLeftI64Immediate { shift: 1 },
                ),
                (
                    4,
                    SelectedInstructionKind::ShiftLeftI64Immediate { shift: 2 },
                ),
                (
                    8,
                    SelectedInstructionKind::ShiftLeftI64Immediate { shift: 3 },
                ),
                (
                    64,
                    SelectedInstructionKind::ShiftLeftI64Immediate { shift: 6 },
                ),
            ] {
                let mut function = build_imm(immediate);
                assert!(super::strength_reduce_constant_multiplies(
                    &mut function,
                    &env,
                    &keys,
                    gpr_class,
                ));
                assert_eq!(function.blocks[0].instructions[0].kind, expected_kind);
            }

            for non_pow2 in [3, 5, 6, -4] {
                let mut function = build_imm(non_pow2);
                assert!(!super::strength_reduce_constant_multiplies(
                    &mut function,
                    &env,
                    &keys,
                    gpr_class,
                ));
                assert_eq!(
                    function.blocks[0].instructions[0].kind,
                    SelectedInstructionKind::WrappingMultiplyI64Immediate {
                        immediate: non_pow2,
                    }
                );
            }
        }
    }
}
