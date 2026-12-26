// Unit tests for diamond if-conversion and substitution target tracking.

use super::arm_lowering_and_branch_extract::*;
use super::diamond_rewrite::*;
use super::*;
use operation_operands::values::ValueBinding;

#[test]
fn resolved_subst_targets_tracks_chain_endpoints_in_linear_time() {
    let mut subst: TrackedVregMap<VirtualRegisterId> = TrackedVregMap::new();
    subst.insert(VirtualRegisterId(1), VirtualRegisterId(2));
    subst.insert(VirtualRegisterId(2), VirtualRegisterId(3));
    subst.insert(VirtualRegisterId(3), VirtualRegisterId(7));
    subst.insert(VirtualRegisterId(5), VirtualRegisterId(9));
    let targets = collect_resolved_subst_targets(&subst);
    assert!(targets.contains(7));
    assert!(targets.contains(9));
    assert!(!targets.contains(1));
    assert!(!targets.contains(2));
    assert!(!targets.contains(3));
    assert!(!targets.contains(5));
}

#[test]
fn direct_local_ranges_disjoint_refuses_u32_max_overflow_overlap() {
    let slot_a = LocalStorageSlotId::Boundary {
        operation: semantic_vocabulary::OperationId::new(1).unwrap(),
    };
    let slot_b = LocalStorageSlotId::Boundary {
        operation: semantic_vocabulary::OperationId::new(2).unwrap(),
    };
    // Positive cases: distinct local slots or adjacent non-overlapping ranges.
    assert!(direct_local_ranges_disjoint(
        slot_a,
        8,
        8,
        FrameStorageSlotId::Local(slot_b),
        8,
        8,
    ));
    assert!(direct_local_ranges_disjoint(
        slot_a,
        8,
        8,
        FrameStorageSlotId::Local(slot_a),
        0,
        8,
    ));
    assert!(direct_local_ranges_disjoint(
        slot_a,
        0,
        8,
        FrameStorageSlotId::Local(slot_a),
        8,
        8,
    ));
    // Negative cases: overlapping at u32::MAX must not saturate to false disjointness.
    assert!(!direct_local_ranges_disjoint(
        slot_a,
        u32::MAX,
        8,
        FrameStorageSlotId::Local(slot_a),
        u32::MAX,
        8,
    ));
    assert!(!direct_local_ranges_disjoint(
        slot_a,
        u32::MAX - 4,
        8,
        FrameStorageSlotId::Local(slot_a),
        u32::MAX - 2,
        4,
    ));
}

#[test]
fn small_vreg_set_inline_overflow_and_symmetric_difference() {
    let mut a = SmallVregSet::new();
    let mut b = SmallVregSet::new();
    for id in [7u32, 2, 5, 2, 9] {
        a.insert(VirtualRegisterId(id));
    }
    assert!(a.buf.overflow.is_empty());
    assert_eq!(
        a.as_slice(),
        &[
            VirtualRegisterId(2),
            VirtualRegisterId(5),
            VirtualRegisterId(7),
            VirtualRegisterId(9),
        ]
    );
    for id in [9u32, 5, 2, 7] {
        b.insert(VirtualRegisterId(id));
    }
    assert!(!a.has_symmetric_difference(&b));
    assert!(a.all_symmetric_difference(&b, |_| false));

    // Spill past SMALL_VREG_INLINE_CAP (8) while inserting out of order and with duplicates.
    for id in [100u32, 50, 1, 80, 60, 40, 30, 50, 20] {
        a.insert(VirtualRegisterId(id));
    }
    assert!(!a.buf.overflow.is_empty());
    assert_eq!(a.len(), 12);
    assert!(a.as_slice().windows(2).all(|w| w[0] < w[1]));
    assert!(a.contains(&VirtualRegisterId(1)));
    assert!(a.contains(&VirtualRegisterId(100)));
    assert!(!a.contains(&VirtualRegisterId(99)));

    // Symmetric difference against b = {2, 5, 7, 9} is {1, 20, 30, 40, 50, 60, 80, 100}.
    assert!(a.has_symmetric_difference(&b));
    let mut seen = Vec::new();
    assert!(a.all_symmetric_difference(&b, |v| {
        seen.push(v.0);
        true
    }));
    assert_eq!(seen, vec![1, 20, 30, 40, 50, 60, 80, 100]);
    assert!(!a.all_symmetric_difference(&b, |v| v.0 != 60));
}

#[test]
fn small_vreg_remap_inline_overwrite_and_overflow() {
    let mut remap = SmallVregRemap::new();
    remap.insert(VirtualRegisterId(1000), VirtualRegisterId(2000));
    remap.insert(VirtualRegisterId(1001), VirtualRegisterId(2001));
    remap.insert(VirtualRegisterId(1000), VirtualRegisterId(3000));
    assert!(remap.buf.overflow.is_empty());
    assert_eq!(
        remap.get(VirtualRegisterId(1000)),
        Some(VirtualRegisterId(3000))
    );
    assert_eq!(
        remap.get(VirtualRegisterId(1001)),
        Some(VirtualRegisterId(2001))
    );
    assert_eq!(remap.get(VirtualRegisterId(999)), None);

    // Spill past inline capacity (8) and verify lookup + overwrite in overflow mode.
    for i in 2u32..12u32 {
        remap.insert(VirtualRegisterId(1000 + i), VirtualRegisterId(2000 + i));
    }
    assert!(!remap.buf.overflow.is_empty());
    remap.insert(VirtualRegisterId(1011), VirtualRegisterId(9999));
    assert_eq!(
        remap.get(VirtualRegisterId(1000)),
        Some(VirtualRegisterId(3000))
    );
    assert_eq!(
        remap.get(VirtualRegisterId(1010)),
        Some(VirtualRegisterId(2010))
    );
    assert_eq!(
        remap.get(VirtualRegisterId(1011)),
        Some(VirtualRegisterId(9999))
    );
    assert_eq!(remap.get(VirtualRegisterId(5555)), None);
}

fn test_i64_scalar() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).expect("i64"))
}

fn test_vreg(id: u32, class: RegisterClassId, origin: VirtualRegisterOrigin) -> VirtualRegister {
    VirtualRegister {
        id: VirtualRegisterId(id),
        scalar_type: test_i64_scalar(),
        class,
        origin,
        entry_fixed_view: None,
        definition_site: None,
    }
}

fn test_function(
    virtual_registers: Vec<VirtualRegister>,
    boundary_settlements: Vec<selected_instructions::SelectedBoundarySettlement>,
    blocks: Vec<SelectedBlock>,
) -> SelectedFunction {
    SelectedFunction {
        contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: semantic_vocabulary::MachineId::new(1).unwrap(),
            attachment: None,
            provenance: target_vocabulary::TerminalPsiProvenance {
                operations: Vec::new(),
                edges: Vec::new(),
            },
            structural: None,
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements,
            virtual_registers,
        }),
        entry_block: SelectedBlockId(0),
        blocks: SelectedBlocks::from(blocks),
    }
}

#[test]
fn return_diamond_refuses_arm_boundary_settlements_and_unclaimed_edge_work() {
    let env = register_environment::baseline_target_register_environment(
        target::NativeTarget::linux_arm64(),
    )
    .unwrap();
    let keys = env.selected_keys();
    let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let cmp_row = env.constraint(keys.compare_i64_zero).unwrap();
    let br_row = env.constraint(keys.conditional_branch).unwrap();
    let ret_row = env.constraint(keys.return_i64).unwrap();
    let mat_row = env.constraint(keys.materialize_i64).unwrap();

    let make_return_diamond = |unclaimed_edge_work: bool, settlement_in_then: bool| {
        let taken_edge = semantic_vocabulary::EdgeId::new(1).unwrap();
        let other_edge = semantic_vocabulary::EdgeId::new(9).unwrap();
        let taken_work = vec![operation_evidence::provenance::WorkSettlement {
            site: operation_evidence::provenance::PsiProvenance::Edge(if unclaimed_edge_work {
                other_edge
            } else {
                taken_edge
            }),
            units: 1,
        }];
        let header = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(1).unwrap()),
            instructions: vec![SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::CompareI64Zero,
                constraint: keys.compare_i64_zero,
                operands: (vec![SelectedOperand {
                    operand: 0,
                    virtual_register: VirtualRegisterId(0),
                    access: RegisterOperandAccess::Use,
                    class: gpr,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                }])
                .into(),
                implicit_uses: (cmp_row.implicit_uses.as_slice()).into(),
                implicit_defs: (cmp_row.implicit_defs.as_slice()).into(),
                clobbers: (cmp_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            }],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::ConditionalBranchNonZero,
                    constraint: keys.conditional_branch,
                    operands: Default::default(),
                    implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (br_row.implicit_defs.as_slice()).into(),
                    clobbers: (br_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                when_nonzero: selected_instructions::SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(taken_edge),
                    block: SelectedBlockId(1),
                    source_target: semantic_vocabulary::BlockId::new(2).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: taken_work,
                },
                when_zero: selected_instructions::SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(semantic_vocabulary::EdgeId::new(2).unwrap()),
                    block: SelectedBlockId(2),
                    source_target: semantic_vocabulary::BlockId::new(3).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        };
        let then_block = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(2).unwrap()),
            instructions: vec![SelectedInstruction {
                id: SelectedInstructionId(3),
                kind: SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(10),
                },
                constraint: keys.materialize_i64,
                operands: (vec![SelectedOperand {
                    operand: 0,
                    virtual_register: VirtualRegisterId(1),
                    access: RegisterOperandAccess::Def,
                    class: gpr,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                }])
                .into(),
                implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                clobbers: (mat_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            }],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(4),
                    kind: SelectedInstructionKind::ReturnScalar,
                    constraint: keys.return_i64,
                    operands: (vec![SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(1),
                        access: RegisterOperandAccess::Use,
                        class: gpr,
                        fixed_view: ret_row.operands[0].fixed_view,
                        tied_to: None,
                        early_clobber: false,
                    }])
                    .into(),
                    implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                    clobbers: (ret_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: semantic_vocabulary::EdgeId::new(3).unwrap(),
            },
        };
        let else_block = SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(3).unwrap()),
            instructions: vec![SelectedInstruction {
                id: SelectedInstructionId(5),
                kind: SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(20),
                },
                constraint: keys.materialize_i64,
                operands: (vec![SelectedOperand {
                    operand: 0,
                    virtual_register: VirtualRegisterId(2),
                    access: RegisterOperandAccess::Def,
                    class: gpr,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                }])
                .into(),
                implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                clobbers: (mat_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            }],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(6),
                    kind: SelectedInstructionKind::ReturnScalar,
                    constraint: keys.return_i64,
                    operands: (vec![SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(2),
                        access: RegisterOperandAccess::Use,
                        class: gpr,
                        fixed_view: ret_row.operands[0].fixed_view,
                        tied_to: None,
                        early_clobber: false,
                    }])
                    .into(),
                    implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                    clobbers: (ret_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: semantic_vocabulary::EdgeId::new(4).unwrap(),
            },
        };
        let settlements = if settlement_in_then {
            vec![selected_instructions::SelectedBoundarySettlement {
                block: SelectedBlockId(1),
                instruction_index: 0,
                settlement:
                    selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                        edge: semantic_vocabulary::EdgeId::new(3).unwrap(),
                        execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                            target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
                        ),
                        boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                        source: ValueId::new(1).unwrap(),
                    },
            }]
        } else {
            Vec::new()
        };
        test_function(
            vec![
                test_vreg(
                    0,
                    gpr,
                    VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                ),
                test_vreg(
                    1,
                    gpr,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(3),
                        source_value: ValueId::new(2).unwrap(),
                    },
                ),
                test_vreg(
                    2,
                    gpr,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(5),
                        source_value: ValueId::new(3).unwrap(),
                    },
                ),
            ],
            settlements,
            vec![header, then_block, else_block],
        )
    };

    let mut clean = make_return_diamond(false, false);
    assert!(
        if_convert_diamonds(&mut clean, &env, &keys, gpr),
        "return diamond with claimed edge work should convert"
    );

    let mut unclaimed_work = make_return_diamond(true, false);
    assert!(
        !if_convert_diamonds(&mut unclaimed_work, &env, &keys, gpr),
        "must refuse return diamond when taken edge work settles an unclaimed site"
    );

    let mut with_settlement = make_return_diamond(false, true);
    assert!(
        !if_convert_diamonds(&mut with_settlement, &env, &keys, gpr),
        "must refuse return diamond when a return arm holds a boundary settlement"
    );
}

#[test]
fn diamond_refuses_zero_cmp_branch_when_join_reads_live_flags() {
    let env = register_environment::baseline_target_register_environment(
        target::NativeTarget::linux_arm64(),
    )
    .unwrap();
    let keys = env.selected_keys();
    let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let br_nz_key = keys.branch_if_zero.expect("aarch64 cbnz");
    let br_nz_row = env.constraint(br_nz_key).unwrap();
    let mat_row = env.constraint(keys.materialize_i64).unwrap();
    let cmp_row = env.constraint(keys.compare_i64_zero).unwrap();
    let jump_row = env.constraint(keys.jump).unwrap();
    let ret_row = env.constraint(keys.return_i64).unwrap();
    let mat_bool_row = env.constraint(keys.materialize_boolean).unwrap();

    let make_diamond = |join_reads_flags: bool| {
        let header = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(1).unwrap()),
            instructions: vec![SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::CompareI64Zero,
                constraint: keys.compare_i64_zero,
                operands: (vec![SelectedOperand {
                    operand: 0,
                    virtual_register: VirtualRegisterId(1),
                    access: RegisterOperandAccess::Use,
                    class: gpr,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                }])
                .into(),
                implicit_uses: (cmp_row.implicit_uses.as_slice()).into(),
                implicit_defs: (cmp_row.implicit_defs.as_slice()).into(),
                clobbers: (cmp_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            }],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::BranchIfNonZeroI64,
                    constraint: br_nz_key,
                    operands: (vec![SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(0),
                        access: RegisterOperandAccess::Use,
                        class: gpr,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    }])
                    .into(),
                    implicit_uses: (br_nz_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (br_nz_row.implicit_defs.as_slice()).into(),
                    clobbers: (br_nz_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                when_nonzero: selected_instructions::SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(semantic_vocabulary::EdgeId::new(1).unwrap()),
                    block: SelectedBlockId(1),
                    source_target: semantic_vocabulary::BlockId::new(2).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
                when_zero: selected_instructions::SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(semantic_vocabulary::EdgeId::new(2).unwrap()),
                    block: SelectedBlockId(2),
                    source_target: semantic_vocabulary::BlockId::new(3).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        };
        let then_block = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(2).unwrap()),
            instructions: vec![SelectedInstruction {
                id: SelectedInstructionId(3),
                kind: SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(11),
                },
                constraint: keys.materialize_i64,
                operands: (vec![SelectedOperand {
                    operand: 0,
                    virtual_register: VirtualRegisterId(2),
                    access: RegisterOperandAccess::Def,
                    class: gpr,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                }])
                .into(),
                implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                clobbers: (mat_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            }],
            terminator: SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(4),
                    kind: SelectedInstructionKind::Jump,
                    constraint: keys.jump,
                    operands: Default::default(),
                    implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
                    clobbers: (jump_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                successor: selected_instructions::SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(semantic_vocabulary::EdgeId::new(3).unwrap()),
                    block: SelectedBlockId(3),
                    source_target: semantic_vocabulary::BlockId::new(4).unwrap(),
                    bindings: vec![SelectedValueBinding {
                        semantic: operation_operands::values::ValueBinding {
                            argument: ValueId::new(3).unwrap(),
                            parameter: ValueId::new(5).unwrap(),
                            scalar_type: test_i64_scalar(),
                        },
                        transport: SelectedValueTransport::Registers {
                            argument: VirtualRegisterId(2),
                            parameter: VirtualRegisterId(4),
                        },
                    }],
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        };
        let else_block = SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(3).unwrap()),
            instructions: vec![SelectedInstruction {
                id: SelectedInstructionId(5),
                kind: SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(22),
                },
                constraint: keys.materialize_i64,
                operands: (vec![SelectedOperand {
                    operand: 0,
                    virtual_register: VirtualRegisterId(3),
                    access: RegisterOperandAccess::Def,
                    class: gpr,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                }])
                .into(),
                implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                clobbers: (mat_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            }],
            terminator: SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(6),
                    kind: SelectedInstructionKind::Jump,
                    constraint: keys.jump,
                    operands: Default::default(),
                    implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
                    clobbers: (jump_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                successor: selected_instructions::SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(semantic_vocabulary::EdgeId::new(4).unwrap()),
                    block: SelectedBlockId(3),
                    source_target: semantic_vocabulary::BlockId::new(4).unwrap(),
                    bindings: vec![SelectedValueBinding {
                        semantic: operation_operands::values::ValueBinding {
                            argument: ValueId::new(4).unwrap(),
                            parameter: ValueId::new(5).unwrap(),
                            scalar_type: test_i64_scalar(),
                        },
                        transport: SelectedValueTransport::Registers {
                            argument: VirtualRegisterId(3),
                            parameter: VirtualRegisterId(4),
                        },
                    }],
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        };
        let join_insts = if join_reads_flags {
            vec![SelectedInstruction {
                id: SelectedInstructionId(7),
                kind: SelectedInstructionKind::MaterializeBooleanEqual,
                constraint: keys.materialize_boolean,
                operands: (vec![SelectedOperand {
                    operand: 0,
                    virtual_register: VirtualRegisterId(5),
                    access: RegisterOperandAccess::Def,
                    class: gpr,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                }])
                .into(),
                implicit_uses: (mat_bool_row.implicit_uses.as_slice()).into(),
                implicit_defs: (mat_bool_row.implicit_defs.as_slice()).into(),
                clobbers: (mat_bool_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            }]
        } else {
            Vec::new()
        };
        let join_block = SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(4).unwrap()),
            instructions: join_insts,
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(8),
                    kind: SelectedInstructionKind::ReturnScalar,
                    constraint: keys.return_i64,
                    operands: (vec![SelectedOperand {
                        operand: 0,
                        virtual_register: if join_reads_flags {
                            VirtualRegisterId(5)
                        } else {
                            VirtualRegisterId(4)
                        },
                        access: RegisterOperandAccess::Use,
                        class: gpr,
                        fixed_view: ret_row.operands[0].fixed_view,
                        tied_to: None,
                        early_clobber: false,
                    }])
                    .into(),
                    implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                    clobbers: (ret_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: semantic_vocabulary::EdgeId::new(5).unwrap(),
            },
        };
        test_function(
            vec![
                test_vreg(
                    0,
                    gpr,
                    VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                ),
                test_vreg(
                    1,
                    gpr,
                    VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(2).unwrap(),
                        parameter_index: 1,
                    },
                ),
                test_vreg(
                    2,
                    gpr,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(3),
                        source_value: ValueId::new(3).unwrap(),
                    },
                ),
                test_vreg(
                    3,
                    gpr,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(5),
                        source_value: ValueId::new(4).unwrap(),
                    },
                ),
                test_vreg(
                    4,
                    gpr,
                    VirtualRegisterOrigin::BlockParameter {
                        block: SelectedBlockId(3),
                        source_value: ValueId::new(5).unwrap(),
                        parameter_index: 0,
                    },
                ),
                test_vreg(
                    5,
                    gpr,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(7),
                        source_value: ValueId::new(6).unwrap(),
                    },
                ),
            ],
            Vec::new(),
            vec![header, then_block, else_block, join_block],
        )
    };

    let mut flags_dead = make_diamond(false);
    assert!(
        if_convert_diamonds(&mut flags_dead, &env, &keys, gpr),
        "BranchIfNonZeroI64 diamond should convert when join does not read live flags"
    );

    let mut flags_live = make_diamond(true);
    assert!(
        !if_convert_diamonds(&mut flags_live, &env, &keys, gpr),
        "must refuse BranchIfNonZeroI64 diamond when join reads live-on-entry flags"
    );
}

#[test]
fn triangle_refuses_single_arm_mdef_defined_only_in_trailing_flag_group() {
    let env = register_environment::baseline_target_register_environment(
        target::NativeTarget::linux_arm64(),
    )
    .unwrap();
    let keys = env.selected_keys();
    let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let cmp_row = env.constraint(keys.compare_i64_zero).unwrap();
    let br_row = env.constraint(keys.conditional_branch).unwrap();
    let mat_row = env.constraint(keys.materialize_i64).unwrap();
    let jump_row = env.constraint(keys.jump).unwrap();
    let ret_row = env.constraint(keys.return_i64).unwrap();

    let make_triangle = |def_after_compare: bool| {
        let cmp = SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::CompareI64Zero,
            constraint: keys.compare_i64_zero,
            operands: (vec![SelectedOperand {
                operand: 0,
                virtual_register: VirtualRegisterId(0),
                access: RegisterOperandAccess::Use,
                class: gpr,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }])
            .into(),
            implicit_uses: (cmp_row.implicit_uses.as_slice()).into(),
            implicit_defs: (cmp_row.implicit_defs.as_slice()).into(),
            clobbers: (cmp_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let init_mdef = SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(1),
            },
            constraint: keys.materialize_i64,
            operands: (vec![SelectedOperand {
                operand: 0,
                virtual_register: VirtualRegisterId(1),
                access: RegisterOperandAccess::Def,
                class: gpr,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }])
            .into(),
            implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
            implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
            clobbers: (mat_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let header_insts = if def_after_compare {
            vec![cmp, init_mdef]
        } else {
            vec![init_mdef, cmp]
        };
        let header = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(1).unwrap()),
            instructions: header_insts,
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::ConditionalBranchNonZero,
                    constraint: keys.conditional_branch,
                    operands: Default::default(),
                    implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (br_row.implicit_defs.as_slice()).into(),
                    clobbers: (br_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                when_nonzero: selected_instructions::SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(semantic_vocabulary::EdgeId::new(1).unwrap()),
                    block: SelectedBlockId(1),
                    source_target: semantic_vocabulary::BlockId::new(2).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
                when_zero: selected_instructions::SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(semantic_vocabulary::EdgeId::new(2).unwrap()),
                    block: SelectedBlockId(2),
                    source_target: semantic_vocabulary::BlockId::new(3).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        };
        let then_block = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(2).unwrap()),
            instructions: vec![SelectedInstruction {
                id: SelectedInstructionId(4),
                kind: SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(2),
                },
                constraint: keys.materialize_i64,
                operands: (vec![SelectedOperand {
                    operand: 0,
                    virtual_register: VirtualRegisterId(1),
                    access: RegisterOperandAccess::Def,
                    class: gpr,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                }])
                .into(),
                implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                clobbers: (mat_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            }],
            terminator: SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(5),
                    kind: SelectedInstructionKind::Jump,
                    constraint: keys.jump,
                    operands: Default::default(),
                    implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
                    clobbers: (jump_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                successor: selected_instructions::SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(semantic_vocabulary::EdgeId::new(3).unwrap()),
                    block: SelectedBlockId(2),
                    source_target: semantic_vocabulary::BlockId::new(3).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        };
        let join_block = SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(3).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(6),
                    kind: SelectedInstructionKind::ReturnScalar,
                    constraint: keys.return_i64,
                    operands: (vec![SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(1),
                        access: RegisterOperandAccess::Use,
                        class: gpr,
                        fixed_view: ret_row.operands[0].fixed_view,
                        tied_to: None,
                        early_clobber: false,
                    }])
                    .into(),
                    implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                    clobbers: (ret_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: semantic_vocabulary::EdgeId::new(4).unwrap(),
            },
        };
        test_function(
            vec![
                test_vreg(
                    0,
                    gpr,
                    VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                ),
                test_vreg(
                    1,
                    gpr,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(2),
                        source_value: ValueId::new(2).unwrap(),
                    },
                ),
            ],
            Vec::new(),
            vec![header, then_block, join_block],
        )
    };

    let mut before_compare = make_triangle(false);
    assert!(
        if_convert_diamonds(&mut before_compare, &env, &keys, gpr),
        "triangle should convert when single-arm mdef is defined before trailing flag group"
    );

    let mut in_trailing_group = make_triangle(true);
    assert!(
        !if_convert_diamonds(&mut in_trailing_group, &env, &keys, gpr),
        "must refuse triangle when single-arm mdef is only defined inside trailing flag group"
    );
}

#[test]
fn shared_mdef_copy_elision_preserves_pre_branch_value_across_war_overwrite() {
    let env = register_environment::baseline_target_register_environment(
        target::NativeTarget::linux_arm64(),
    )
    .unwrap();
    let keys = env.selected_keys();
    let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let cmp_row = env.constraint(keys.compare_i64_zero).unwrap();
    let br_row = env.constraint(keys.conditional_branch).unwrap();
    let mat_row = env.constraint(keys.materialize_i64).unwrap();
    let copy_row = env.constraint(keys.copy_i64).unwrap();
    let jump_row = env.constraint(keys.jump).unwrap();
    let ret_row = env.constraint(keys.return_i64).unwrap();

    let op = |idx: u16, reg: u32, access: RegisterOperandAccess| SelectedOperand {
        operand: idx,
        virtual_register: VirtualRegisterId(reg),
        access,
        class: gpr,
        fixed_view: None,
        tied_to: None,
        early_clobber: false,
    };
    let mk_mat = |id: u32, dst: u32, val: u128| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind: SelectedInstructionKind::MaterializeI64 {
            value: IntegerValue::Unsigned(val),
        },
        constraint: keys.materialize_i64,
        operands: (vec![op(0, dst, RegisterOperandAccess::Def)]).into(),
        implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
        implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
        clobbers: (mat_row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let mk_jump_term = |id: u32, target: u32, src_blk: u64, edge: u64| SelectedTerminator::Jump {
        instruction: SelectedInstruction {
            id: SelectedInstructionId(id),
            kind: SelectedInstructionKind::Jump,
            constraint: keys.jump,
            operands: Default::default(),
            implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
            implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
            clobbers: (jump_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        successor: selected_instructions::SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: Some(semantic_vocabulary::EdgeId::new(edge).unwrap()),
            block: SelectedBlockId(target),
            source_target: semantic_vocabulary::BlockId::new(src_blk).unwrap(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        },
    };

    // Header defines d1 = 5, d2 = 99, then branches on v0.
    let header = SelectedBlock {
        id: SelectedBlockId(0),
        origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(1).unwrap()),
        instructions: vec![
            mk_mat(1, 1, 5),
            mk_mat(2, 2, 99),
            SelectedInstruction {
                id: SelectedInstructionId(3),
                kind: SelectedInstructionKind::CompareI64Zero,
                constraint: keys.compare_i64_zero,
                operands: (vec![op(0, 0, RegisterOperandAccess::Use)]).into(),
                implicit_uses: (cmp_row.implicit_uses.as_slice()).into(),
                implicit_defs: (cmp_row.implicit_defs.as_slice()).into(),
                clobbers: (cmp_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
        ],
        terminator: SelectedTerminator::ConditionalBranch {
            instruction: SelectedInstruction {
                id: SelectedInstructionId(4),
                kind: SelectedInstructionKind::ConditionalBranchNonZero,
                constraint: keys.conditional_branch,
                operands: Default::default(),
                implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                implicit_defs: (br_row.implicit_defs.as_slice()).into(),
                clobbers: (br_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
            when_nonzero: selected_instructions::SelectedSuccessor {
                role: SelectedSuccessorRole::Semantic,
                psi_edge: Some(semantic_vocabulary::EdgeId::new(1).unwrap()),
                block: SelectedBlockId(1),
                source_target: semantic_vocabulary::BlockId::new(2).unwrap(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
            when_zero: selected_instructions::SelectedSuccessor {
                role: SelectedSuccessorRole::Semantic,
                psi_edge: Some(semantic_vocabulary::EdgeId::new(2).unwrap()),
                block: SelectedBlockId(2),
                source_target: semantic_vocabulary::BlockId::new(3).unwrap(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
        },
    };
    // Then arm: d2 = CopyI64(d1) (reads pre-branch d1 = 5), then d1 = 10.
    let then_block = SelectedBlock {
        id: SelectedBlockId(1),
        origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(2).unwrap()),
        instructions: vec![
            SelectedInstruction {
                id: SelectedInstructionId(5),
                kind: SelectedInstructionKind::CopyI64,
                constraint: keys.copy_i64,
                operands: (vec![
                    op(0, 1, RegisterOperandAccess::Use),
                    op(1, 2, RegisterOperandAccess::Def),
                ])
                .into(),
                implicit_uses: (copy_row.implicit_uses.as_slice()).into(),
                implicit_defs: (copy_row.implicit_defs.as_slice()).into(),
                clobbers: (copy_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
            mk_mat(6, 1, 10),
        ],
        terminator: mk_jump_term(7, 3, 4, 3),
    };
    // Else arm: d1 = 20 (d2 remains 99).
    let else_block = SelectedBlock {
        id: SelectedBlockId(2),
        origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(3).unwrap()),
        instructions: vec![mk_mat(8, 1, 20)],
        terminator: mk_jump_term(9, 3, 4, 4),
    };
    let join_block = SelectedBlock {
        id: SelectedBlockId(3),
        origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(4).unwrap()),
        instructions: Vec::new(),
        terminator: SelectedTerminator::Return {
            instruction: SelectedInstruction {
                id: SelectedInstructionId(10),
                kind: SelectedInstructionKind::ReturnScalar,
                constraint: keys.return_i64,
                operands: (vec![SelectedOperand {
                    operand: 0,
                    virtual_register: VirtualRegisterId(2),
                    access: RegisterOperandAccess::Use,
                    class: gpr,
                    fixed_view: ret_row.operands[0].fixed_view,
                    tied_to: None,
                    early_clobber: false,
                }])
                .into(),
                implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                clobbers: (ret_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
            psi_return_edge: semantic_vocabulary::EdgeId::new(5).unwrap(),
        },
    };

    let mut func = test_function(
        vec![
            test_vreg(
                0,
                gpr,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
            ),
            test_vreg(
                1,
                gpr,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(1),
                    source_value: ValueId::new(2).unwrap(),
                },
            ),
            test_vreg(
                2,
                gpr,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(2),
                    source_value: ValueId::new(3).unwrap(),
                },
            ),
        ],
        Vec::new(),
        vec![header, then_block, else_block, join_block],
    );

    assert!(if_convert_diamonds(&mut func, &env, &keys, gpr));
    let insts = &func.blocks[0].instructions;
    let sel_d1_idx = insts
        .iter()
        .position(|inst| {
            matches!(inst.kind, SelectedInstructionKind::SelectI64 { .. })
                && inst.operands[2].virtual_register == VirtualRegisterId(1)
        })
        .expect("expected SelectI64 defining d1");
    let sel_d2_idx = insts
        .iter()
        .position(|inst| {
            matches!(inst.kind, SelectedInstructionKind::SelectI64 { .. })
                && inst.operands[2].virtual_register == VirtualRegisterId(2)
        })
        .expect("expected SelectI64 defining d2");
    assert!(sel_d1_idx < sel_d2_idx);
    let d2_true_src = insts[sel_d2_idx].operands[0].virtual_register;
    assert_ne!(
        d2_true_src,
        VirtualRegisterId(1),
        "SelectI64 for d2 must read a saved pre-branch copy, not d1 after SelectI64 overwrote d1"
    );
    assert!(
        insts[..sel_d1_idx].iter().any(|inst| {
            inst.kind == SelectedInstructionKind::CopyI64
                && inst.operands[0].virtual_register == VirtualRegisterId(1)
                && inst.operands[1].virtual_register == d2_true_src
        }),
        "pre-branch CopyI64(d1 -> fresh) must execute before SelectI64 overwrites d1"
    );
}

#[test]
fn diamond_refuses_substituting_multidef_or_spilled_join_parameter() {
    let env = register_environment::baseline_target_register_environment(
        target::NativeTarget::linux_arm64(),
    )
    .unwrap();
    let keys = env.selected_keys();
    let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let cmp_row = env.constraint(keys.compare_i64_zero).unwrap();
    let br_row = env.constraint(keys.conditional_branch).unwrap();
    let mat_row = env.constraint(keys.materialize_i64).unwrap();
    let jump_row = env.constraint(keys.jump).unwrap();
    let ret_row = env.constraint(keys.return_i64).unwrap();

    let op = |idx: u16, reg: u32, access: RegisterOperandAccess| SelectedOperand {
        operand: idx,
        virtual_register: VirtualRegisterId(reg),
        access,
        class: gpr,
        fixed_view: None,
        tied_to: None,
        early_clobber: false,
    };
    let mk_mat = |id: u32, dst: u32, val: u128| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind: SelectedInstructionKind::MaterializeI64 {
            value: IntegerValue::Unsigned(val),
        },
        constraint: keys.materialize_i64,
        operands: (vec![op(0, dst, RegisterOperandAccess::Def)]).into(),
        implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
        implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
        clobbers: (mat_row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let build_case = |redef_arg_in_join: bool, spill_param: bool| {
        let arg_v = VirtualRegisterId(1);
        let param_v = VirtualRegisterId(2);
        let mk_binding = || {
            vec![SelectedValueBinding {
                semantic: operation_operands::values::ValueBinding {
                    argument: ValueId::new(2).unwrap(),
                    parameter: ValueId::new(3).unwrap(),
                    scalar_type: test_i64_scalar(),
                },
                transport: SelectedValueTransport::Registers {
                    argument: arg_v,
                    parameter: param_v,
                },
            }]
        };
        let header = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(1).unwrap()),
            instructions: vec![
                mk_mat(1, 1, 5),
                SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::CompareI64Zero,
                    constraint: keys.compare_i64_zero,
                    operands: (vec![op(0, 0, RegisterOperandAccess::Use)]).into(),
                    implicit_uses: (cmp_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (cmp_row.implicit_defs.as_slice()).into(),
                    clobbers: (cmp_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
            ],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::ConditionalBranchNonZero,
                    constraint: keys.conditional_branch,
                    operands: Default::default(),
                    implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (br_row.implicit_defs.as_slice()).into(),
                    clobbers: (br_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                when_nonzero: selected_instructions::SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(semantic_vocabulary::EdgeId::new(1).unwrap()),
                    block: SelectedBlockId(1),
                    source_target: semantic_vocabulary::BlockId::new(2).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
                when_zero: selected_instructions::SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(semantic_vocabulary::EdgeId::new(2).unwrap()),
                    block: SelectedBlockId(2),
                    source_target: semantic_vocabulary::BlockId::new(3).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        };
        let then_block = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(2).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(4),
                    kind: SelectedInstructionKind::Jump,
                    constraint: keys.jump,
                    operands: Default::default(),
                    implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
                    clobbers: (jump_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                successor: selected_instructions::SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(semantic_vocabulary::EdgeId::new(3).unwrap()),
                    block: SelectedBlockId(3),
                    source_target: semantic_vocabulary::BlockId::new(4).unwrap(),
                    bindings: mk_binding(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        };
        let else_block = SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(3).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(5),
                    kind: SelectedInstructionKind::Jump,
                    constraint: keys.jump,
                    operands: Default::default(),
                    implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
                    clobbers: (jump_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                successor: selected_instructions::SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(semantic_vocabulary::EdgeId::new(4).unwrap()),
                    block: SelectedBlockId(3),
                    source_target: semantic_vocabulary::BlockId::new(4).unwrap(),
                    bindings: mk_binding(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        };
        let join_insts = if redef_arg_in_join {
            vec![mk_mat(6, 1, 999)]
        } else {
            Vec::new()
        };
        let join_block = SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(4).unwrap()),
            instructions: join_insts,
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(7),
                    kind: SelectedInstructionKind::ReturnScalar,
                    constraint: keys.return_i64,
                    operands: (vec![SelectedOperand {
                        operand: 0,
                        virtual_register: param_v,
                        access: RegisterOperandAccess::Use,
                        class: gpr,
                        fixed_view: ret_row.operands[0].fixed_view,
                        tied_to: None,
                        early_clobber: false,
                    }])
                    .into(),
                    implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                    clobbers: (ret_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: semantic_vocabulary::EdgeId::new(5).unwrap(),
            },
        };
        let mut func = test_function(
            vec![
                test_vreg(
                    0,
                    gpr,
                    VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                ),
                test_vreg(
                    1,
                    gpr,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(1),
                        source_value: ValueId::new(2).unwrap(),
                    },
                ),
                test_vreg(
                    2,
                    gpr,
                    VirtualRegisterOrigin::BlockParameter {
                        block: SelectedBlockId(3),
                        source_value: ValueId::new(3).unwrap(),
                        parameter_index: 0,
                    },
                ),
            ],
            Vec::new(),
            vec![header, then_block, else_block, join_block],
        );
        if spill_param {
            std::sync::Arc::make_mut(&mut func.contracts)
                .local_storage_slots
                .push(selected_instructions::SelectedLocalStorageSlot {
                    id: LocalStorageSlotId::Spill { register: param_v },
                    byte_size: 8,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(
                        LocalStorageSlotId::Spill { register: param_v },
                    ),
                });
        }
        func
    };

    // Positive twin: single-def non-spilled argument substitutes into join param.
    let mut clean = build_case(false, false);
    assert!(if_convert_diamonds(&mut clean, &env, &keys, gpr));
    assert!(
        !clean
            .virtual_registers
            .iter()
            .any(|r| r.id == VirtualRegisterId(2)),
        "clean single-def join param should substitute and be removed"
    );

    // Negative twin 1: multi-def argument redefined in join must NOT be substituted.
    let mut multidef = build_case(true, false);
    assert!(if_convert_diamonds(&mut multidef, &env, &keys, gpr));
    assert_eq!(
        terminator_instruction(&multidef.blocks[1].terminator).operands[0].virtual_register,
        VirtualRegisterId(2),
        "join return must keep BlockParameter v2 instead of reading post-redef multi-def v1"
    );

    // Negative twin 2: spill-referenced join param must NOT be substituted/deleted.
    let mut spilled = build_case(false, true);
    assert!(if_convert_diamonds(&mut spilled, &env, &keys, gpr));
    assert!(
        spilled
            .virtual_registers
            .iter()
            .any(|r| r.id == VirtualRegisterId(2)),
        "spill-referenced join param must remain in virtual_registers"
    );
}

#[test]
fn diamond_preserves_jump_work_without_doubling_and_rejects_mismatched_jump_work() {
    let env = register_environment::baseline_target_register_environment(
        target::NativeTarget::linux_arm64(),
    )
    .unwrap();
    let keys = env.selected_keys();
    let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let cmp_row = env.constraint(keys.compare_i64_zero).unwrap();
    let br_row = env.constraint(keys.conditional_branch).unwrap();
    let jump_row = env.constraint(keys.jump).unwrap();
    let ret_row = env.constraint(keys.return_unit).unwrap();

    let mk_work_prov = |op_raw: u64, units: u64| {
        let op_id = semantic_vocabulary::OperationId::new(op_raw).unwrap();
        let mut prov = SelectedInstructionProvenance::default();
        prov.operations.push(op_id);
        prov.work
            .push(operation_evidence::provenance::WorkSettlement {
                site: operation_evidence::provenance::PsiProvenance::Operation(op_id),
                units,
            });
        prov
    };

    let build_case = |else_units: u64| {
        let header = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(1).unwrap()),
            instructions: vec![SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::CompareI64Zero,
                constraint: keys.compare_i64_zero,
                operands: (vec![SelectedOperand {
                    operand: 0,
                    virtual_register: VirtualRegisterId(0),
                    access: RegisterOperandAccess::Use,
                    class: gpr,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                }])
                .into(),
                implicit_uses: (cmp_row.implicit_uses.as_slice()).into(),
                implicit_defs: (cmp_row.implicit_defs.as_slice()).into(),
                clobbers: (cmp_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            }],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::ConditionalBranchNonZero,
                    constraint: keys.conditional_branch,
                    operands: Default::default(),
                    implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (br_row.implicit_defs.as_slice()).into(),
                    clobbers: (br_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                when_nonzero: selected_instructions::SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(semantic_vocabulary::EdgeId::new(1).unwrap()),
                    block: SelectedBlockId(1),
                    source_target: semantic_vocabulary::BlockId::new(2).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
                when_zero: selected_instructions::SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(semantic_vocabulary::EdgeId::new(2).unwrap()),
                    block: SelectedBlockId(2),
                    source_target: semantic_vocabulary::BlockId::new(3).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        };
        let then_block = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(2).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::Jump,
                    constraint: keys.jump,
                    operands: Default::default(),
                    implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
                    clobbers: (jump_row.clobbers.as_slice()).into(),
                    provenance: mk_work_prov(10, 1),
                },
                successor: selected_instructions::SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(semantic_vocabulary::EdgeId::new(3).unwrap()),
                    block: SelectedBlockId(3),
                    source_target: semantic_vocabulary::BlockId::new(4).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        };
        let else_block = SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(3).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(4),
                    kind: SelectedInstructionKind::Jump,
                    constraint: keys.jump,
                    operands: Default::default(),
                    implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
                    clobbers: (jump_row.clobbers.as_slice()).into(),
                    provenance: mk_work_prov(20, else_units),
                },
                successor: selected_instructions::SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(semantic_vocabulary::EdgeId::new(4).unwrap()),
                    block: SelectedBlockId(3),
                    source_target: semantic_vocabulary::BlockId::new(4).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        };
        let join_block = SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(4).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(5),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: keys.return_unit,
                    operands: Default::default(),
                    implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                    clobbers: (ret_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: semantic_vocabulary::EdgeId::new(5).unwrap(),
            },
        };
        test_function(
            vec![test_vreg(
                0,
                gpr,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
            )],
            Vec::new(),
            vec![header, then_block, else_block, join_block],
        )
    };

    // Positive twin: equal jump work (1 vs 1 on distinct sites) converts without doubling to 2.
    let mut equal_work = build_case(1);
    assert!(if_convert_diamonds(&mut equal_work, &env, &keys, gpr));
    let jump_prov = &terminator_instruction(&equal_work.blocks[0].terminator).provenance;
    assert!(jump_prov.work_settles_only_claimed_sites());
    assert_eq!(
        work_units(&jump_prov.work),
        1,
        "merging then and else jump work must not double total settled work units"
    );

    // Negative twin: mismatched jump work (1 vs 2) must refuse diamond conversion.
    let mut mismatched_work = build_case(2);
    assert!(
        !if_convert_diamonds(&mut mismatched_work, &env, &keys, gpr),
        "mismatched then vs else jump instruction work must block diamond conversion"
    );

    // Negative twin 2: `inlined_obligations` on header branch must block diamond conversion.
    let mut branch_inlined_obl = build_case(1);
    cleanup::term_prov_mut(&mut branch_inlined_obl.blocks[0].terminator).push_inlined_obligation(
        semantic_vocabulary::MachineId::new(9).unwrap(),
        semantic_vocabulary::ObligationId::new(1).unwrap(),
    );
    assert!(
        !if_convert_diamonds(&mut branch_inlined_obl, &env, &keys, gpr),
        "branch carrying inlined_obligations must block diamond conversion"
    );

    // Negative twin 3: `inlined_obligations` on arm jump must block following the arm chain.
    let mut arm_inlined_obl = build_case(1);
    cleanup::term_prov_mut(&mut arm_inlined_obl.blocks[1].terminator).push_inlined_obligation(
        semantic_vocabulary::MachineId::new(9).unwrap(),
        semantic_vocabulary::ObligationId::new(2).unwrap(),
    );
    assert!(
        !if_convert_diamonds(&mut arm_inlined_obl, &env, &keys, gpr),
        "arm jump carrying inlined_obligations must block diamond conversion"
    );

    // Positive twin 2: one arm's Jump carries folded Operation work while the other arm's
    // Jump carries none, and the work-bearing arm has a surviving pure instruction.
    // Conversion re-homes the folded Operation work onto that arm instruction without
    // dropping or doubling work.
    let mut rehomed = build_case(1);
    cleanup::term_prov_mut(&mut rehomed.blocks[1].terminator).clear_work();
    let mat_row = env.constraint(keys.materialize_i64).unwrap();
    let scratch_vreg = VirtualRegisterId(1);
    rehomed.virtual_registers.push(test_vreg(
        scratch_vreg.0,
        gpr,
        VirtualRegisterOrigin::InstructionScratch {
            instruction: SelectedInstructionId(6),
            operand: 0,
        },
    ));
    rehomed.blocks[2].instructions.push(SelectedInstruction {
        id: SelectedInstructionId(6),
        kind: SelectedInstructionKind::MaterializeI64 {
            value: semantic_vocabulary::IntegerValue::Unsigned(7),
        },
        constraint: keys.materialize_i64,
        operands: (vec![SelectedOperand {
            operand: 0,
            virtual_register: scratch_vreg,
            access: RegisterOperandAccess::Def,
            class: gpr,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        }])
        .into(),
        implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
        implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
        clobbers: (mat_row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    });
    assert!(
        if_convert_diamonds(&mut rehomed, &env, &keys, gpr),
        "single-arm folded Operation jump work should re-home onto the surviving arm instruction"
    );
    let moved_mat = rehomed.blocks[0]
        .instructions
        .iter()
        .find(|inst| inst.id == SelectedInstructionId(6))
        .expect("else arm instruction should be moved into header");
    assert!(moved_mat.provenance.work_settles_only_claimed_sites());
    assert_eq!(moved_mat.provenance.work.len(), 1);
    assert_eq!(moved_mat.provenance.work[0].units, 1);
    assert!(
        cleanup::term_prov_mut(&mut rehomed.blocks[0].terminator)
            .work
            .is_empty(),
        "re-homed arm jump work must not also remain on the header terminator"
    );
}

#[test]
fn resolve_subst_vreg_resolves_chains_longer_than_eight_hops() {
    let mut subst = TrackedVregMap::new();
    for hop in 1u32..=12 {
        subst.insert(VirtualRegisterId(hop), VirtualRegisterId(hop - 1));
    }
    assert_eq!(
        resolve_subst_vreg(&subst, VirtualRegisterId(12)),
        VirtualRegisterId(0),
        "substitution chains deeper than 8 hops must resolve to the root register"
    );
}

#[test]
fn if_convert_guards_early_clobber_and_structural_case_payload_param_subst() {
    use register_environment::baseline_target_register_environment;
    use target::NativeTarget;

    let env = baseline_target_register_environment(NativeTarget::linux_arm64()).unwrap();
    let keys = env.selected_keys();
    let br_row = env.constraint(keys.conditional_branch).unwrap();
    let jump_row = env.constraint(keys.jump).unwrap();
    let mat_row = env.constraint(keys.materialize_i64).unwrap();
    let ret_row = env.constraint(keys.return_unit).unwrap();
    let gpr = mat_row.operands[0].class;

    let build_diamond = |early_clobber_arm: bool, use_param_in_case_payload: bool| {
        let mat_then_op = SelectedOperand {
            operand: 0,
            virtual_register: VirtualRegisterId(1),
            access: RegisterOperandAccess::Def,
            class: gpr,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let mat_else_op = SelectedOperand {
            operand: 0,
            virtual_register: VirtualRegisterId(2),
            access: RegisterOperandAccess::Def,
            class: gpr,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let join_param = VirtualRegisterId(3);
        let make_binding =
            |arg: VirtualRegisterId, arg_val: u64| selected_instructions::SelectedValueBinding {
                semantic: ValueBinding {
                    argument: ValueId::new(arg_val).unwrap(),
                    parameter: ValueId::new(10).unwrap(),
                    scalar_type: ScalarType::Integer(
                        IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
                    ),
                },
                transport: SelectedValueTransport::Registers {
                    argument: arg,
                    parameter: join_param,
                },
            };
        let header = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(1).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::BranchIfNonZeroI64,
                    constraint: keys.conditional_branch,
                    operands: (vec![SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(0),
                        access: RegisterOperandAccess::Use,
                        class: gpr,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: early_clobber_arm,
                    }])
                    .into(),
                    implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (br_row.implicit_defs.as_slice()).into(),
                    clobbers: (br_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                when_nonzero: selected_instructions::SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(semantic_vocabulary::EdgeId::new(1).unwrap()),
                    block: SelectedBlockId(1),
                    source_target: semantic_vocabulary::BlockId::new(2).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
                when_zero: selected_instructions::SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(semantic_vocabulary::EdgeId::new(2).unwrap()),
                    block: SelectedBlockId(2),
                    source_target: semantic_vocabulary::BlockId::new(3).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        };
        let then_block = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(2).unwrap()),
            instructions: vec![SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(11),
                },
                constraint: keys.materialize_i64,
                operands: (vec![mat_then_op]).into(),
                implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                clobbers: (mat_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            }],
            terminator: SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::Jump,
                    constraint: keys.jump,
                    operands: Default::default(),
                    implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
                    clobbers: (jump_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                successor: selected_instructions::SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(semantic_vocabulary::EdgeId::new(3).unwrap()),
                    block: SelectedBlockId(3),
                    source_target: semantic_vocabulary::BlockId::new(4).unwrap(),
                    bindings: vec![make_binding(VirtualRegisterId(1), 2)],
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        };
        let else_block = SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(3).unwrap()),
            instructions: vec![SelectedInstruction {
                id: SelectedInstructionId(4),
                kind: SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(22),
                },
                constraint: keys.materialize_i64,
                operands: (vec![mat_else_op]).into(),
                implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                clobbers: (mat_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            }],
            terminator: SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(5),
                    kind: SelectedInstructionKind::Jump,
                    constraint: keys.jump,
                    operands: Default::default(),
                    implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
                    clobbers: (jump_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                successor: selected_instructions::SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(semantic_vocabulary::EdgeId::new(4).unwrap()),
                    block: SelectedBlockId(3),
                    source_target: semantic_vocabulary::BlockId::new(4).unwrap(),
                    bindings: vec![make_binding(VirtualRegisterId(2), 3)],
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        };
        let join_block = SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(4).unwrap()),
            instructions: Vec::new(),
            terminator: if use_param_in_case_payload {
                SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(6),
                        kind: SelectedInstructionKind::Jump,
                        constraint: keys.jump,
                        operands: Default::default(),
                        implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
                        clobbers: (jump_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    successor: selected_instructions::SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(semantic_vocabulary::EdgeId::new(5).unwrap()),
                        block: SelectedBlockId(4),
                        source_target: semantic_vocabulary::BlockId::new(5).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: Some(selected_instructions::SelectedStructuralCaseEdge {
                            source: selected_instructions::SelectedCaseDispatchSource::Borrowed {
                                place: semantic_vocabulary::PlaceId::new(1).unwrap(),
                                pointer: join_param,
                                byte_size: 8,
                            },
                            case: semantic_vocabulary::StructuralCaseId::new(1).unwrap(),
                            case_tag: 0,
                            payloads: Vec::new(),
                            cleanup_actions: Vec::new(),
                        }),
                        work: Vec::new(),
                    },
                }
            } else {
                SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(6),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: Default::default(),
                        implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                        clobbers: (ret_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: semantic_vocabulary::EdgeId::new(5).unwrap(),
                }
            },
        };
        let mut blocks = vec![header, then_block, else_block, join_block];
        let vregs = vec![
            test_vreg(
                0,
                gpr,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
            ),
            test_vreg(
                1,
                gpr,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(2),
                    source_value: ValueId::new(2).unwrap(),
                },
            ),
            test_vreg(
                2,
                gpr,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(4),
                    source_value: ValueId::new(3).unwrap(),
                },
            ),
            test_vreg(
                3,
                gpr,
                VirtualRegisterOrigin::BlockParameter {
                    block: SelectedBlockId(3),
                    parameter_index: 0,
                    source_value: ValueId::new(10).unwrap(),
                },
            ),
        ];
        if use_param_in_case_payload {
            blocks.push(SelectedBlock {
                id: SelectedBlockId(4),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(5).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(7),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: Default::default(),
                        implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                        clobbers: (ret_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: semantic_vocabulary::EdgeId::new(6).unwrap(),
                },
            });
        }
        test_function(vregs, Vec::new(), blocks)
    };

    // Negative: early_clobber operand in an arm instruction blocks diamond conversion.
    let mut early_clobber = build_diamond(true, false);
    assert!(
        !if_convert_diamonds(&mut early_clobber, &env, &keys, gpr),
        "early_clobber operand in arm instruction must block if-conversion"
    );

    // Positive + structural-transport guard: diamond converts, but join_param (v3) is NOT
    // substituted away because it is referenced by a downstream structural case dispatch.
    let mut structural = build_diamond(false, true);
    assert!(if_convert_diamonds(&mut structural, &env, &keys, gpr));
    assert!(
        structural
            .virtual_registers
            .iter()
            .any(|r| r.id == VirtualRegisterId(3)),
        "block parameter used in structural case transport must remain declared and bound"
    );
}

#[test]
fn if_convert_guards_header_boundary_settlements_at_trailing_flag_group() {
    let env = register_environment::baseline_target_register_environment(
        target::NativeTarget::linux_arm64(),
    )
    .unwrap();
    let keys = env.selected_keys();
    let cmp0_row = env.constraint(keys.compare_i64_zero).unwrap();
    let gpr = cmp0_row.operands[0].class;
    let cb_row = env.constraint(keys.conditional_branch).unwrap();
    let mat_row = env.constraint(keys.materialize_i64).unwrap();
    let jump_row = env.constraint(keys.jump).unwrap();
    let ret_row = env.constraint(keys.return_unit).unwrap();

    let mk_settlement =
        |instruction_index: u32| selected_instructions::SelectedBoundarySettlement {
            block: SelectedBlockId(0),
            instruction_index,
            settlement:
                selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                    edge: semantic_vocabulary::EdgeId::new(1).unwrap(),
                    execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                        target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
                    ),
                    boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                    source: ValueId::new(1).unwrap(),
                },
        };

    let build_diamond = |return_diamond: bool, header_settlement_idx: Option<u32>| {
        let header = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(1).unwrap()),
            instructions: vec![
                SelectedInstruction {
                    id: SelectedInstructionId(0),
                    kind: SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(7),
                    },
                    constraint: keys.materialize_i64,
                    operands: (vec![SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(1),
                        access: RegisterOperandAccess::Def,
                        class: gpr,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    }])
                    .into(),
                    implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                    clobbers: (mat_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::CompareI64Zero,
                    constraint: keys.compare_i64_zero,
                    operands: (vec![SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(0),
                        access: RegisterOperandAccess::Use,
                        class: gpr,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    }])
                    .into(),
                    implicit_uses: (cmp0_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (cmp0_row.implicit_defs.as_slice()).into(),
                    clobbers: (cmp0_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
            ],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::ConditionalBranchNonZero,
                    constraint: keys.conditional_branch,
                    operands: Default::default(),
                    implicit_uses: (cb_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (cb_row.implicit_defs.as_slice()).into(),
                    clobbers: (cb_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                when_nonzero: selected_instructions::SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(semantic_vocabulary::EdgeId::new(1).unwrap()),
                    block: SelectedBlockId(1),
                    source_target: semantic_vocabulary::BlockId::new(2).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
                when_zero: selected_instructions::SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(semantic_vocabulary::EdgeId::new(2).unwrap()),
                    block: SelectedBlockId(2),
                    source_target: semantic_vocabulary::BlockId::new(3).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        };
        let then_block = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(2).unwrap()),
            instructions: vec![SelectedInstruction {
                id: SelectedInstructionId(3),
                kind: SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(1),
                },
                constraint: keys.materialize_i64,
                operands: (vec![SelectedOperand {
                    operand: 0,
                    virtual_register: VirtualRegisterId(2),
                    access: RegisterOperandAccess::Def,
                    class: gpr,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                }])
                .into(),
                implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                clobbers: (mat_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            }],
            terminator: if return_diamond {
                SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(4),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: Default::default(),
                        implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                        clobbers: (ret_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: semantic_vocabulary::EdgeId::new(3).unwrap(),
                }
            } else {
                SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(4),
                        kind: SelectedInstructionKind::Jump,
                        constraint: keys.jump,
                        operands: Default::default(),
                        implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
                        clobbers: (jump_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    successor: selected_instructions::SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(semantic_vocabulary::EdgeId::new(3).unwrap()),
                        block: SelectedBlockId(3),
                        source_target: semantic_vocabulary::BlockId::new(4).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                }
            },
        };
        let else_block = SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(3).unwrap()),
            instructions: vec![SelectedInstruction {
                id: SelectedInstructionId(5),
                kind: SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(2),
                },
                constraint: keys.materialize_i64,
                operands: (vec![SelectedOperand {
                    operand: 0,
                    virtual_register: VirtualRegisterId(3),
                    access: RegisterOperandAccess::Def,
                    class: gpr,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                }])
                .into(),
                implicit_uses: (mat_row.implicit_uses.as_slice()).into(),
                implicit_defs: (mat_row.implicit_defs.as_slice()).into(),
                clobbers: (mat_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            }],
            terminator: if return_diamond {
                SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(6),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: Default::default(),
                        implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                        clobbers: (ret_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: semantic_vocabulary::EdgeId::new(4).unwrap(),
                }
            } else {
                SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(6),
                        kind: SelectedInstructionKind::Jump,
                        constraint: keys.jump,
                        operands: Default::default(),
                        implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
                        clobbers: (jump_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    successor: selected_instructions::SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(semantic_vocabulary::EdgeId::new(4).unwrap()),
                        block: SelectedBlockId(3),
                        source_target: semantic_vocabulary::BlockId::new(4).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                }
            },
        };
        let mut blocks = vec![header, then_block, else_block];
        if !return_diamond {
            blocks.push(SelectedBlock {
                id: SelectedBlockId(3),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(4).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(7),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: Default::default(),
                        implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                        clobbers: (ret_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: semantic_vocabulary::EdgeId::new(5).unwrap(),
                },
            });
        }
        let vregs = vec![
            test_vreg(
                0,
                gpr,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
            ),
            test_vreg(
                1,
                gpr,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(0),
                    source_value: ValueId::new(2).unwrap(),
                },
            ),
            test_vreg(
                2,
                gpr,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(3),
                    source_value: ValueId::new(3).unwrap(),
                },
            ),
            test_vreg(
                3,
                gpr,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(5),
                    source_value: ValueId::new(4).unwrap(),
                },
            ),
        ];
        let settlements = header_settlement_idx
            .map(mk_settlement)
            .into_iter()
            .collect();
        test_function(vregs, settlements, blocks)
    };

    for (label, return_diamond) in [("return diamond", true), ("normal diamond", false)] {
        // Positive: header settlement BEFORE trailing_flag_group_start (index 0 < 1) converts cleanly.
        let mut before = build_diamond(return_diamond, Some(0));
        assert!(
            if_convert_diamonds(&mut before, &env, &keys, gpr),
            "{label} with header settlement before trailing_flag_group_start should convert"
        );

        // Negative: header settlement AT trailing_flag_group_start (index 1) must block conversion.
        let mut at_group = build_diamond(return_diamond, Some(1));
        assert!(
            !if_convert_diamonds(&mut at_group, &env, &keys, gpr),
            "{label} with header settlement at trailing_flag_group_start must refuse conversion"
        );
    }
}

#[test]
fn ordered_difference_exact_subtract_if_converts_only_for_compared_pair_own_obligation() {
    let env = register_environment::baseline_target_register_environment(
        target::NativeTarget::macos_arm64(),
    )
    .unwrap();
    let keys = env.selected_keys();
    let gpr = env.constraint(keys.subtract_i64).unwrap().operands[0].class;
    let cmp_row = env.constraint(keys.compare_i64).unwrap();
    let br_row = env.constraint(keys.conditional_branch).unwrap();
    let sub_row = env.constraint(keys.subtract_i64).unwrap();
    let ret_row = env.constraint(keys.return_i64).unwrap();
    let ob_then = semantic_vocabulary::ObligationId::new(10).unwrap();
    let ob_else = semantic_vocabulary::ObligationId::new(11).unwrap();
    let ob_extra = semantic_vocabulary::ObligationId::new(12).unwrap();
    let fact = optimization_core::AcceptedObligationFactIdentity::from_bytes([0u8; 32]);

    let build = |use_unrelated_operand: bool, extra_obligation: bool| {
        let mut then_prov = SelectedInstructionProvenance::default();
        then_prov.obligations.push(ob_then);
        if extra_obligation {
            then_prov.obligations.push(ob_extra);
        }
        let mut else_prov = SelectedInstructionProvenance::default();
        else_prov.obligations.push(ob_else);

        let then_rhs = if use_unrelated_operand {
            VirtualRegisterId(2)
        } else {
            VirtualRegisterId(1)
        };
        let blocks = vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(1).unwrap()),
                instructions: vec![SelectedInstruction {
                    id: SelectedInstructionId(0),
                    kind: SelectedInstructionKind::CompareI64,
                    constraint: keys.compare_i64,
                    operands: vec![
                        SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(0),
                            access: RegisterOperandAccess::Use,
                            class: gpr,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        },
                        SelectedOperand {
                            operand: 1,
                            virtual_register: VirtualRegisterId(1),
                            access: RegisterOperandAccess::Use,
                            class: gpr,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        },
                    ]
                    .into(),
                    implicit_uses: (cmp_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (cmp_row.implicit_defs.as_slice()).into(),
                    clobbers: (cmp_row.clobbers.as_slice()).into(),
                    provenance: SelectedInstructionProvenance::default(),
                }],
                terminator: SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual,
                        constraint: keys.conditional_branch,
                        operands: Default::default(),
                        implicit_uses: (br_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (br_row.implicit_defs.as_slice()).into(),
                        clobbers: (br_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    when_not_less: selected_instructions::SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(semantic_vocabulary::EdgeId::new(1).unwrap()),
                        block: SelectedBlockId(1),
                        source_target: semantic_vocabulary::BlockId::new(2).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                    when_less: selected_instructions::SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(semantic_vocabulary::EdgeId::new(2).unwrap()),
                        block: SelectedBlockId(2),
                        source_target: semantic_vocabulary::BlockId::new(3).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(2).unwrap()),
                instructions: vec![SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::ExactSubtractI64 {
                        obligation: ob_then,
                        accepted_fact: fact,
                    },
                    constraint: keys.subtract_i64,
                    operands: vec![
                        SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(0),
                            access: RegisterOperandAccess::Use,
                            class: gpr,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        },
                        SelectedOperand {
                            operand: 1,
                            virtual_register: then_rhs,
                            access: RegisterOperandAccess::Use,
                            class: gpr,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        },
                        SelectedOperand {
                            operand: 2,
                            virtual_register: VirtualRegisterId(3),
                            access: RegisterOperandAccess::Def,
                            class: gpr,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        },
                    ]
                    .into(),
                    implicit_uses: (sub_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (sub_row.implicit_defs.as_slice()).into(),
                    clobbers: (sub_row.clobbers.as_slice()).into(),
                    provenance: then_prov,
                }],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::ReturnScalar,
                        constraint: keys.return_i64,
                        operands: vec![SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(3),
                            access: RegisterOperandAccess::Use,
                            class: gpr,
                            fixed_view: ret_row.operands[0].fixed_view,
                            tied_to: None,
                            early_clobber: false,
                        }]
                        .into(),
                        implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                        clobbers: (ret_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: semantic_vocabulary::EdgeId::new(3).unwrap(),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(semantic_vocabulary::BlockId::new(3).unwrap()),
                instructions: vec![SelectedInstruction {
                    id: SelectedInstructionId(4),
                    kind: SelectedInstructionKind::ExactSubtractI64 {
                        obligation: ob_else,
                        accepted_fact: fact,
                    },
                    constraint: keys.subtract_i64,
                    operands: vec![
                        SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(1),
                            access: RegisterOperandAccess::Use,
                            class: gpr,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        },
                        SelectedOperand {
                            operand: 1,
                            virtual_register: VirtualRegisterId(0),
                            access: RegisterOperandAccess::Use,
                            class: gpr,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        },
                        SelectedOperand {
                            operand: 2,
                            virtual_register: VirtualRegisterId(4),
                            access: RegisterOperandAccess::Def,
                            class: gpr,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        },
                    ]
                    .into(),
                    implicit_uses: (sub_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (sub_row.implicit_defs.as_slice()).into(),
                    clobbers: (sub_row.clobbers.as_slice()).into(),
                    provenance: else_prov,
                }],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(5),
                        kind: SelectedInstructionKind::ReturnScalar,
                        constraint: keys.return_i64,
                        operands: vec![SelectedOperand {
                            operand: 0,
                            virtual_register: VirtualRegisterId(4),
                            access: RegisterOperandAccess::Use,
                            class: gpr,
                            fixed_view: ret_row.operands[0].fixed_view,
                            tied_to: None,
                            early_clobber: false,
                        }]
                        .into(),
                        implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                        clobbers: (ret_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: semantic_vocabulary::EdgeId::new(4).unwrap(),
                },
            },
        ];
        let vregs = vec![
            test_vreg(
                0,
                gpr,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
            ),
            test_vreg(
                1,
                gpr,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(2).unwrap(),
                    parameter_index: 1,
                },
            ),
            test_vreg(
                2,
                gpr,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(3).unwrap(),
                    parameter_index: 2,
                },
            ),
            test_vreg(
                3,
                gpr,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(2),
                    source_value: ValueId::new(4).unwrap(),
                },
            ),
            test_vreg(
                4,
                gpr,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(4),
                    source_value: ValueId::new(5).unwrap(),
                },
            ),
        ];
        test_function(vregs, Vec::new(), blocks)
    };

    let mut ordered = build(false, false);
    assert!(
        if_convert_diamonds(&mut ordered, &env, &keys, gpr),
        "ordered difference ExactSubtractI64 over the compared pair should if-convert"
    );
    assert!(
        ordered.blocks[0]
            .instructions
            .iter()
            .any(|inst| matches!(inst.kind, SelectedInstructionKind::SelectI64 { .. }))
    );

    let mut unrelated = build(true, false);
    assert!(
        !if_convert_diamonds(&mut unrelated, &env, &keys, gpr),
        "ExactSubtractI64 over unrelated operands must stay un-hoisted"
    );

    let mut extra_ob = build(false, true);
    assert!(
        !if_convert_diamonds(&mut extra_ob, &env, &keys, gpr),
        "ExactSubtractI64 with an extra unrelated obligation must stay un-hoisted"
    );
}
