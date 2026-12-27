// Unit tests for addressing-mode and x86 scalar memory-ALU folding.

use super::*;
use register_environment::baseline_target_register_environment;
use selected_instructions::{
    SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedBoundarySettlement,
    SelectedFunctionContracts, SelectedInstructionProvenance, SelectedLocalStorageSlot,
    SelectedOperand, SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator, VirtualRegister,
};
use semantic_vocabulary::{
    BlockId, EdgeId, IntegerSign, IntegerType, IntegerValue, MachineId, ValueId,
};
use target::NativeTarget;

#[test]
fn fold_x86_scalar_memory_alu_respects_cross_block_flags_spills_and_settlements() {
    let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let keys = env.selected_keys();
    let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let flags_units = env
        .physical()
        .model()
        .view_named("condition_flags")
        .unwrap()
        .units
        .clone();

    let make_func = |succ_reads_flags: bool, spill_loaded: bool, with_settlement: bool| {
        let succ_insts = if succ_reads_flags {
            vec![SelectedInstruction {
                id: SelectedInstructionId(10),
                kind: SelectedInstructionKind::MaterializeBooleanI64LessThan,
                constraint: keys.materialize_boolean,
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
                implicit_uses: (flags_units.clone()).into(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            }]
        } else {
            vec![]
        };
        SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                local_storage_slots: if spill_loaded {
                    vec![SelectedLocalStorageSlot {
                        id: LocalStorageSlotId::Spill {
                            register: VirtualRegisterId(1),
                        },
                        byte_size: 8,
                        alignment: 8,
                        reason: selected_instructions::StackSlotReason::for_test_slot(
                            LocalStorageSlotId::Spill {
                                register: VirtualRegisterId(1),
                            },
                        ),
                    }]
                } else {
                    vec![]
                },
                outgoing_arguments: vec![],
                calls: vec![],
                normalized_foreign_calls: vec![],
                memory_accesses: vec![],
                boundary_settlements: if with_settlement {
                    vec![SelectedBoundarySettlement {
                        block: SelectedBlockId(0),
                        instruction_index: 2,
                        settlement:
                            selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                                edge: EdgeId::new(1).unwrap(),
                                execution:
                                    target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                                        target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
                                    ),
                                boundary: semantic_vocabulary::BoundaryMachineId::new(1)
                                    .unwrap(),
                                source: ValueId::new(1).unwrap(),
                            },
                    }]
                } else {
                    vec![]
                },
                structural_block_parameters: vec![],
                virtual_registers: vec![
                    VirtualRegister {
                        id: VirtualRegisterId(0),
                        class: gpr,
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
                        class: gpr,
                        scalar_type: ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(1),
                            operand: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: VirtualRegisterId(2),
                        class: gpr,
                        scalar_type: ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(10),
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
                    instructions: vec![
                        SelectedInstruction {
                            id: SelectedInstructionId(1),
                            kind: SelectedInstructionKind::Load8 { byte_offset: 0 },
                            constraint: keys.load8.unwrap(),
                            operands: (vec![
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
                                    access: RegisterOperandAccess::Def,
                                    class: gpr,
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
                        },
                        SelectedInstruction {
                            id: SelectedInstructionId(2),
                            kind: SelectedInstructionKind::CompareI64Immediate {
                                immediate: IntegerValue::Unsigned(5),
                            },
                            constraint: keys.compare_i64_immediate,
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
                            implicit_uses: Default::default(),
                            implicit_defs: (flags_units.clone()).into(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                    ],
                    terminator: SelectedTerminator::ConditionalBranchZero {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(3),
                            kind: SelectedInstructionKind::ConditionalBranchZero,
                            constraint: keys.conditional_branch,
                            operands: Default::default(),
                            implicit_uses: (flags_units.clone()).into(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        when_zero: SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(EdgeId::new(1).unwrap()),
                            block: SelectedBlockId(1),
                            source_target: BlockId::new(2).unwrap(),
                            bindings: vec![],
                            structural_bindings: vec![],
                            structural_case: None,
                            work: vec![],
                        },
                        when_nonzero: SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(EdgeId::new(2).unwrap()),
                            block: SelectedBlockId(2),
                            source_target: BlockId::new(3).unwrap(),
                            bindings: vec![],
                            structural_bindings: vec![],
                            structural_case: None,
                            work: vec![],
                        },
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: succ_insts,
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(11),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: keys.return_unit,
                            operands: Default::default(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(3).unwrap(),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: vec![],
                    terminator: SelectedTerminator::Return {
                        instruction: SelectedInstruction {
                            id: SelectedInstructionId(12),
                            kind: SelectedInstructionKind::ReturnUnit,
                            constraint: keys.return_unit,
                            operands: Default::default(),
                            implicit_uses: Default::default(),
                            implicit_defs: Default::default(),
                            clobbers: Default::default(),
                            provenance: SelectedInstructionProvenance::default(),
                        },
                        psi_return_edge: EdgeId::new(4).unwrap(),
                    },
                },
            ]
            .into(),
        }
    };

    let mut cross_block_flags = make_func(true, false, false);
    assert!(
        !fold_x86_scalar_memory_alu_operands(
            &mut cross_block_flags,
            &env,
            &keys,
            |_| false,
            |_, _| {},
        ),
        "must not narrow 64-bit Load8+CompareI64Immediate when a successor reads RFLAGS"
    );

    let mut spill_ref = make_func(false, true, false);
    assert!(
        !fold_x86_scalar_memory_alu_operands(&mut spill_ref, &env, &keys, |_| false, |_, _| {},),
        "must not fold Load8 whose result is referenced by a spill slot"
    );

    let mut settled = make_func(false, false, true);
    assert!(
        !fold_x86_scalar_memory_alu_operands(&mut settled, &env, &keys, |_| false, |_, _| {},),
        "must not fold inside a block with boundary settlements"
    );

    let mut plain = make_func(false, false, false);
    assert!(
        fold_x86_scalar_memory_alu_operands(&mut plain, &env, &keys, |_| false, |_, _| {}),
        "should fold Load8+CompareI64Immediate when flags are dead into successors"
    );
    assert_eq!(plain.blocks[0].instructions.len(), 1);
    assert_eq!(
        plain.blocks[0].instructions[0].kind,
        SelectedInstructionKind::CompareMemI64Immediate {
            immediate: IntegerValue::Unsigned(5),
            byte_offset: 0,
            byte_size: 1,
        }
    );
}

#[test]
fn fold_load_store_addressing_modes_respects_cross_block_live_flags_and_protected_sext_loads() {
    let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let keys = env.selected_keys();
    let gpr = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
    let ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let flags_units = env
        .constraint(keys.compare_i64)
        .unwrap()
        .implicit_defs
        .clone();
    let frame_address_key = keys.frame_address.unwrap();
    let load64_key = keys.load64.unwrap();
    let local_slot = LocalStorageSlotId::Structural {
        operation: semantic_vocabulary::OperationId::new(1).unwrap(),
        place: semantic_vocabulary::PlaceId::new(1).unwrap(),
    };

    let make_cross_block_flags_fn = |succ_reads_flags: bool| {
        let v_arg = VirtualRegisterId(0);
        let v_ptr = VirtualRegisterId(1);
        let v_loaded = VirtualRegisterId(2);
        let v_bool = VirtualRegisterId(3);
        let b0 = SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![
                SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(local_slot),
                        byte_offset: 0,
                    },
                    constraint: frame_address_key,
                    operands: make_operands(env.constraint(frame_address_key).unwrap(), &[v_ptr])
                        .into(),
                    implicit_uses: (env
                        .constraint(frame_address_key)
                        .unwrap()
                        .implicit_uses
                        .clone())
                    .into(),
                    implicit_defs: Default::default(),
                    clobbers: (env
                        .constraint(frame_address_key)
                        .unwrap()
                        .clobbers
                        .as_slice())
                    .into(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::CompareI64Zero,
                    constraint: keys.compare_i64_zero,
                    operands: make_operands(
                        env.constraint(keys.compare_i64_zero).unwrap(),
                        &[v_arg],
                    )
                    .into(),
                    implicit_uses: Default::default(),
                    implicit_defs: (flags_units.clone()).into(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
                    constraint: load64_key,
                    operands: make_operands(
                        env.constraint(load64_key).unwrap(),
                        &[v_ptr, v_loaded],
                    )
                    .into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
            ],
            terminator: SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(4),
                    kind: SelectedInstructionKind::Jump,
                    constraint: keys.jump,
                    operands: Default::default(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                successor: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(EdgeId::new(1).unwrap()),
                    block: SelectedBlockId(1),
                    source_target: BlockId::new(2).unwrap(),
                    bindings: vec![],
                    structural_bindings: vec![],
                    structural_case: None,
                    work: vec![],
                },
            },
        };
        let b1_insts = if succ_reads_flags {
            vec![SelectedInstruction {
                id: SelectedInstructionId(5),
                kind: SelectedInstructionKind::MaterializeBooleanEqual,
                constraint: keys.materialize_boolean,
                operands: make_operands(
                    env.constraint(keys.materialize_boolean).unwrap(),
                    &[v_bool],
                )
                .into(),
                implicit_uses: (flags_units.clone()).into(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            }]
        } else {
            vec![]
        };
        let b1 = SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: b1_insts,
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
                psi_return_edge: EdgeId::new(2).unwrap(),
            },
        };
        SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: target_vocabulary::TerminalPsiProvenance::default(),
                structural: None,
                local_storage_slots: vec![SelectedLocalStorageSlot {
                    id: local_slot,
                    byte_size: 8,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(local_slot),
                }],
                outgoing_arguments: vec![],
                calls: vec![],
                normalized_foreign_calls: vec![],
                memory_accesses: vec![],
                boundary_settlements: vec![],
                structural_block_parameters: vec![],
                virtual_registers: vec![
                    VirtualRegister {
                        id: v_arg,
                        class: gpr,
                        scalar_type: ty,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(1).unwrap(),
                            parameter_index: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: v_ptr,
                        class: gpr,
                        scalar_type: ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(1),
                            operand: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: v_loaded,
                        class: gpr,
                        scalar_type: ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(3),
                            operand: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: v_bool,
                        class: gpr,
                        scalar_type: ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(5),
                            operand: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                ],
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![b0, b1].into(),
        }
    };

    // Reuse IDs across functions with opposite flag liveness. Stale facts
    // can either suppress the fold or clobber flags read by the successor.
    let mut fold = AddressFoldScratch::default();
    let mut dce = cleanup::DceScratch::default();
    let inputs = cleanup::DceInputs {
        slot_sizes: &SlotMap::new(),
        non_escaping_slots: &FlatSet::new(),
        structural_edge_read_slots: &FlatMap::new(),
        allow_store_forwarding: true,
    };
    for live in [false, true, false] {
        let mut reused = make_cross_block_flags_fn(live);
        let mut fresh = reused.clone();
        assert_eq!(
            fold.fold_load_store_addressing_modes(&mut reused, &env, &keys, gpr, &|_| false, true),
            !live
        );
        assert_eq!(
            fold_load_store_addressing_modes(&mut fresh, &env, &keys, gpr, |_| false),
            !live
        );
        assert_eq!(reused.blocks, fresh.blocks);
        assert_eq!(
            dce.run(&mut reused, inputs, &|_| false, &|_| false),
            cleanup::DceScratch::default().run(&mut fresh, inputs, &|_| false, &|_| false)
        );
        assert_eq!(reused.blocks, fresh.blocks);
    }

    // 1a. Live flags in successor block must prevent folding Load64 -> Load64Frame on x86-64.
    let mut func_live = make_cross_block_flags_fn(true);
    assert!(
        !fold_load_store_addressing_modes(&mut func_live, &env, &keys, gpr, |_| false),
        "must not fold Load64 into flag-clobbering Load64Frame when successor reads flags"
    );
    assert!(matches!(
        func_live.blocks[0].instructions[2].kind,
        SelectedInstructionKind::Load64 { byte_offset: 0 }
    ));

    // 1b. Dead flags in successor allow folding Load64 -> Load64Frame.
    let mut func_dead = make_cross_block_flags_fn(false);
    assert!(
        fold_load_store_addressing_modes(&mut func_dead, &env, &keys, gpr, |_| false),
        "should fold Load64 into Load64Frame when flags are dead in successor"
    );
    assert!(matches!(
        func_dead.blocks[0].instructions[2].kind,
        SelectedInstructionKind::Load64Frame { byte_offset: 0, .. }
    ));

    // 2. Protected StructuralObservation indexed load must not be upgraded into signed LoadIndexed.
    let load8_indexed_key = keys.load8_indexed.unwrap();
    let make_sext_fn = |structural_obs: bool| {
        let v_base = VirtualRegisterId(0);
        let v_idx = VirtualRegisterId(1);
        let v_raw = VirtualRegisterId(2);
        let v_sext = VirtualRegisterId(3);
        let raw_origin = if structural_obs {
            VirtualRegisterOrigin::StructuralObservation {
                instruction: SelectedInstructionId(1),
                place: semantic_vocabulary::PlaceId::new(1).unwrap(),
                byte_offset: 0,
            }
        } else {
            VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(1),
                operand: 2,
            }
        };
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
                    VirtualRegister {
                        id: v_base,
                        class: gpr,
                        scalar_type: ty,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(1).unwrap(),
                            parameter_index: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: v_idx,
                        class: gpr,
                        scalar_type: ty,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(3).unwrap(),
                            parameter_index: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: v_raw,
                        class: gpr,
                        scalar_type: ty,
                        origin: raw_origin,
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: v_sext,
                        class: gpr,
                        scalar_type: ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(2),
                            operand: 1,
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
                        kind: SelectedInstructionKind::Load8Indexed,
                        constraint: load8_indexed_key,
                        operands: make_operands(
                            env.constraint(load8_indexed_key).unwrap(),
                            &[v_base, v_idx, v_raw],
                        )
                        .into(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::SignExtendI8,
                        constraint: keys.extend_integer_word,
                        operands: make_operands(
                            env.constraint(keys.extend_integer_word).unwrap(),
                            &[v_raw, v_sext],
                        )
                        .into(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: (env
                            .constraint(keys.extend_integer_word)
                            .unwrap()
                            .clobbers
                            .clone())
                        .into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(3),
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

    let mut func_obs = make_sext_fn(true);
    assert!(
        !fold_load_store_addressing_modes(&mut func_obs, &env, &keys, gpr, |_| false),
        "must not upgrade protected StructuralObservation Load8Indexed into signed LoadIndexed"
    );
    assert_eq!(
        func_obs.blocks[0].instructions[0].kind,
        SelectedInstructionKind::Load8Indexed
    );

    let mut func_plain = make_sext_fn(false);
    assert!(
        fold_load_store_addressing_modes(&mut func_plain, &env, &keys, gpr, |_| false),
        "should upgrade unprotected Load8Indexed + SignExtendI8 into signed LoadIndexed"
    );
    assert!(matches!(
        func_plain.blocks[0].instructions[0].kind,
        SelectedInstructionKind::LoadIndexed {
            byte_size: 1,
            signed: true,
            ..
        }
    ));
    assert_eq!(
        func_plain.blocks[0].instructions[1].kind,
        SelectedInstructionKind::CopyI64
    );
}

#[test]
fn fold_x86_scalar_memory_alu_guards_inlined_obligations_edges_and_unclaimed_work() {
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
    use semantic_vocabulary::{ObligationId, OperationId};

    let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
    let keys = env.selected_keys();
    let load64_key = keys.load64.unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let add_row = env.constraint(keys.add_i64).unwrap();
    let cmp_row = env.constraint(keys.compare_i64).unwrap();
    let gpr = load64_row.operands[0].class;
    let ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let op1 = OperationId::new(1).unwrap();
    let op2 = OperationId::new(2).unwrap();
    let mut claimed_work = SelectedInstructionProvenance::default();
    claimed_work.operations.push(op1);
    claimed_work.work.push(WorkSettlement {
        site: PsiProvenance::Operation(op1),
        units: 1,
    });
    let mut mid_work = SelectedInstructionProvenance::default();
    mid_work.operations.push(op2);
    mid_work.work.push(WorkSettlement {
        site: PsiProvenance::Operation(op2),
        units: 1,
    });
    let mut inlined_obl = SelectedInstructionProvenance::default();
    inlined_obl.push_inlined_obligation(MachineId::new(9).unwrap(), ObligationId::new(1).unwrap());

    let build = |load_prov: SelectedInstructionProvenance,
                 mid_prov: SelectedInstructionProvenance| {
        SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                structural_block_parameters: Vec::new(),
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
                virtual_registers: (0..4)
                    .map(|id| VirtualRegister {
                        id: VirtualRegisterId(id),
                        class: gpr,
                        scalar_type: ty,
                        origin: if id < 2 {
                            VirtualRegisterOrigin::EntryParameter {
                                source_value: ValueId::new(u64::from(id) + 1).unwrap(),
                                parameter_index: id as usize,
                            }
                        } else {
                            VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(id + 20),
                                operand: 0,
                            }
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    })
                    .collect(),
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
                        constraint: load64_key,
                        operands: make_operands(
                            load64_row,
                            &[VirtualRegisterId(0), VirtualRegisterId(2)],
                        )
                        .into(),
                        implicit_uses: (load64_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (load64_row.implicit_defs.as_slice()).into(),
                        clobbers: (load64_row.clobbers.as_slice()).into(),
                        provenance: load_prov,
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::WrappingAddI64,
                        constraint: keys.add_i64,
                        operands: make_operands(
                            add_row,
                            &[
                                VirtualRegisterId(1),
                                VirtualRegisterId(1),
                                VirtualRegisterId(3),
                            ],
                        )
                        .into(),
                        implicit_uses: (add_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (add_row.implicit_defs.as_slice()).into(),
                        clobbers: (add_row.clobbers.as_slice()).into(),
                        provenance: mid_prov,
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::CompareI64,
                        constraint: keys.compare_i64,
                        operands: make_operands(
                            cmp_row,
                            &[VirtualRegisterId(2), VirtualRegisterId(1)],
                        )
                        .into(),
                        implicit_uses: (cmp_row.implicit_uses.as_slice()).into(),
                        implicit_defs: (cmp_row.implicit_defs.as_slice()).into(),
                        clobbers: (cmp_row.clobbers.as_slice()).into(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(4),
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

    // Positive baseline: claimed work on Load64 folds across clean WrappingAddI64 into CompareMemI64.
    let mut ok_fn = build(
        claimed_work.clone(),
        SelectedInstructionProvenance::default(),
    );
    assert!(
        fold_x86_scalar_memory_alu_operands(&mut ok_fn, &env, &keys, |_| false, |_, _| {}),
        "clean work-bearing Load64 should fold into CompareMemI64"
    );
    assert!(matches!(
        ok_fn.blocks[0].instructions.last().unwrap().kind,
        SelectedInstructionKind::CompareMemI64 { .. }
    ));

    // Negative 1: work-bearing Load64 must not fold across intervening inlined_obligations.
    let mut mid_obl_fn = build(claimed_work.clone(), inlined_obl.clone());
    assert!(
        !fold_x86_scalar_memory_alu_operands(&mut mid_obl_fn, &env, &keys, |_| false, |_, _| {}),
        "work-bearing Load64 must not cross intervening inlined_obligations"
    );

    // Negative 2: Load64 carrying inlined_obligations must not cross intervening work.
    let mut load_obl_fn = build(inlined_obl, mid_work);
    assert!(
        !fold_x86_scalar_memory_alu_operands(&mut load_obl_fn, &env, &keys, |_| false, |_, _| {}),
        "obligation-bearing Load64 must not cross intervening work"
    );

    // Negative 3: Load64 with unclaimed work settlement site must not merge into consumer.
    let mut unclaimed_work = SelectedInstructionProvenance::default();
    unclaimed_work.work.push(WorkSettlement {
        site: PsiProvenance::Operation(op1),
        units: 1,
    });
    let mut unclaimed_fn = build(unclaimed_work, SelectedInstructionProvenance::default());
    assert!(
        !fold_x86_scalar_memory_alu_operands(&mut unclaimed_fn, &env, &keys, |_| false, |_, _| {}),
        "Load64 with unclaimed work site must not fold"
    );

    // Negative 4: Load64 with non-empty provenance.edges must not sink.
    let mut edge_prov = SelectedInstructionProvenance::default();
    edge_prov.edges.push(EdgeId::new(7).unwrap());
    let mut edge_fn = build(edge_prov, SelectedInstructionProvenance::default());
    assert!(
        !fold_x86_scalar_memory_alu_operands(&mut edge_fn, &env, &keys, |_| false, |_, _| {}),
        "Load64 with edge provenance must not sink across instructions"
    );

    // Negative 5: consumer carrying an early_clobber operand must not fold.
    let mut ec_consumer_fn = build(
        SelectedInstructionProvenance::default(),
        SelectedInstructionProvenance::default(),
    );
    ec_consumer_fn.blocks[0]
        .instructions
        .last_mut()
        .unwrap()
        .operands[0]
        .early_clobber = true;
    assert!(
        !fold_x86_scalar_memory_alu_operands(
            &mut ec_consumer_fn,
            &env,
            &keys,
            |_| false,
            |_, _| {}
        ),
        "consumer carrying an early_clobber operand must not fold Load64 into CompareMemI64"
    );
}
