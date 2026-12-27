// Unit tests for AArch64-specific rewrites (packed shift/narrowing fusion,
// addressing-mode folding, large-offset splitting, load/store pairing, shifted
// ALU/compare/test fusion) plus cross-target if-conversion, ccmp chains, flag
// reuse, strength reduction, range-check folding, and tiny loop unrolling.

use super::*;
use operation_operands::values::ValueBinding;

#[test]
fn dce_eliminates_dead_pure_alu_and_frame_address_chains_with_obligations() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let gpr_class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
    let add_imm_row = env.constraint(keys.add_i64_immediate).unwrap();
    let sub_row = env.constraint(keys.subtract_i64).unwrap();
    let fa_key = keys.frame_address.unwrap();
    let fa_row = env.constraint(fa_key).unwrap();
    let copy_row = env.constraint(keys.copy_i64).unwrap();
    let ret_key = keys.return_unit;
    let u64_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let base = VirtualRegisterId(0);
    let end_a = VirtualRegisterId(1);
    let end_b = VirtualRegisterId(2);
    let dead_len = VirtualRegisterId(3);
    let dead_fa = VirtualRegisterId(4);
    let dead_copy = VirtualRegisterId(5);

    let ob1 = semantic_vocabulary::ObligationId::new(1).unwrap();
    let ob2 = semantic_vocabulary::ObligationId::new(2).unwrap();
    let ob3 = semantic_vocabulary::ObligationId::new(3).unwrap();
    let ob_fact = optimization_core::AcceptedObligationFactIdentity::from_canonical_bytes(b"test");
    let op_id = semantic_vocabulary::OperationId::new(1).unwrap();
    let work_settlement = operation_evidence::provenance::WorkSettlement {
        site: operation_evidence::provenance::PsiProvenance::Operation(op_id),
        units: 1,
    };

    let mk_prov = |ob: semantic_vocabulary::ObligationId| {
        SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![op_id],
                obligations: vec![ob],
                work: vec![work_settlement],
                ..Default::default()
            },
        )
    };

    let insts = vec![
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::ExactAddI64Immediate {
                immediate: IntegerValue::Unsigned(48),
                obligation: ob1,
                accepted_fact: ob_fact,
            },
            constraint: keys.add_i64_immediate,
            operands: (vec![
                op_from(add_imm_row, 0, base),
                op_from(add_imm_row, 1, end_a),
            ])
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: mk_prov(ob1),
        },
        SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::ExactAddI64Immediate {
                immediate: IntegerValue::Unsigned(96),
                obligation: ob2,
                accepted_fact: ob_fact,
            },
            constraint: keys.add_i64_immediate,
            operands: (vec![
                op_from(add_imm_row, 0, base),
                op_from(add_imm_row, 1, end_b),
            ])
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: mk_prov(ob2),
        },
        SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::ExactSubtractI64 {
                obligation: ob3,
                accepted_fact: ob_fact,
            },
            constraint: keys.subtract_i64,
            operands: (vec![
                op_from(sub_row, 0, end_b),
                op_from(sub_row, 1, end_a),
                op_from(sub_row, 2, dead_len),
            ])
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: mk_prov(ob3),
        },
        SelectedInstruction {
            id: SelectedInstructionId(3),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(LocalStorageSlotId::Inlined {
                    call_site: 0,
                    slot_index: 0,
                }),
                byte_offset: 16,
            },
            constraint: fa_key,
            operands: (vec![op_from(fa_row, 0, dead_fa)]).into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: mk_prov(ob1),
        },
        SelectedInstruction {
            id: SelectedInstructionId(4),
            kind: SelectedInstructionKind::CopyI64,
            constraint: keys.copy_i64,
            operands: (vec![
                op_from(copy_row, 0, dead_fa),
                op_from(copy_row, 1, dead_copy),
            ])
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: mk_prov(ob2),
        },
    ];

    let vregs: Vec<VirtualRegister> = (0..=5_u32)
        .map(|i| VirtualRegister {
            id: VirtualRegisterId(i),
            class: gpr_class,
            scalar_type: u64_type,
            origin: if i == 0 {
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                }
            } else {
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(i - 1),
                    operand: 0,
                }
            },
            definition_site: None,
            entry_fixed_view: None,
        })
        .collect();

    let mut func = base_function(vec![], vregs, insts, SelectedInstructionId(5), ret_key);

    super::cleanup::dce_and_copy_prop(
        &mut func,
        &super::SlotMap::new(),
        &super::FlatSet::new(),
        &super::FlatMap::new(),
        |_| false,
        |_| false,
    );

    assert!(
        func.blocks[0].instructions.is_empty(),
        "dead sub-slice ExactAdd/ExactSub and FrameAddress/CopyI64 chains must be iteratively eliminated, left: {:?}",
        func.blocks[0]
            .instructions
            .iter()
            .map(|i| &i.kind)
            .collect::<Vec<_>>()
    );
    let term_prov =
        &selected_instructions::terminator_instruction(&func.blocks[0].terminator).provenance;
    assert_eq!(
        term_prov.obligations.as_slice(),
        &[ob1, ob2, ob3],
        "eliminated instructions' obligations must be preserved on the block terminator"
    );
    assert!(
        !term_prov.work.is_empty(),
        "eliminated instructions' work provenance must be preserved on the block terminator"
    );
}

#[test]
fn dce_keeps_obligations_off_conditional_branch_when_host_instruction_survives() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let gpr_class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
    let add_imm_row = env.constraint(keys.add_i64_immediate).unwrap();
    let ext_row = env.constraint(keys.extend_integer_word).unwrap();
    let cmp0_row = env.constraint(keys.compare_i64_zero).unwrap();
    let br_zero_row = env.constraint(keys.conditional_branch).unwrap();
    let mat_row = env.constraint(keys.materialize_i64).unwrap();
    let ret_key = keys.return_unit;
    let u64_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let entry_param = VirtualRegisterId(0);
    let dead_exact = VirtualRegisterId(1);
    let live_val = VirtualRegisterId(2);
    let true_val = VirtualRegisterId(3);
    let false_val = VirtualRegisterId(4);

    let ob_inlined = semantic_vocabulary::ObligationId::new(1).unwrap();
    let inlined_machine = semantic_vocabulary::MachineId::new(9).unwrap();
    let ob_fact = optimization_core::AcceptedObligationFactIdentity::from_canonical_bytes(b"ct");
    let mut dead_prov = SelectedInstructionProvenance::default();
    dead_prov.push_inlined_obligation(inlined_machine, ob_inlined);

    let block0 = SelectedBlock {
        id: SelectedBlockId(0),
        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
        instructions: vec![
            SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::ExactAddI64Immediate {
                    immediate: IntegerValue::Unsigned(1),
                    obligation: ob_inlined,
                    accepted_fact: ob_fact,
                },
                constraint: keys.add_i64_immediate,
                operands: vec![
                    op_from(add_imm_row, 0, entry_param),
                    op_from(add_imm_row, 1, dead_exact),
                ]
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: dead_prov,
            },
            SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::BitwiseAndI64Immediate { mask: 255 },
                constraint: keys.extend_integer_word,
                operands: vec![
                    op_from(ext_row, 0, entry_param),
                    op_from(ext_row, 1, live_val),
                ]
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::CompareI64Zero,
                constraint: keys.compare_i64_zero,
                operands: vec![op_from(cmp0_row, 0, live_val)].into(),
                implicit_uses: cmp0_row.implicit_uses.clone().into(),
                implicit_defs: cmp0_row.implicit_defs.clone().into(),
                clobbers: cmp0_row.clobbers.clone().into(),
                provenance: SelectedInstructionProvenance::default(),
            },
        ],
        terminator: SelectedTerminator::ConditionalBranchZero {
            instruction: SelectedInstruction {
                id: SelectedInstructionId(3),
                kind: SelectedInstructionKind::ConditionalBranchZero,
                constraint: keys.conditional_branch,
                operands: Default::default(),
                implicit_uses: br_zero_row.implicit_uses.clone().into(),
                implicit_defs: br_zero_row.implicit_defs.clone().into(),
                clobbers: br_zero_row.clobbers.clone().into(),
                provenance: SelectedInstructionProvenance::default(),
            },
            when_zero: selected_instructions::SelectedSuccessor {
                role: SelectedSuccessorRole::Semantic,
                psi_edge: Some(EdgeId::new(1).unwrap()),
                block: SelectedBlockId(1),
                source_target: BlockId::new(2).unwrap(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
            when_nonzero: selected_instructions::SelectedSuccessor {
                role: SelectedSuccessorRole::Semantic,
                psi_edge: Some(EdgeId::new(2).unwrap()),
                block: SelectedBlockId(2),
                source_target: BlockId::new(3).unwrap(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
        },
    };
    let make_ret_block =
        |bid: u32, src_bid: u64, mat_id: u32, ret_id: u32, dst, val, edge| SelectedBlock {
            id: SelectedBlockId(bid),
            origin: SelectedBlockOrigin::Source(BlockId::new(src_bid).unwrap()),
            instructions: vec![SelectedInstruction {
                id: SelectedInstructionId(mat_id),
                kind: SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(val),
                },
                constraint: keys.materialize_i64,
                operands: vec![op_from(mat_row, 0, dst)].into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            }],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(ret_id),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: ret_key,
                    operands: Default::default(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(edge).unwrap(),
            },
        };
    let vregs = vec![
        VirtualRegister {
            id: entry_param,
            class: gpr_class,
            scalar_type: u64_type,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: dead_exact,
            class: gpr_class,
            scalar_type: u64_type,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(0),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: live_val,
            class: gpr_class,
            scalar_type: u64_type,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(1),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: true_val,
            class: gpr_class,
            scalar_type: u64_type,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(4),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: false_val,
            class: gpr_class,
            scalar_type: u64_type,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(6),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];
    let mut func = SelectedFunction {
        contracts: std::sync::Arc::new(SelectedFunctionContracts {
            machine: semantic_vocabulary::MachineId::new(1).unwrap(),
            attachment: None,
            provenance: TerminalPsiProvenance::default(),
            structural: None,
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            structural_block_parameters: Vec::new(),
            virtual_registers: vregs,
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![
            block0,
            make_ret_block(1, 2, 4, 5, true_val, 255, 3),
            make_ret_block(2, 3, 6, 7, false_val, 0, 4),
        ]
        .into(),
    };

    super::cleanup::dce_and_copy_prop(
        &mut func,
        &super::SlotMap::new(),
        &super::FlatSet::new(),
        &super::FlatMap::new(),
        |_| false,
        |_| false,
    );

    let term_prov =
        &selected_instructions::terminator_instruction(&func.blocks[0].terminator).provenance;
    assert!(
        !term_prov.has_any_obligations(),
        "DCE must keep dead-instruction obligations off conditional-branch terminators when a surviving host exists"
    );
    assert!(
        func.blocks[0]
            .instructions
            .iter()
            .any(|inst| !inst.kind.is_pure_flag_setter()
                && inst.provenance.inlined_obligations() == [(inlined_machine, ob_inlined)]),
        "dead-instruction obligation must be preserved on a surviving non-flag-setter host instruction"
    );
    assert!(
        super::if_convert::if_convert_diamonds(&mut func, &env, &keys, gpr_class),
        "downstream if_convert must remain enabled after DCE transfers dead obligations to a surviving host"
    );
}

#[test]
fn dce_does_not_attach_dead_provenance_to_frame_address_instruction() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let gpr_class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
    let add_imm_row = env.constraint(keys.add_i64_immediate).unwrap();
    let frame_addr_key = keys.frame_address.unwrap();
    let frame_addr_row = env.constraint(frame_addr_key).unwrap();
    let br_zero_row = env.constraint(keys.conditional_branch).unwrap();
    let u64_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let entry_param = VirtualRegisterId(0);
    let dead_exact = VirtualRegisterId(1);
    let addr_reg = VirtualRegisterId(2);
    let slot = LocalStorageSlotId::StructuralBlockParameter {
        block: BlockId::new(1).unwrap(),
        place: semantic_vocabulary::PlaceId::new(2).unwrap(),
    };

    let ob_dead = semantic_vocabulary::ObligationId::new(2).unwrap();
    let op_dead = semantic_vocabulary::OperationId::new(2).unwrap();
    let ob_fact = optimization_core::AcceptedObligationFactIdentity::from_canonical_bytes(b"fa");
    let mut dead_prov = SelectedInstructionProvenance::default();
    dead_prov.operations.push(op_dead);
    dead_prov.obligations.push(ob_dead);

    let block0 = SelectedBlock {
        id: SelectedBlockId(0),
        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
        instructions: vec![
            SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::ExactAddI64Immediate {
                    immediate: IntegerValue::Unsigned(1),
                    obligation: ob_dead,
                    accepted_fact: ob_fact,
                },
                constraint: keys.add_i64_immediate,
                operands: vec![
                    op_from(add_imm_row, 0, entry_param),
                    op_from(add_imm_row, 1, dead_exact),
                ]
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: dead_prov,
            },
            SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                constraint: frame_addr_key,
                operands: vec![op_from(frame_addr_row, 0, addr_reg)].into(),
                implicit_uses: frame_addr_row.implicit_uses.clone().into(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            },
        ],
        terminator: SelectedTerminator::ConditionalBranchZero {
            instruction: SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::ConditionalBranchZero,
                constraint: keys.conditional_branch,
                operands: Default::default(),
                implicit_uses: br_zero_row.implicit_uses.clone().into(),
                implicit_defs: br_zero_row.implicit_defs.clone().into(),
                clobbers: br_zero_row.clobbers.clone().into(),
                provenance: SelectedInstructionProvenance::default(),
            },
            when_zero: selected_instructions::SelectedSuccessor {
                role: SelectedSuccessorRole::Semantic,
                psi_edge: Some(EdgeId::new(1).unwrap()),
                block: SelectedBlockId(1),
                source_target: BlockId::new(2).unwrap(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
            when_nonzero: selected_instructions::SelectedSuccessor {
                role: SelectedSuccessorRole::Semantic,
                psi_edge: Some(EdgeId::new(2).unwrap()),
                block: SelectedBlockId(1),
                source_target: BlockId::new(2).unwrap(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
        },
    };
    let ret_block = SelectedBlock {
        id: SelectedBlockId(1),
        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
        instructions: Vec::new(),
        terminator: SelectedTerminator::Return {
            instruction: SelectedInstruction {
                id: SelectedInstructionId(3),
                kind: SelectedInstructionKind::ReturnUnit,
                constraint: keys.return_unit,
                operands: vec![SelectedOperand {
                    operand: 0,
                    virtual_register: addr_reg,
                    access: RegisterOperandAccess::Use,
                    class: gpr_class,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                }]
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            },
            psi_return_edge: EdgeId::new(3).unwrap(),
        },
    };
    let vregs = vec![
        VirtualRegister {
            id: entry_param,
            class: gpr_class,
            scalar_type: u64_type,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: dead_exact,
            class: gpr_class,
            scalar_type: u64_type,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(0),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: addr_reg,
            class: gpr_class,
            scalar_type: u64_type,
            origin: VirtualRegisterOrigin::AbiTransport {
                instruction: SelectedInstructionId(1),
                place: semantic_vocabulary::PlaceId::new(2).unwrap(),
                byte_offset: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];
    let mut func = SelectedFunction {
        contracts: std::sync::Arc::new(SelectedFunctionContracts {
            machine: semantic_vocabulary::MachineId::new(1).unwrap(),
            attachment: None,
            provenance: TerminalPsiProvenance::default(),
            structural: None,
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            structural_block_parameters: Vec::new(),
            virtual_registers: vregs,
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![block0, ret_block].into(),
    };

    super::cleanup::dce_and_copy_prop(
        &mut func,
        &super::SlotMap::new(),
        &super::FlatSet::new(),
        &super::FlatMap::new(),
        |_| false,
        |_| false,
    );

    let frame_addr = func.blocks[0]
        .instructions
        .iter()
        .find(|inst| matches!(inst.kind, SelectedInstructionKind::FrameAddress { .. }))
        .expect("FrameAddress anchor must survive DCE");
    assert_eq!(
        frame_addr.provenance,
        SelectedInstructionProvenance::default(),
        "DCE must never attach dead-instruction provenance onto a FrameAddress custody anchor"
    );
    let term_prov =
        &selected_instructions::terminator_instruction(&func.blocks[0].terminator).provenance;
    assert_eq!(
        term_prov.obligations.as_slice(),
        &[ob_dead],
        "dead-instruction obligation must fall back to the terminator when only FrameAddress survives"
    );
}

#[test]
fn fuse_packed_reg_ops_fuses_sshr_i16x8_and_sqxtun_into_sqshrun() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let packed_keys = super::PackedRegKeys::from_keys(&keys, &env).unwrap();
    let vec_class = env
        .constraint(packed_keys.shift_right_reg)
        .unwrap()
        .operands[0]
        .class;
    let sshr_row = env.constraint(packed_keys.shift_right_reg).unwrap();
    let narrow_pair_key = packed_keys.narrow_pair_i16x8_to_u8x16_reg.unwrap();
    let narrow_pair_row = env.constraint(narrow_pair_key).unwrap();
    let narrow_u8x8_key = packed_keys.narrow_u8x8_reg;
    let narrow_u8x8_row = env.constraint(narrow_u8x8_key).unwrap();
    let ret_key = keys.return_unit;
    let u128_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());

    // v0, v1, v2 are entry inputs; v3 = sshr(v0, 5), v4 = sshr(v1, 5),
    // v5 = narrow_pair(v3, v4) -> fuses to sqshrun.8b + sqshrun2.16b.
    // v6 = sshr(v2, 5), v7 = narrow_u8x8(v6) -> fuses to sqshrun.8b.
    // Negative cases in the same block:
    // - v8 = sshr(v0, 9), v9 = narrow_u8x8(v8) -> count > 8, must NOT fuse.
    // - v10 = sshr(v0, 5), v11 = sshr(v1, 6), v12 = narrow_pair(v10, v11) -> mismatched count, must NOT fuse.
    // - v13 = sshr(v2, 5) used by both v14 = narrow_u8x8(v13) and v15 = narrow_u8x8(v13) -> multi-use, must NOT fuse.
    let vregs: Vec<VirtualRegister> = (0..=15_u32)
        .map(|i| VirtualRegister {
            id: VirtualRegisterId(i),
            class: vec_class,
            scalar_type: u128_type,
            origin: if i <= 2 {
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(u64::from(i) + 1).unwrap(),
                    parameter_index: i as usize,
                }
            } else {
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(i - 3),
                    operand: 0,
                }
            },
            definition_site: None,
            entry_fixed_view: None,
        })
        .collect();

    let mk_sshr = |id: u32, src: u32, dst: u32, count: u8| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind: SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { count },
        constraint: packed_keys.shift_right_reg,
        operands: (vec![
            op_from(sshr_row, 0, VirtualRegisterId(src)),
            op_from(sshr_row, 1, VirtualRegisterId(dst)),
        ])
        .into(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let mk_narrow_pair = |id: u32, lo: u32, hi: u32, dst: u32| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind: SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16SaturatingReg,
        constraint: narrow_pair_key,
        operands: (vec![
            op_from(narrow_pair_row, 0, VirtualRegisterId(lo)),
            op_from(narrow_pair_row, 1, VirtualRegisterId(hi)),
            op_from(narrow_pair_row, 2, VirtualRegisterId(dst)),
        ])
        .into(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: (narrow_pair_row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let mk_narrow_u8x8 = |id: u32, src: u32, dst: u32| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind: SelectedInstructionKind::PackedNarrowI16x8ToU8x8SaturatingReg,
        constraint: narrow_u8x8_key,
        operands: (vec![
            op_from(narrow_u8x8_row, 0, VirtualRegisterId(src)),
            op_from(narrow_u8x8_row, 1, VirtualRegisterId(dst)),
        ])
        .into(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let insts = vec![
        mk_sshr(0, 0, 3, 5),
        mk_sshr(1, 1, 4, 5),
        mk_narrow_pair(2, 3, 4, 5),
        mk_sshr(3, 2, 6, 5),
        mk_narrow_u8x8(4, 6, 7),
        // Negative 1: count = 9 (> 8)
        mk_sshr(5, 0, 8, 9),
        mk_narrow_u8x8(6, 8, 9),
        // Negative 2: mismatched counts 5 vs 6
        mk_sshr(7, 0, 10, 5),
        mk_sshr(8, 1, 11, 6),
        mk_narrow_pair(9, 10, 11, 12),
        // Negative 3: multi-use sshr result v13
        mk_sshr(10, 2, 13, 5),
        mk_narrow_u8x8(11, 13, 14),
        mk_narrow_u8x8(12, 13, 15),
    ];

    let mut func = base_function(vec![], vregs, insts, SelectedInstructionId(13), ret_key);

    let changed = super::cleanup::fuse_packed_reg_ops(&mut func, &env, &packed_keys, |_| false);
    assert!(
        changed,
        "fuse_packed_reg_ops should fuse pair and unary sqshrun"
    );

    let kinds: Vec<&SelectedInstructionKind> = func.blocks[0]
        .instructions
        .iter()
        .map(|i| &i.kind)
        .collect();
    assert_eq!(
        kinds[2],
        &SelectedInstructionKind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg {
            count: 5
        }
    );
    assert_eq!(
        func.blocks[0].instructions[2].operands[0].virtual_register,
        VirtualRegisterId(0)
    );
    assert_eq!(
        func.blocks[0].instructions[2].operands[1].virtual_register,
        VirtualRegisterId(1)
    );
    assert_eq!(
        func.blocks[0].instructions[2].operands[2].virtual_register,
        VirtualRegisterId(5)
    );

    assert_eq!(
        kinds[4],
        &SelectedInstructionKind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg {
            count: 5
        }
    );
    assert_eq!(
        func.blocks[0].instructions[4].operands[0].virtual_register,
        VirtualRegisterId(2)
    );
    assert_eq!(
        func.blocks[0].instructions[4].operands[1].virtual_register,
        VirtualRegisterId(7)
    );

    // Negative cases must remain unfused.
    assert_eq!(
        kinds[6],
        &SelectedInstructionKind::PackedNarrowI16x8ToU8x8SaturatingReg
    );
    assert_eq!(
        kinds[9],
        &SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16SaturatingReg
    );
    assert_eq!(
        kinds[11],
        &SelectedInstructionKind::PackedNarrowI16x8ToU8x8SaturatingReg
    );
    assert_eq!(
        kinds[12],
        &SelectedInstructionKind::PackedNarrowI16x8ToU8x8SaturatingReg
    );
}

#[test]
fn fuse_packed_reg_ops_fuses_sqrshrun_pair_on_aarch64() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let packed_keys = super::PackedRegKeys::from_keys(&keys, &env).unwrap();
    let narrow_pair_key = packed_keys.narrow_pair_i16x8_to_u8x16_reg.unwrap();
    let narrow_u8x8_key = packed_keys.narrow_u8x8_reg;
    let narrow_u8x8_row = env.constraint(narrow_u8x8_key).unwrap();
    let concat_key = keys.packed_concat_u8x8_reg.unwrap();
    let concat_row = env.constraint(concat_key).unwrap();
    let vec_class = narrow_u8x8_row.operands[0].class;
    let u128_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());
    let vregs: Vec<VirtualRegister> = (0..=11_u32)
        .map(|i| VirtualRegister {
            id: VirtualRegisterId(i),
            class: vec_class,
            scalar_type: u128_type,
            origin: if i <= 1 {
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(u64::from(i) + 1).unwrap(),
                    parameter_index: i as usize,
                }
            } else {
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(i - 2),
                    operand: 0,
                }
            },
            definition_site: None,
            entry_fixed_view: None,
        })
        .collect();
    let mk_sqrshrun = |id: u32, src: u32, dst: u32, count: u8| {
        SelectedInstruction {
        id: SelectedInstructionId(id),
        kind: SelectedInstructionKind::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg {
            count,
        },
        constraint: narrow_u8x8_key,
        operands: vec![
            op_from(narrow_u8x8_row, 0, VirtualRegisterId(src)),
            op_from(narrow_u8x8_row, 1, VirtualRegisterId(dst)),
        ]
        .into(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: (narrow_u8x8_row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    }
    };
    let mk_concat = |id: u32, lo: u32, hi: u32, dst: u32| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind: SelectedInstructionKind::PackedConcatU8x8Reg,
        constraint: concat_key,
        operands: vec![
            op_from(concat_row, 0, VirtualRegisterId(lo)),
            op_from(concat_row, 1, VirtualRegisterId(hi)),
            op_from(concat_row, 2, VirtualRegisterId(dst)),
        ]
        .into(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: (concat_row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let insts = vec![
        // Positive: matching count 5 fuses to paired sqrshrun.8b + sqrshrun2.16b.
        mk_sqrshrun(0, 0, 2, 5),
        mk_sqrshrun(1, 1, 3, 5),
        mk_concat(2, 2, 3, 4),
        // Negative 1: mismatched counts 5 vs 6 must remain unfused.
        mk_sqrshrun(3, 0, 5, 5),
        mk_sqrshrun(4, 1, 6, 6),
        mk_concat(5, 5, 6, 7),
        // Negative 2: identical operand (left == right) must remain unfused.
        mk_sqrshrun(6, 0, 8, 5),
        mk_concat(7, 8, 8, 9),
        // Negative 3: count > 8 must remain unfused.
        mk_sqrshrun(8, 0, 10, 9),
        mk_sqrshrun(9, 1, 11, 9),
        mk_concat(10, 10, 11, 4),
    ];
    let mut func = base_function(
        vec![],
        vregs,
        insts,
        SelectedInstructionId(11),
        keys.return_unit,
    );
    let changed = super::cleanup::fuse_packed_reg_ops(&mut func, &env, &packed_keys, |_| false);
    assert!(changed, "expected paired sqrshrun fusion");
    let fused = &func.blocks[0].instructions[2];
    assert_eq!(
        fused.kind,
        SelectedInstructionKind::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg {
            count: 5
        }
    );
    assert_eq!(fused.constraint, narrow_pair_key);
    assert_eq!(fused.operands[0].virtual_register, VirtualRegisterId(0));
    assert_eq!(fused.operands[1].virtual_register, VirtualRegisterId(1));
    assert_eq!(fused.operands[2].virtual_register, VirtualRegisterId(4));
    assert_eq!(
        func.blocks[0].instructions[5].kind,
        SelectedInstructionKind::PackedConcatU8x8Reg
    );
    assert_eq!(
        func.blocks[0].instructions[7].kind,
        SelectedInstructionKind::PackedConcatU8x8Reg
    );
    assert_eq!(
        func.blocks[0].instructions[10].kind,
        SelectedInstructionKind::PackedConcatU8x8Reg
    );
}

#[test]
fn if_convert_diamond_emits_select_i64_and_removes_conditional_branch() {
    for target in [NativeTarget::linux_x64(), NativeTarget::macos_arm64()] {
        check_scalar_diamonds(target);
    }
}

fn check_scalar_diamonds(target: NativeTarget) {
    use operation_operands::values::ValueBinding;
    use selected_instructions::compaction::prune_dead_metadata;
    use selected_instructions::{
        SelectI64Condition, SelectedBlocks, SelectedSuccessor, SelectedSuccessorRole,
        SelectedValueBinding, SelectedValueTransport,
    };

    let env = register_environment::baseline_target_register_environment(target).unwrap();
    let keys = env.selected_keys();
    let gpr_row = env.constraint(keys.copy_i64).unwrap();
    let gpr_class = gpr_row.operands[0].class;
    let cmp_row = env.constraint(keys.compare_i64).unwrap();
    let add_row = env.constraint(keys.add_i64).unwrap();
    let mat_row = env.constraint(keys.materialize_i64).unwrap();
    let br_row = env.constraint(keys.conditional_branch).unwrap();
    let jmp_row = env.constraint(keys.jump).unwrap();
    let ret_row = env.constraint(keys.return_i64).unwrap();
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let mk_vreg = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
        id: VirtualRegisterId(id),
        class: gpr_class,
        scalar_type: u64_ty,
        origin,
        definition_site: None,
        entry_fixed_view: None,
    };
    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   key: register_model::RegisterConstraintKey,
                   row: &RegisterInstructionConstraint,
                   ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: (ops
            .iter()
            .enumerate()
            .map(|(i, &v)| op_from(row, i, v))
            .collect::<Vec<_>>())
        .into(),
        implicit_uses: (row.implicit_uses.as_slice()).into(),
        implicit_defs: (row.implicit_defs.as_slice()).into(),
        clobbers: (row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let mk_binding = |arg: u32, param: u32| SelectedValueBinding {
        semantic: ValueBinding {
            argument: ValueId::new(u64::from(arg) + 1).unwrap(),
            parameter: ValueId::new(u64::from(param) + 1).unwrap(),
            scalar_type: u64_ty,
        },
        transport: SelectedValueTransport::Registers {
            argument: VirtualRegisterId(arg),
            parameter: VirtualRegisterId(param),
        },
    };
    let succ =
        |blk: u32, src: u64, edge: u64, bindings: Vec<SelectedValueBinding>| SelectedSuccessor {
            block: SelectedBlockId(blk),
            role: SelectedSuccessorRole::Semantic,
            source_target: BlockId::new(src).unwrap(),
            psi_edge: Some(EdgeId::new(edge).unwrap()),
            structural_case: None,
            bindings,
            structural_bindings: vec![],
            work: vec![],
        };

    // Header (b0): cmp x, y; b.lt Then (b1) else Else (b2)
    // Then (b1): t = x + 7; jump Join(p = t)
    // Else (b2): e = 42; jump Join(p = e)
    // Join (b3): return p
    let mut func = base_function(
        vec![],
        vec![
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
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(10),
                    operand: 1,
                },
            ),
            mk_vreg(
                3,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(20),
                    operand: 0,
                },
            ),
            mk_vreg(
                4,
                VirtualRegisterOrigin::BlockParameter {
                    source_value: ValueId::new(5).unwrap(),
                    block: SelectedBlockId(3),
                    parameter_index: 0,
                },
            ),
        ],
        vec![],
        SelectedInstructionId(30),
        keys.return_unit,
    );
    func.blocks = SelectedBlocks::from(vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![mk_inst(
                1,
                SelectedInstructionKind::CompareI64,
                keys.compare_i64,
                cmp_row,
                &[VirtualRegisterId(0), VirtualRegisterId(1)],
            )],
            terminator: SelectedTerminator::ConditionalBranchI64LessThan {
                instruction: mk_inst(
                    2,
                    SelectedInstructionKind::ConditionalBranchI64LessThan,
                    keys.conditional_branch,
                    br_row,
                    &[],
                ),
                when_less: succ(1, 2, 1, vec![]),
                when_not_less: succ(2, 3, 2, vec![]),
            },
        },
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![mk_inst(
                10,
                SelectedInstructionKind::WrappingAddI64,
                keys.add_i64,
                add_row,
                &[
                    VirtualRegisterId(0),
                    VirtualRegisterId(1),
                    VirtualRegisterId(2),
                ],
            )],
            terminator: SelectedTerminator::Jump {
                instruction: mk_inst(11, SelectedInstructionKind::Jump, keys.jump, jmp_row, &[]),
                successor: succ(3, 4, 3, vec![mk_binding(2, 4)]),
            },
        },
        SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: vec![mk_inst(
                20,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(42),
                },
                keys.materialize_i64,
                mat_row,
                &[VirtualRegisterId(3)],
            )],
            terminator: SelectedTerminator::Jump {
                instruction: mk_inst(21, SelectedInstructionKind::Jump, keys.jump, jmp_row, &[]),
                successor: succ(3, 4, 4, vec![mk_binding(3, 4)]),
            },
        },
        SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
            instructions: vec![],
            terminator: SelectedTerminator::Return {
                instruction: mk_inst(
                    30,
                    SelectedInstructionKind::ReturnScalar,
                    keys.return_i64,
                    ret_row,
                    &[VirtualRegisterId(4)],
                ),
                psi_return_edge: EdgeId::new(5).unwrap(),
            },
        },
    ]);

    let convert = |function: &mut SelectedFunction| {
        super::if_convert::if_convert_diamonds(function, &env, &keys, gpr_class)
    };
    let check_selects = |function: &SelectedFunction, expected: &[(u32, u32)]| {
        assert!(function.blocks.iter().all(|block| matches!(
            block.terminator,
            SelectedTerminator::Jump { .. } | SelectedTerminator::Return { .. }
        )));
        let pairs = function.blocks[0]
            .instructions
            .iter()
            .filter(|instruction| {
                matches!(
                    instruction.kind,
                    SelectedInstructionKind::SelectI64 {
                        condition: SelectI64Condition::I64LessThan
                    }
                )
            })
            .map(|instruction| {
                (
                    instruction.operands[0].virtual_register.0,
                    instruction.operands[1].virtual_register.0,
                )
            })
            .collect::<Vec<_>>();
        assert_eq!(pairs, expected, "{target:?}");
    };

    // A direct false edge carries the old value. On x86 the subtraction
    // clobbers flags and must precede the comparison.
    let mut update = func.clone();
    let mut header = update.blocks[0].clone();
    let SelectedTerminator::ConditionalBranchI64LessThan { when_not_less, .. } =
        &mut header.terminator
    else {
        unreachable!()
    };
    *when_not_less = succ(3, 4, 2, vec![mk_binding(0, 4)]);
    let mut subtract = update.blocks[1].clone();
    subtract.instructions[0].kind = SelectedInstructionKind::WrappingSubtractI64;
    update.blocks = SelectedBlocks::from(vec![header.clone(), subtract, func.blocks[3].clone()]);
    update
        .virtual_registers
        .retain(|register| register.id != VirtualRegisterId(3));
    assert!(convert(&mut update));
    check_selects(&update, &[(2, 0)]);
    assert!(matches!(
        update.blocks[0].instructions[0].kind,
        SelectedInstructionKind::WrappingSubtractI64
    ));

    // Both arms have collapsed to argument lists, including a parallel swap.
    let mut direct = func.clone();
    direct
        .virtual_registers
        .retain(|register| !matches!(register.id.0, 2 | 3));
    for count in 1..=5 {
        let SelectedTerminator::ConditionalBranchI64LessThan {
            when_less,
            when_not_less,
            ..
        } = &mut header.terminator
        else {
            unreachable!()
        };
        if count > 1 {
            let parameter = count + 3;
            direct.virtual_registers.push(mk_vreg(
                parameter,
                VirtualRegisterOrigin::BlockParameter {
                    source_value: ValueId::new(u64::from(parameter) + 1).unwrap(),
                    block: SelectedBlockId(3),
                    parameter_index: (count - 1) as _,
                },
            ));
            when_less
                .bindings
                .push(mk_binding(1 - count % 2, parameter));
            when_not_less
                .bindings
                .push(mk_binding(count % 2, parameter));
        } else {
            *when_less = succ(3, 4, 1, vec![mk_binding(0, 4)]);
            when_not_less.bindings[0] = mk_binding(1, 4);
        }
        let mut candidate = direct.clone();
        candidate.blocks = SelectedBlocks::from(vec![header.clone(), func.blocks[3].clone()]);
        assert_eq!(convert(&mut candidate), count <= 4);
        if count <= 4 {
            check_selects(
                &candidate,
                &[(0, 1), (1, 0), (0, 1), (1, 0)][..count as usize],
            );
        }
    }

    // Keep both results live after the join.
    let mut pair = func.clone();
    pair.virtual_registers.push(mk_vreg(
        5,
        VirtualRegisterOrigin::BlockParameter {
            source_value: ValueId::new(6).unwrap(),
            block: SelectedBlockId(3),
            parameter_index: 1,
        },
    ));
    for (block, argument) in [(1, 1), (2, 0)] {
        let SelectedTerminator::Jump { successor, .. } = &mut pair.blocks[block].terminator else {
            unreachable!()
        };
        successor.bindings.push(mk_binding(argument, 5));
    }
    pair.virtual_registers.push(mk_vreg(
        6,
        VirtualRegisterOrigin::InstructionScratch {
            instruction: SelectedInstructionId(29),
            operand: 2,
        },
    ));
    pair.blocks[3].instructions.push(mk_inst(
        29,
        SelectedInstructionKind::WrappingAddI64,
        keys.add_i64,
        add_row,
        &[
            VirtualRegisterId(4),
            VirtualRegisterId(5),
            VirtualRegisterId(6),
        ],
    ));
    let SelectedTerminator::Return { instruction, .. } = &mut pair.blocks[3].terminator else {
        unreachable!()
    };
    instruction.operands[0].virtual_register = VirtualRegisterId(6);
    assert!(convert(&mut pair));
    check_selects(&pair, &[(2, 3), (1, 0)]);

    // Count work on both sides, even when every instruction is pure (MAX_TOTAL_NON_COPY = 4).
    let mut costly = func.clone();
    for extra in 0..3 {
        let register = 5 + extra;
        costly.virtual_registers.push(mk_vreg(
            register,
            VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(40 + extra),
                operand: 0,
            },
        ));
        costly.blocks[1].instructions.push(mk_inst(
            40 + extra,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(7),
            },
            keys.materialize_i64,
            mat_row,
            &[VirtualRegisterId(register)],
        ));
        let mut candidate = costly.clone();
        assert_eq!(convert(&mut candidate), extra < 2);
        if extra == 2 {
            assert!(matches!(
                candidate.blocks[0].terminator,
                SelectedTerminator::ConditionalBranchI64LessThan { .. }
            ));
        }
    }

    assert!(
        convert(&mut func),
        "pure diamond must be if-converted to SelectI64"
    );
    prune_dead_metadata(&mut func);
    crate::selected_rewrites::cfg_cleanup::merge_single_predecessor_blocks(&mut func);

    assert_eq!(
        func.blocks.len(),
        1,
        "diamond + join must collapse to 1 block"
    );
    let selects: Vec<_> = func.blocks[0]
        .instructions
        .iter()
        .filter(|i| {
            matches!(
                i.kind,
                SelectedInstructionKind::SelectI64 {
                    condition: SelectI64Condition::I64LessThan
                }
            )
        })
        .collect();
    assert_eq!(
        selects.len(),
        1,
        "must emit exactly one SelectI64(I64LessThan)"
    );
    assert!(
        matches!(func.blocks[0].terminator, SelectedTerminator::Return { .. }),
        "collapsed block must end directly in Return with 0 conditional branches"
    );
}

#[test]
fn if_convert_refuses_load_store_call_and_division_arms() {
    use operation_operands::values::ValueBinding;
    use selected_instructions::{
        SelectedBlocks, SelectedSuccessor, SelectedSuccessorRole, SelectedValueBinding,
        SelectedValueTransport,
    };

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let gpr_row = env.constraint(keys.copy_i64).unwrap();
    let gpr_class = gpr_row.operands[0].class;
    let cmp_row = env.constraint(keys.compare_i64).unwrap();
    let load_key = keys.load64.unwrap();
    let load_row = env.constraint(load_key).unwrap();
    let load8_key = keys.load8.unwrap();
    let load8_row = env.constraint(load8_key).unwrap();
    let br_row = env.constraint(keys.conditional_branch).unwrap();
    let jmp_row = env.constraint(keys.jump).unwrap();
    let ret_row = env.constraint(keys.return_i64).unwrap();
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let mk_vreg = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
        id: VirtualRegisterId(id),
        class: gpr_class,
        scalar_type: u64_ty,
        origin,
        definition_site: None,
        entry_fixed_view: None,
    };
    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   key: register_model::RegisterConstraintKey,
                   row: &RegisterInstructionConstraint,
                   ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: (ops
            .iter()
            .enumerate()
            .map(|(i, &v)| op_from(row, i, v))
            .collect::<Vec<_>>())
        .into(),
        implicit_uses: (row.implicit_uses.as_slice()).into(),
        implicit_defs: (row.implicit_defs.as_slice()).into(),
        clobbers: (row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let mk_binding = |arg: u32, param: u32| SelectedValueBinding {
        semantic: ValueBinding {
            argument: ValueId::new(u64::from(arg) + 1).unwrap(),
            parameter: ValueId::new(u64::from(param) + 1).unwrap(),
            scalar_type: u64_ty,
        },
        transport: SelectedValueTransport::Registers {
            argument: VirtualRegisterId(arg),
            parameter: VirtualRegisterId(param),
        },
    };
    let succ =
        |blk: u32, src: u64, edge: u64, bindings: Vec<SelectedValueBinding>| SelectedSuccessor {
            block: SelectedBlockId(blk),
            role: SelectedSuccessorRole::Semantic,
            source_target: BlockId::new(src).unwrap(),
            psi_edge: Some(EdgeId::new(edge).unwrap()),
            structural_case: None,
            bindings,
            structural_bindings: vec![],
            work: vec![],
        };

    let store = keys.store.unwrap();
    let call = keys.call_unit[0];
    for (label, impure_inst) in [
        (
            "store",
            mk_inst(
                10,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                store,
                env.constraint(store).unwrap(),
                &[VirtualRegisterId(0), VirtualRegisterId(1)],
            ),
        ),
        (
            "call",
            mk_inst(
                10,
                SelectedInstructionKind::CallUnit {
                    target: selected_instructions::SelectedCallTarget::Machine(
                        MachineId::new(9).unwrap(),
                    ),
                },
                call,
                env.constraint(call).unwrap(),
                &[],
            ),
        ),
        (
            "division",
            mk_inst(
                10,
                SelectedInstructionKind::ExactDivideU64 {
                    obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
                    accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes(
                        [7; 32],
                    ),
                },
                keys.divide_u64,
                env.constraint(keys.divide_u64).unwrap(),
                &[
                    VirtualRegisterId(0),
                    VirtualRegisterId(1),
                    VirtualRegisterId(2),
                ],
            ),
        ),
        (
            "Load64",
            mk_inst(
                10,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                load_key,
                load_row,
                &[VirtualRegisterId(0), VirtualRegisterId(2)],
            ),
        ),
        (
            "Load8",
            mk_inst(
                10,
                SelectedInstructionKind::Load8 { byte_offset: 0 },
                load8_key,
                load8_row,
                &[VirtualRegisterId(0), VirtualRegisterId(2)],
            ),
        ),
    ] {
        let needs_copy = matches!(
            impure_inst.kind,
            SelectedInstructionKind::Store { .. } | SelectedInstructionKind::CallUnit { .. }
        );
        let mut func = base_function(
            vec![],
            vec![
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
                    VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(if needs_copy { 12 } else { 10 }),
                        operand: if matches!(
                            impure_inst.kind,
                            SelectedInstructionKind::ExactDivideU64 { .. }
                        ) {
                            2
                        } else {
                            1
                        },
                    },
                ),
                mk_vreg(
                    3,
                    VirtualRegisterOrigin::BlockParameter {
                        source_value: ValueId::new(4).unwrap(),
                        block: SelectedBlockId(2),
                        parameter_index: 0,
                    },
                ),
            ],
            vec![],
            SelectedInstructionId(20),
            keys.return_unit,
        );
        func.blocks = SelectedBlocks::from(vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![mk_inst(
                    1,
                    SelectedInstructionKind::CompareI64,
                    keys.compare_i64,
                    cmp_row,
                    &[VirtualRegisterId(0), VirtualRegisterId(1)],
                )],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: mk_inst(
                        2,
                        SelectedInstructionKind::ConditionalBranchNonZero,
                        keys.conditional_branch,
                        br_row,
                        &[],
                    ),
                    when_nonzero: succ(1, 2, 1, vec![]),
                    when_zero: succ(2, 3, 2, vec![mk_binding(1, 3)]),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: if needs_copy {
                    vec![
                        impure_inst,
                        mk_inst(
                            12,
                            SelectedInstructionKind::CopyI64,
                            keys.copy_i64,
                            gpr_row,
                            &[VirtualRegisterId(0), VirtualRegisterId(2)],
                        ),
                    ]
                } else {
                    vec![impure_inst]
                },
                terminator: SelectedTerminator::Jump {
                    instruction: mk_inst(
                        11,
                        SelectedInstructionKind::Jump,
                        keys.jump,
                        jmp_row,
                        &[],
                    ),
                    successor: succ(2, 3, 3, vec![mk_binding(2, 3)]),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                instructions: vec![],
                terminator: SelectedTerminator::Return {
                    instruction: mk_inst(
                        20,
                        SelectedInstructionKind::ReturnScalar,
                        keys.return_i64,
                        ret_row,
                        &[VirtualRegisterId(3)],
                    ),
                    psi_return_edge: EdgeId::new(4).unwrap(),
                },
            },
        ]);

        let changed = super::if_convert::if_convert_diamonds(&mut func, &env, &keys, gpr_class);
        assert!(
            !changed,
            "impure {label} arm must never be speculatively if-converted"
        );
        assert!(
            matches!(
                func.blocks[0].terminator,
                SelectedTerminator::ConditionalBranch { .. }
            ),
            "branch must remain intact for {label}"
        );
    }
}

#[test]
fn licm_caps_cheap_address_offset_hoisting_under_high_gpr_pressure() {
    use selected_instructions::{SelectedBlocks, SelectedSuccessor, SelectedSuccessorRole};

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let gpr_row = env.constraint(keys.copy_i64).unwrap();
    let gpr_class = gpr_row.operands[0].class;
    let vec_class = env
        .constraint(keys.packed_add_i16x8_reg.unwrap())
        .unwrap()
        .operands[2]
        .class;
    let addr_key = keys.address_offset.unwrap();
    let addr_row = env.constraint(addr_key).unwrap();
    let add_row = env.constraint(keys.add_i64).unwrap();
    let cmp_row = env.constraint(keys.compare_i64_zero).unwrap();
    let br_row = env.constraint(keys.conditional_branch).unwrap();
    let jmp_row = env.constraint(keys.jump).unwrap();
    let ret_row = env.constraint(keys.return_unit).unwrap();
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   key: register_model::RegisterConstraintKey,
                   row: &RegisterInstructionConstraint,
                   ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: (ops
            .iter()
            .enumerate()
            .map(|(i, &v)| op_from(row, i, v))
            .collect::<Vec<_>>())
        .into(),
        implicit_uses: (row.implicit_uses.as_slice()).into(),
        implicit_defs: (row.implicit_defs.as_slice()).into(),
        clobbers: (row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let succ = |blk: u32, src: u64, edge: u64| SelectedSuccessor {
        block: SelectedBlockId(blk),
        role: SelectedSuccessorRole::Semantic,
        source_target: BlockId::new(src).unwrap(),
        psi_edge: Some(EdgeId::new(edge).unwrap()),
        structural_case: None,
        bindings: vec![],
        structural_bindings: vec![],
        work: vec![],
    };

    let build_loop_func = |live_gpr_count: u32| -> SelectedFunction {
        let mut vregs: Vec<VirtualRegister> = (0..live_gpr_count)
            .map(|i| VirtualRegister {
                id: VirtualRegisterId(i),
                class: gpr_class,
                scalar_type: u64_ty,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(u64::from(i) + 1).unwrap(),
                    parameter_index: i as usize,
                },
                definition_site: None,
                entry_fixed_view: None,
            })
            .collect();
        let v_off = VirtualRegisterId(live_gpr_count);
        let v_sum = VirtualRegisterId(live_gpr_count + 1);
        vregs.push(VirtualRegister {
            id: v_off,
            class: gpr_class,
            scalar_type: u64_ty,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(10),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        vregs.push(VirtualRegister {
            id: v_sum,
            class: gpr_class,
            scalar_type: u64_ty,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(11),
                operand: 2,
            },
            definition_site: None,
            entry_fixed_view: None,
        });

        let mut loop_insts = vec![mk_inst(
            10,
            SelectedInstructionKind::AddressOffset { byte_offset: 32 },
            addr_key,
            addr_row,
            &[VirtualRegisterId(0), v_off],
        )];
        let mut acc = v_off;
        let mut next_id = 11u32;
        for i in 1..live_gpr_count {
            let dst = if i + 1 == live_gpr_count {
                v_sum
            } else {
                let d = VirtualRegisterId(live_gpr_count + 1 + i);
                vregs.push(VirtualRegister {
                    id: d,
                    class: gpr_class,
                    scalar_type: u64_ty,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(next_id),
                        operand: 2,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                });
                d
            };
            loop_insts.push(mk_inst(
                next_id,
                SelectedInstructionKind::WrappingAddI64,
                keys.add_i64,
                add_row,
                &[acc, VirtualRegisterId(i), dst],
            ));
            acc = dst;
            next_id += 1;
        }
        loop_insts.push(mk_inst(
            next_id,
            SelectedInstructionKind::CompareI64Zero,
            keys.compare_i64_zero,
            cmp_row,
            &[acc],
        ));

        let mut func = base_function(
            vec![],
            vregs,
            vec![],
            SelectedInstructionId(201),
            keys.return_unit,
        );
        func.blocks = SelectedBlocks::from(vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![],
                terminator: SelectedTerminator::Jump {
                    instruction: mk_inst(1, SelectedInstructionKind::Jump, keys.jump, jmp_row, &[]),
                    successor: succ(1, 2, 1),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: loop_insts,
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: mk_inst(
                        200,
                        SelectedInstructionKind::ConditionalBranchNonZero,
                        keys.conditional_branch,
                        br_row,
                        &[],
                    ),
                    when_nonzero: succ(1, 2, 2),
                    when_zero: succ(2, 3, 3),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                instructions: vec![],
                terminator: SelectedTerminator::Return {
                    instruction: mk_inst(
                        201,
                        SelectedInstructionKind::ReturnUnit,
                        keys.return_unit,
                        ret_row,
                        &[],
                    ),
                    psi_return_edge: EdgeId::new(4).unwrap(),
                },
            },
        ]);
        func
    };

    let empty_slots: std::collections::HashMap<LocalStorageSlotId, usize> =
        std::collections::HashMap::new();
    let empty_multi_def: std::collections::HashSet<VirtualRegisterId> =
        std::collections::HashSet::new();

    // Positive: low GPR pressure (3 live GPRs) -> AddressOffset hoists to preheader.
    let mut low_pressure = build_loop_func(3);
    let hoisted_low = super::licm::hoist_loop_invariants(
        &mut low_pressure,
        &env,
        vec_class,
        |s| empty_slots.get(&s).copied().unwrap_or(0),
        |v| empty_multi_def.contains(&v),
    );
    assert!(hoisted_low, "low-pressure loop must hoist AddressOffset");
    assert!(
        low_pressure.blocks[0].instructions.iter().any(|i| matches!(
            i.kind,
            SelectedInstructionKind::AddressOffset { byte_offset: 32 }
        )),
        "preheader must receive hoisted AddressOffset under low GPR pressure"
    );

    // Negative: high GPR pressure (22 live GPRs) -> cheap AddressOffset stays in loop.
    let mut high_pressure = build_loop_func(22);
    let hoisted_high = super::licm::hoist_loop_invariants(
        &mut high_pressure,
        &env,
        vec_class,
        |s| empty_slots.get(&s).copied().unwrap_or(0),
        |v| empty_multi_def.contains(&v),
    );
    assert!(
        !hoisted_high,
        "high-pressure loop must not hoist cheap AddressOffset and force stack spills"
    );
    assert!(
        high_pressure.blocks[1]
            .instructions
            .iter()
            .any(|i| matches!(
                i.kind,
                SelectedInstructionKind::AddressOffset { byte_offset: 32 }
            )),
        "AddressOffset must remain in loop body under high GPR pressure"
    );
}
#[test]
fn fold_addressing_modes_folds_frame_address_address_offset_and_indexed_load_on_aarch64() {
    use super::make_operands;
    use register_model::RegisterConstraintKey;
    use semantic_vocabulary::{OperationId, PlaceId};

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let gpr = env.constraint(keys.copy_i64).unwrap().operands[0].class;
    let vec128 = env
        .constraint(keys.packed_load_128.unwrap())
        .unwrap()
        .operands[1]
        .class;
    let u64_ty =
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 type"));
    let u128_ty =
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).expect("u128 type"));
    let slot = LocalStorageSlotId::Structural {
        operation: OperationId::new(1).unwrap(),
        place: PlaceId::new(1).unwrap(),
    };

    let make_inst = |id: u32,
                     kind: SelectedInstructionKind,
                     key: RegisterConstraintKey,
                     vregs: &[VirtualRegisterId]| {
        let row = env.constraint(key).unwrap();
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: make_operands(row, vregs).into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        }
    };

    let insts = vec![
        // 1. FrameAddress + Store(8) & Store(4) & Load64 & PackedLoad128 & PackedStore128 -> direct frame forms
        make_inst(
            0,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            keys.frame_address.unwrap(),
            &[VirtualRegisterId(3)],
        ),
        make_inst(
            1,
            SelectedInstructionKind::Store {
                byte_offset: 8,
                byte_size: 8,
            },
            keys.store.unwrap(),
            &[VirtualRegisterId(3), VirtualRegisterId(2)],
        ),
        make_inst(
            2,
            SelectedInstructionKind::Store {
                byte_offset: 4,
                byte_size: 4,
            },
            keys.store.unwrap(),
            &[VirtualRegisterId(3), VirtualRegisterId(2)],
        ),
        make_inst(
            3,
            SelectedInstructionKind::Load64 { byte_offset: 8 },
            keys.load64.unwrap(),
            &[VirtualRegisterId(3), VirtualRegisterId(4)],
        ),
        make_inst(
            4,
            SelectedInstructionKind::PackedLoad128 { byte_offset: 16 },
            keys.packed_load_128.unwrap(),
            &[VirtualRegisterId(3), VirtualRegisterId(5)],
        ),
        make_inst(
            5,
            SelectedInstructionKind::PackedStore128 { byte_offset: 32 },
            keys.packed_store_128.unwrap(),
            &[VirtualRegisterId(3), VirtualRegisterId(5)],
        ),
        // 2. AddressOffset + Load64 (aligned in-range -> folds; unaligned -> stays; out-of-range -> stays)
        make_inst(
            6,
            SelectedInstructionKind::AddressOffset { byte_offset: 16 },
            keys.address_offset.unwrap(),
            &[VirtualRegisterId(0), VirtualRegisterId(6)],
        ),
        make_inst(
            7,
            SelectedInstructionKind::Load64 { byte_offset: 8 },
            keys.load64.unwrap(),
            &[VirtualRegisterId(6), VirtualRegisterId(7)],
        ),
        make_inst(
            8,
            SelectedInstructionKind::AddressOffset { byte_offset: 3 },
            keys.address_offset.unwrap(),
            &[VirtualRegisterId(0), VirtualRegisterId(8)],
        ),
        make_inst(
            9,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            keys.load64.unwrap(),
            &[VirtualRegisterId(8), VirtualRegisterId(9)],
        ),
        make_inst(
            10,
            SelectedInstructionKind::AddressOffset { byte_offset: 40000 },
            keys.address_offset.unwrap(),
            &[VirtualRegisterId(0), VirtualRegisterId(10)],
        ),
        make_inst(
            11,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            keys.load64.unwrap(),
            &[VirtualRegisterId(10), VirtualRegisterId(11)],
        ),
        // 3. ShiftLeftI64Immediate(2) + WrappingAddI64 + Load32 { byte_offset: 0 } -> Load32Indexed
        make_inst(
            12,
            SelectedInstructionKind::ShiftLeftI64Immediate { shift: 2 },
            keys.copy_i64,
            &[VirtualRegisterId(1), VirtualRegisterId(12)],
        ),
        make_inst(
            13,
            SelectedInstructionKind::WrappingAddI64,
            keys.add_i64,
            &[
                VirtualRegisterId(0),
                VirtualRegisterId(12),
                VirtualRegisterId(13),
            ],
        ),
        make_inst(
            14,
            SelectedInstructionKind::Load32 { byte_offset: 0 },
            keys.load32.unwrap(),
            &[VirtualRegisterId(13), VirtualRegisterId(14)],
        ),
        // Combine results so none of the loads are dead
        make_inst(
            15,
            SelectedInstructionKind::WrappingAddI64,
            keys.add_i64,
            &[
                VirtualRegisterId(4),
                VirtualRegisterId(7),
                VirtualRegisterId(15),
            ],
        ),
        make_inst(
            16,
            SelectedInstructionKind::WrappingAddI64,
            keys.add_i64,
            &[
                VirtualRegisterId(9),
                VirtualRegisterId(11),
                VirtualRegisterId(16),
            ],
        ),
        make_inst(
            17,
            SelectedInstructionKind::WrappingAddI64,
            keys.add_i64,
            &[
                VirtualRegisterId(15),
                VirtualRegisterId(16),
                VirtualRegisterId(17),
            ],
        ),
        make_inst(
            18,
            SelectedInstructionKind::WrappingAddI64,
            keys.add_i64,
            &[
                VirtualRegisterId(17),
                VirtualRegisterId(14),
                VirtualRegisterId(18),
            ],
        ),
        make_inst(
            19,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            keys.store.unwrap(),
            &[VirtualRegisterId(0), VirtualRegisterId(18)],
        ),
    ];

    let vregs: Vec<VirtualRegister> = (0..=18)
        .map(|id| {
            let is_vec = id == 5;
            VirtualRegister {
                id: VirtualRegisterId(id),
                scalar_type: if is_vec { u128_ty } else { u64_ty },
                class: if is_vec { vec128 } else { gpr },
                origin: if id <= 2 {
                    VirtualRegisterOrigin::EntryParameter {
                        parameter_index: id as usize,
                        source_value: ValueId::new(u64::from(id) + 1).unwrap(),
                    }
                } else {
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(id),
                        source_value: ValueId::new(u64::from(id) + 1).unwrap(),
                    }
                },
                definition_site: None,
                entry_fixed_view: None,
            }
        })
        .collect();

    let mut func = base_function(
        vec![selected_instructions::SelectedLocalStorageSlot {
            id: slot,
            byte_size: 64,
            alignment: 16,
            reason: selected_instructions::StackSlotReason::for_test_slot(slot),
        }],
        vregs,
        insts,
        SelectedInstructionId(20),
        keys.return_unit,
    );

    let multi_def = super::collect_multi_def_vregs(&func);
    let folded = super::address_mode_fold::fold_load_store_addressing_modes(
        &mut func,
        &env,
        &keys,
        gpr,
        |v| multi_def.contains(&v),
    );
    assert!(folded, "expected addressing modes to fold");

    let slot_sizes: super::SlotMap<usize> = [(slot, 64)].into_iter().collect();
    let empty_non_escaping = super::FlatSet::new();
    let empty_edge_reads = super::FlatMap::new();
    let post_multi_def = super::collect_multi_def_vregs(&func);
    super::dce_and_copy_prop(
        &mut func,
        &slot_sizes,
        &empty_non_escaping,
        &empty_edge_reads,
        |v| post_multi_def.contains(&v),
        |_| false,
    );

    let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();

    // FrameAddress must be completely eliminated by DCE after folding!
    assert!(
        !kinds
            .iter()
            .any(|k| matches!(k, SelectedInstructionKind::FrameAddress { .. })),
        "dead FrameAddress must vanish after folding: {kinds:?}"
    );
    assert!(kinds.contains(&SelectedInstructionKind::Store64 {
        slot: FrameStorageSlotId::Local(slot),
        byte_offset: 8,
    }));
    assert!(kinds.contains(&SelectedInstructionKind::Store32Frame {
        slot: FrameStorageSlotId::Local(slot),
        byte_offset: 4,
    }));
    assert!(kinds.contains(&SelectedInstructionKind::Load64Frame {
        slot: FrameStorageSlotId::Local(slot),
        byte_offset: 8,
    }));
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedLoad128Frame {
            slot: FrameStorageSlotId::Local(slot),
            byte_offset: 16,
        })
    );
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedStore128Frame {
            slot: FrameStorageSlotId::Local(slot),
            byte_offset: 32,
        })
    );

    // Aligned in-range AddressOffset(16) + Load64(8) folded into Load64(24) and dead AddressOffset(16) removed.
    assert!(kinds.contains(&SelectedInstructionKind::Load64 { byte_offset: 24 }));
    assert!(!kinds.contains(&SelectedInstructionKind::AddressOffset { byte_offset: 16 }));
    // Unaligned (3) and out-of-range (40000) AddressOffsets stay unfolded safely.
    assert!(kinds.contains(&SelectedInstructionKind::AddressOffset { byte_offset: 3 }));
    assert!(kinds.contains(&SelectedInstructionKind::AddressOffset { byte_offset: 40000 }));

    // ShiftLeft(2) + WrappingAdd + Load32(0) folded into Load32Indexed and dead ShiftLeft removed.
    assert!(kinds.contains(&SelectedInstructionKind::Load32Indexed));
    assert!(
        !kinds
            .iter()
            .any(|k| matches!(k, SelectedInstructionKind::ShiftLeftI64Immediate { .. })),
        "dead ShiftLeftI64Immediate must vanish after folding to Load32Indexed: {kinds:?}"
    );
}

#[test]
fn fold_addressing_modes_folds_add_shifted_exact_add_and_packed_f32_indexed_on_aarch64() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let gpr64 = env.constraint(keys.copy_i64).unwrap().operands[0].class;
    let vec128 = env
        .constraint(keys.packed_load_32_zero_extend.unwrap())
        .unwrap()
        .operands[1]
        .class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let u128_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());
    let base_v = VirtualRegisterId(0);
    let idx_v = VirtualRegisterId(1);
    let add_shifted_ptr = VirtualRegisterId(2);
    let loaded_slice_i32 = VirtualRegisterId(3);
    let sh_exact = VirtualRegisterId(4);
    let exact_ptr = VirtualRegisterId(5);
    let loaded_exact_i32 = VirtualRegisterId(6);
    let sh_f32 = VirtualRegisterId(7);
    let bva_f32_ptr = VirtualRegisterId(8);
    let loaded_f32 = VirtualRegisterId(9);
    let wrap_f32_ptr = VirtualRegisterId(10);

    let mk_vreg = |id: VirtualRegisterId, ty, class| VirtualRegister {
        id,
        scalar_type: ty,
        class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: SelectedInstructionId(id.0),
            operand: 0,
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let mk_inst = |id, kind, key, ops: &[VirtualRegisterId]| {
        let row = env.constraint(key).unwrap();
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: (super::make_operands(row, ops)).into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        }
    };
    let vregs = vec![
        mk_vreg(base_v, u64_ty, gpr64),
        mk_vreg(idx_v, u64_ty, gpr64),
        mk_vreg(add_shifted_ptr, u64_ty, gpr64),
        mk_vreg(loaded_slice_i32, u64_ty, gpr64),
        mk_vreg(sh_exact, u64_ty, gpr64),
        mk_vreg(exact_ptr, u64_ty, gpr64),
        mk_vreg(loaded_exact_i32, u64_ty, gpr64),
        mk_vreg(sh_f32, u64_ty, gpr64),
        mk_vreg(bva_f32_ptr, u64_ty, gpr64),
        mk_vreg(loaded_f32, u128_ty, vec128),
        mk_vreg(wrap_f32_ptr, u64_ty, gpr64),
    ];

    let ob = semantic_vocabulary::ObligationId::new(1).unwrap();
    let fact = optimization_core::AcceptedObligationFactIdentity::from_bytes([0u8; 32]);
    let insts = vec![
        // 1. AddShiftedLeftI64(2) + Load32(0) -> Load32Indexed
        mk_inst(
            0,
            SelectedInstructionKind::AddShiftedLeftI64 { shift: 2 },
            keys.add_i64,
            &[base_v, idx_v, add_shifted_ptr],
        ),
        mk_inst(
            1,
            SelectedInstructionKind::Load32 { byte_offset: 0 },
            keys.load32.unwrap(),
            &[add_shifted_ptr, loaded_slice_i32],
        ),
        // 2. ShiftLeftI64Immediate(2) + ExactAddI64 + Load32(0) -> Load32Indexed
        mk_inst(
            2,
            SelectedInstructionKind::ShiftLeftI64Immediate { shift: 2 },
            keys.copy_i64,
            &[idx_v, sh_exact],
        ),
        mk_inst(
            3,
            SelectedInstructionKind::ExactAddI64 {
                obligation: ob,
                accepted_fact: fact,
            },
            keys.add_i64,
            &[base_v, sh_exact, exact_ptr],
        ),
        mk_inst(
            4,
            SelectedInstructionKind::Load32 { byte_offset: 0 },
            keys.load32.unwrap(),
            &[exact_ptr, loaded_exact_i32],
        ),
        // 3. ShiftLeftI64Immediate(2) + ByteViewAddress + PackedLoad32ZeroExtend(0) -> PackedLoad32ZeroExtendIndexed
        mk_inst(
            5,
            SelectedInstructionKind::ShiftLeftI64Immediate { shift: 2 },
            keys.copy_i64,
            &[idx_v, sh_f32],
        ),
        mk_inst(
            6,
            SelectedInstructionKind::ByteViewAddress,
            keys.add_i64,
            &[base_v, sh_f32, bva_f32_ptr],
        ),
        mk_inst(
            7,
            SelectedInstructionKind::PackedLoad32ZeroExtend { byte_offset: 0 },
            keys.packed_load_32_zero_extend.unwrap(),
            &[bva_f32_ptr, loaded_f32],
        ),
        // 4. ShiftLeftI64Immediate(2) + WrappingAddI64 + PackedStore32(0) -> PackedStore32Indexed
        mk_inst(
            8,
            SelectedInstructionKind::WrappingAddI64,
            keys.add_i64,
            &[base_v, sh_f32, wrap_f32_ptr],
        ),
        mk_inst(
            9,
            SelectedInstructionKind::PackedStore32 { byte_offset: 0 },
            keys.packed_store_32.unwrap(),
            &[wrap_f32_ptr, loaded_f32],
        ),
    ];

    let ret_key = keys.return_unit;
    let mut func = base_function(vec![], vregs, insts, SelectedInstructionId(10), ret_key);
    let multi = super::collect_multi_def_vregs(&func);
    let folded = super::address_mode_fold::fold_load_store_addressing_modes(
        &mut func,
        &env,
        &keys,
        gpr64,
        |v| multi.contains(&v),
    );
    assert!(folded, "expected addressing-mode folding to fire");

    let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert_eq!(
        kinds
            .iter()
            .filter(|k| matches!(k, SelectedInstructionKind::Load32Indexed))
            .count(),
        2,
        "both AddShiftedLeftI64 and ExactAddI64 slice loads must fold to Load32Indexed: {kinds:?}"
    );
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedLoad32ZeroExtendIndexed),
        "PackedLoad32ZeroExtend must fold to PackedLoad32ZeroExtendIndexed: {kinds:?}"
    );
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedStore32Indexed),
        "PackedStore32 must fold to PackedStore32Indexed: {kinds:?}"
    );
}

#[test]
fn if_convert_handles_empty_trampoline_arms_and_bool_structural_case() {
    use operation_operands::values::ValueBinding;
    use selected_instructions::compaction::prune_dead_metadata;
    use selected_instructions::{
        SelectI64Condition, SelectedBlocks, SelectedCaseDispatchSource, SelectedStructuralCaseEdge,
        SelectedSuccessor, SelectedSuccessorRole, SelectedValueBinding, SelectedValueTransport,
    };

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let gpr_row = env.constraint(keys.copy_i64).unwrap();
    let gpr_class = gpr_row.operands[0].class;
    let cmp_row = env.constraint(keys.compare_i64).unwrap();
    let sub_row = env.constraint(keys.add_i64).unwrap();
    let br_row = env.constraint(keys.conditional_branch).unwrap();
    let jump_row = env.constraint(keys.jump).unwrap();
    let ret_row = env.constraint(keys.return_i64).unwrap();
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let mk_vreg = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
        id: VirtualRegisterId(id),
        class: gpr_class,
        scalar_type: u64_ty,
        origin,
        definition_site: None,
        entry_fixed_view: None,
    };
    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   key: register_model::RegisterConstraintKey,
                   row: &RegisterInstructionConstraint,
                   ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: (ops
            .iter()
            .enumerate()
            .map(|(i, &v)| op_from(row, i, v))
            .collect::<Vec<_>>())
        .into(),
        implicit_uses: (row.implicit_uses.as_slice()).into(),
        implicit_defs: (row.implicit_defs.as_slice()).into(),
        clobbers: (row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let v_off = VirtualRegisterId(0);
    let v_rng = VirtualRegisterId(1);
    let v_sub = VirtualRegisterId(2);
    let v_join = VirtualRegisterId(3);
    let mut func = base_function(
        vec![],
        vec![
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
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(10),
                    operand: 2,
                },
            ),
            mk_vreg(
                3,
                VirtualRegisterOrigin::BlockParameter {
                    block: SelectedBlockId(4),
                    source_value: ValueId::new(10).unwrap(),
                    parameter_index: 0,
                },
            ),
        ],
        vec![],
        SelectedInstructionId(999),
        keys.return_unit,
    );

    let empty_bool_case = |tag: u64| {
        Some(SelectedStructuralCaseEdge {
            source: SelectedCaseDispatchSource::Borrowed {
                place: semantic_vocabulary::PlaceId::new(1).unwrap(),
                pointer: v_off,
                byte_size: 1,
            },
            case: semantic_vocabulary::StructuralCaseId::new(tag + 1).unwrap(),
            case_tag: tag,
            payloads: Vec::new(),
            cleanup_actions: Vec::new(),
        })
    };
    let join_binding = |arg: VirtualRegisterId| {
        vec![SelectedValueBinding {
            semantic: ValueBinding {
                argument: ValueId::new(1).unwrap(),
                parameter: ValueId::new(10).unwrap(),
                scalar_type: u64_ty,
            },
            transport: SelectedValueTransport::Registers {
                argument: arg,
                parameter: v_join,
            },
        }]
    };

    // Header(0) -> Then(1) -> Tramp(2) -> Join(4), Header(0) -> Else(3) -> Join(4),
    // with unit-payload bool `structural_case` on the branch arms.
    func.blocks = SelectedBlocks::from(vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![mk_inst(
                1,
                SelectedInstructionKind::CompareI64,
                keys.compare_i64,
                cmp_row,
                &[v_off, v_rng],
            )],
            terminator: SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                instruction: mk_inst(
                    2,
                    SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual,
                    keys.conditional_branch,
                    br_row,
                    &[],
                ),
                when_not_less: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(EdgeId::new(1).unwrap()),
                    block: SelectedBlockId(1),
                    source_target: BlockId::new(2).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: empty_bool_case(1),
                    work: Vec::new(),
                },
                when_less: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(EdgeId::new(2).unwrap()),
                    block: SelectedBlockId(3),
                    source_target: BlockId::new(4).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: empty_bool_case(0),
                    work: Vec::new(),
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![mk_inst(
                10,
                SelectedInstructionKind::WrappingSubtractI64,
                keys.add_i64,
                sub_row,
                &[v_off, v_rng, v_sub],
            )],
            terminator: SelectedTerminator::Jump {
                instruction: mk_inst(11, SelectedInstructionKind::Jump, keys.jump, jump_row, &[]),
                successor: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(EdgeId::new(3).unwrap()),
                    block: SelectedBlockId(2),
                    source_target: BlockId::new(3).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Jump {
                instruction: mk_inst(12, SelectedInstructionKind::Jump, keys.jump, jump_row, &[]),
                successor: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(EdgeId::new(4).unwrap()),
                    block: SelectedBlockId(4),
                    source_target: BlockId::new(5).unwrap(),
                    bindings: join_binding(v_sub),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Jump {
                instruction: mk_inst(20, SelectedInstructionKind::Jump, keys.jump, jump_row, &[]),
                successor: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(EdgeId::new(5).unwrap()),
                    block: SelectedBlockId(4),
                    source_target: BlockId::new(5).unwrap(),
                    bindings: join_binding(v_off),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(4),
            origin: SelectedBlockOrigin::Source(BlockId::new(5).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Return {
                instruction: mk_inst(
                    30,
                    SelectedInstructionKind::ReturnScalar,
                    keys.return_i64,
                    ret_row,
                    &[v_join],
                ),
                psi_return_edge: EdgeId::new(6).unwrap(),
            },
        },
    ]);

    let changed = super::if_convert::if_convert_diamonds(&mut func, &env, &keys, gpr_class);
    assert!(
        changed,
        "diamond with empty jump trampoline and bool structural_case must if-convert"
    );
    prune_dead_metadata(&mut func);
    crate::selected_rewrites::cfg_cleanup::merge_single_predecessor_blocks(&mut func);

    assert_eq!(func.blocks.len(), 1, "must collapse to 1 block");
    assert_eq!(
        func.blocks[0]
            .instructions
            .iter()
            .filter(|i| matches!(
                i.kind,
                SelectedInstructionKind::SelectI64 {
                    condition: SelectI64Condition::U64GreaterOrEqual
                }
            ))
            .count(),
        1,
        "must emit exactly one SelectI64(U64GreaterOrEqual)"
    );
}

#[test]
fn fold_select_flag_reuse_elides_cset_and_redundant_cmp_zero() {
    use selected_instructions::{SelectI64Condition, SelectedBlocks};

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let gpr_class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
    let cmp_row = env.constraint(keys.compare_i64).unwrap();
    let cmp0_row = env.constraint(keys.compare_i64_zero).unwrap();
    let mat_row = env.constraint(keys.materialize_boolean).unwrap();
    let sub_row = env.constraint(keys.add_i64).unwrap();
    let sel_key = keys.select_i64.unwrap();
    let sel_row = env.constraint(sel_key).unwrap();
    let ret_row = env.constraint(keys.return_i64).unwrap();
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   key: register_model::RegisterConstraintKey,
                   row: &RegisterInstructionConstraint,
                   ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: (ops
            .iter()
            .enumerate()
            .map(|(i, &v)| op_from(row, i, v))
            .collect::<Vec<_>>())
        .into(),
        implicit_uses: (row.implicit_uses.as_slice()).into(),
        implicit_defs: (row.implicit_defs.as_slice()).into(),
        clobbers: (row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let v_off = VirtualRegisterId(0);
    let v_rng = VirtualRegisterId(1);
    let v_pos = VirtualRegisterId(2);
    let v_neg = VirtualRegisterId(3);
    let v_bool = VirtualRegisterId(4);
    let v_sub = VirtualRegisterId(5);
    let v_sel1 = VirtualRegisterId(6);
    let v_sel2 = VirtualRegisterId(7);
    let v_out = VirtualRegisterId(8);

    let def_inst_for = [2u32, 3, 5, 7, 8];
    let mut func = base_function(
        vec![],
        (0..9)
            .map(|i| VirtualRegister {
                id: VirtualRegisterId(i),
                scalar_type: u64_ty,
                class: gpr_class,
                origin: if i < 4 {
                    VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(u64::from(i) + 1).unwrap(),
                        parameter_index: i as usize,
                    }
                } else {
                    VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(def_inst_for[(i - 4) as usize]),
                        operand: 0,
                    }
                },
                entry_fixed_view: None,
                definition_site: None,
            })
            .collect(),
        vec![],
        SelectedInstructionId(999),
        keys.return_unit,
    );

    // cmp off, rng
    // cset v_bool, lo
    // sub v_sub, off, rng
    // cmp v_bool, #0
    // csel v_sel1, v_off, v_sub, ne   (v_bool != 0 -> U64LessThan)
    // cmp v_bool, #0
    // csel v_sel2, v_neg, v_pos, eq   (v_bool == 0 -> U64GreaterOrEqual)
    // add v_out, v_sel1, v_sel2
    func.blocks = SelectedBlocks::from(vec![SelectedBlock {
        id: SelectedBlockId(0),
        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
        instructions: vec![
            mk_inst(
                1,
                SelectedInstructionKind::CompareI64,
                keys.compare_i64,
                cmp_row,
                &[v_off, v_rng],
            ),
            mk_inst(
                2,
                SelectedInstructionKind::MaterializeBooleanU64LessThan,
                keys.materialize_boolean,
                mat_row,
                &[v_bool],
            ),
            mk_inst(
                3,
                SelectedInstructionKind::WrappingSubtractI64,
                keys.add_i64,
                sub_row,
                &[v_off, v_rng, v_sub],
            ),
            mk_inst(
                4,
                SelectedInstructionKind::CompareI64Zero,
                keys.compare_i64_zero,
                cmp0_row,
                &[v_bool],
            ),
            mk_inst(
                5,
                SelectedInstructionKind::SelectI64 {
                    condition: SelectI64Condition::NotEqual,
                },
                sel_key,
                sel_row,
                &[v_off, v_sub, v_sel1],
            ),
            mk_inst(
                6,
                SelectedInstructionKind::CompareI64Zero,
                keys.compare_i64_zero,
                cmp0_row,
                &[v_bool],
            ),
            mk_inst(
                7,
                SelectedInstructionKind::SelectI64 {
                    condition: SelectI64Condition::Equal,
                },
                sel_key,
                sel_row,
                &[v_neg, v_pos, v_sel2],
            ),
            mk_inst(
                8,
                SelectedInstructionKind::WrappingAddI64,
                keys.add_i64,
                sub_row,
                &[v_sel1, v_sel2, v_out],
            ),
        ],
        terminator: SelectedTerminator::Return {
            instruction: mk_inst(
                9,
                SelectedInstructionKind::ReturnScalar,
                keys.return_i64,
                ret_row,
                &[v_out],
            ),
            psi_return_edge: EdgeId::new(1).unwrap(),
        },
    }]);

    let changed = super::if_convert::fold_select_flag_reuse(&mut func, &env, &keys);
    assert!(changed, "must fold cset + cmp #0 + csel flag reuse");
    let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert_eq!(
        kinds,
        vec![
            SelectedInstructionKind::CompareI64,
            SelectedInstructionKind::WrappingSubtractI64,
            SelectedInstructionKind::SelectI64 {
                condition: SelectI64Condition::U64LessThan,
            },
            SelectedInstructionKind::SelectI64 {
                condition: SelectI64Condition::U64GreaterOrEqual,
            },
            SelectedInstructionKind::WrappingAddI64,
        ],
        "must emit 1 cmp + 1 sub + 2 csel + 1 add with 0 cset and 0 redundant cmp #0"
    );
}

#[test]
fn fold_select_flag_reuse_sinks_compare_across_x86_flag_clobber_and_respects_redef() {
    use selected_instructions::{SelectI64Condition, SelectedBlocks};

    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let gpr_class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
    let cmp_imm_row = env.constraint(keys.compare_i64_immediate).unwrap();
    let cmp0_row = env.constraint(keys.compare_i64_zero).unwrap();
    let mat_row = env.constraint(keys.materialize_boolean).unwrap();
    let sub_row = env.constraint(keys.subtract_i64).unwrap();
    let sel_key = keys.select_i64.unwrap();
    let sel_row = env.constraint(sel_key).unwrap();
    let ret_row = env.constraint(keys.return_i64).unwrap();
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   key: register_model::RegisterConstraintKey,
                   row: &RegisterInstructionConstraint,
                   ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: (ops
            .iter()
            .enumerate()
            .map(|(i, &v)| op_from(row, i, v))
            .collect::<Vec<_>>())
        .into(),
        implicit_uses: (row.implicit_uses.as_slice()).into(),
        implicit_defs: (row.implicit_defs.as_slice()).into(),
        clobbers: (row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let build = |redefine_cmp_operand: bool| {
        let v0 = VirtualRegisterId(0);
        let v1 = VirtualRegisterId(1);
        let v2 = VirtualRegisterId(2);
        let v_bool = VirtualRegisterId(3);
        let v_alu = if redefine_cmp_operand {
            v0
        } else {
            VirtualRegisterId(4)
        };
        let v_out = VirtualRegisterId(5);
        let mut func = base_function(
            vec![],
            (0..6)
                .map(|i| VirtualRegister {
                    id: VirtualRegisterId(i),
                    scalar_type: u64_ty,
                    class: gpr_class,
                    origin: if i < 3 {
                        VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(u64::from(i) + 1).unwrap(),
                            parameter_index: i as usize,
                        }
                    } else {
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(i + 1),
                            operand: 0,
                        }
                    },
                    entry_fixed_view: None,
                    definition_site: None,
                })
                .collect(),
            vec![],
            SelectedInstructionId(6),
            keys.return_i64,
        );
        func.blocks = SelectedBlocks::from(vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![
                mk_inst(
                    1,
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(1),
                    },
                    keys.compare_i64_immediate,
                    cmp_imm_row,
                    &[v0],
                ),
                mk_inst(
                    2,
                    SelectedInstructionKind::MaterializeBooleanEqual,
                    keys.materialize_boolean,
                    mat_row,
                    &[v_bool],
                ),
                mk_inst(
                    3,
                    SelectedInstructionKind::WrappingSubtractI64,
                    keys.subtract_i64,
                    sub_row,
                    &[v1, v2, v_alu],
                ),
                mk_inst(
                    4,
                    SelectedInstructionKind::CompareI64Zero,
                    keys.compare_i64_zero,
                    cmp0_row,
                    &[v_bool],
                ),
                mk_inst(
                    5,
                    SelectedInstructionKind::SelectI64 {
                        condition: SelectI64Condition::Equal,
                    },
                    sel_key,
                    sel_row,
                    &[v_alu, v2, v_out],
                ),
            ],
            terminator: SelectedTerminator::Return {
                instruction: mk_inst(
                    6,
                    SelectedInstructionKind::ReturnScalar,
                    keys.return_i64,
                    ret_row,
                    &[v_out],
                ),
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        }]);
        func
    };

    // Positive: x86-64 WrappingSubtractI64 clobbers RFLAGS, but v0 is unchanged -> sink compare & drop setcc/test.
    let mut pos = build(false);
    assert!(
        super::if_convert::fold_select_flag_reuse(&mut pos, &env, &keys),
        "must sink compare across flag-clobbering ALU and eliminate MaterializeBooleanEqual + CompareI64Zero"
    );
    let kinds: Vec<_> = pos.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert_eq!(
        kinds,
        vec![
            SelectedInstructionKind::WrappingSubtractI64,
            SelectedInstructionKind::CompareI64Immediate {
                immediate: IntegerValue::Unsigned(1),
            },
            SelectedInstructionKind::SelectI64 {
                condition: SelectI64Condition::NotEqual,
            },
        ]
    );

    // Negative control: intervening ALU redefines v0 -> must NOT sink compare.
    let mut neg = build(true);
    assert!(
        !super::if_convert::fold_select_flag_reuse(&mut neg, &env, &keys),
        "must not sink compare when its operand is redefined before the select"
    );
}

#[test]
fn fold_select_flag_reuse_collapses_double_materialize_equal_to_not_equal() {
    use selected_instructions::SelectedBlocks;

    for target in [NativeTarget::linux_x64(), NativeTarget::macos_arm64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let gpr_class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
        let cmp0_row = env.constraint(keys.compare_i64_zero).unwrap();
        let mat_row = env.constraint(keys.materialize_boolean).unwrap();
        let ret_row = env.constraint(keys.return_i64).unwrap();
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let mk_inst = |id: u32,
                       kind: SelectedInstructionKind,
                       key: register_model::RegisterConstraintKey,
                       row: &RegisterInstructionConstraint,
                       ops: &[VirtualRegisterId]| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: (ops
                .iter()
                .enumerate()
                .map(|(i, &v)| op_from(row, i, v))
                .collect::<Vec<_>>())
            .into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        };

        let v0 = VirtualRegisterId(0);
        let v1 = VirtualRegisterId(1);
        let v2 = VirtualRegisterId(2);
        let mut func = base_function(
            vec![],
            (0..3)
                .map(|i| VirtualRegister {
                    id: VirtualRegisterId(i),
                    scalar_type: u64_ty,
                    class: gpr_class,
                    origin: if i == 0 {
                        VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(1).unwrap(),
                            parameter_index: 0,
                        }
                    } else {
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(i * 2),
                            operand: 0,
                        }
                    },
                    entry_fixed_view: None,
                    definition_site: None,
                })
                .collect(),
            vec![],
            SelectedInstructionId(5),
            keys.return_i64,
        );
        func.blocks = SelectedBlocks::from(vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![
                mk_inst(
                    1,
                    SelectedInstructionKind::CompareI64Zero,
                    keys.compare_i64_zero,
                    cmp0_row,
                    &[v0],
                ),
                mk_inst(
                    2,
                    SelectedInstructionKind::MaterializeBooleanEqual,
                    keys.materialize_boolean,
                    mat_row,
                    &[v1],
                ),
                mk_inst(
                    3,
                    SelectedInstructionKind::CompareI64Zero,
                    keys.compare_i64_zero,
                    cmp0_row,
                    &[v1],
                ),
                mk_inst(
                    4,
                    SelectedInstructionKind::MaterializeBooleanEqual,
                    keys.materialize_boolean,
                    mat_row,
                    &[v2],
                ),
            ],
            terminator: SelectedTerminator::Return {
                instruction: mk_inst(
                    5,
                    SelectedInstructionKind::ReturnScalar,
                    keys.return_i64,
                    ret_row,
                    &[v2],
                ),
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        }]);

        assert!(
            super::if_convert::fold_select_flag_reuse(&mut func, &env, &keys),
            "{target:?}: must collapse double MaterializeBooleanEqual to MaterializeBooleanNotEqual"
        );
        let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
        assert_eq!(
            kinds,
            vec![
                SelectedInstructionKind::CompareI64Zero,
                SelectedInstructionKind::MaterializeBooleanNotEqual,
            ],
            "{target:?}: expected CompareI64Zero + MaterializeBooleanNotEqual"
        );
    }
}

#[test]
fn fuse_compare_zero_branches_fuses_cmp_imm_zero_and_skips_nonzero_lt_and_x86() {
    use selected_instructions::{
        SelectedBlock, SelectedBlocks, SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator,
    };

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .expect("aarch64 env");
    let keys = env.selected_keys();
    let gpr = env.constraint(keys.copy_i64).unwrap().operands[0].class;
    let cmp_imm_row = env.constraint(keys.compare_i64_immediate).unwrap();
    let cmp_zero_row = env.constraint(keys.compare_i64_zero).unwrap();
    let cond_row = env.constraint(keys.conditional_branch).unwrap();
    let ret_row = env.constraint(keys.return_i64).unwrap();

    let v0 = VirtualRegisterId(0);
    let u64_ty = ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
            .unwrap(),
    );
    let make_vregs = || {
        vec![VirtualRegister {
            id: v0,
            class: gpr,
            scalar_type: u64_ty,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        }]
    };
    let make_cmp = |id: u32,
                    kind: SelectedInstructionKind,
                    key: RegisterConstraintKey,
                    row: &RegisterInstructionConstraint| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: (vec![op_from(row, 0, v0)]).into(),
        implicit_uses: (row.implicit_uses.as_slice()).into(),
        implicit_defs: (row.implicit_defs.as_slice()).into(),
        clobbers: (row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let make_term_inst = |id: u32, kind: SelectedInstructionKind| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: keys.conditional_branch,
        operands: Default::default(),
        implicit_uses: (cond_row.implicit_uses.as_slice()).into(),
        implicit_defs: (cond_row.implicit_defs.as_slice()).into(),
        clobbers: (cond_row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let make_ret_block = |block_id: u32, inst_id: u32| SelectedBlock {
        id: SelectedBlockId(block_id),
        origin: SelectedBlockOrigin::Source(BlockId::new(u64::from(block_id) + 1).unwrap()),
        instructions: Vec::new(),
        terminator: SelectedTerminator::Return {
            instruction: SelectedInstruction {
                id: SelectedInstructionId(inst_id),
                kind: SelectedInstructionKind::ReturnScalar,
                constraint: keys.return_i64,
                operands: (vec![op_from(ret_row, 0, v0)]).into(),
                implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                clobbers: (ret_row.clobbers.as_slice()).into(),
                provenance: SelectedInstructionProvenance::default(),
            },
            psi_return_edge: EdgeId::new(u64::from(block_id) + 10).unwrap(),
        },
    };
    let edge = |b: u32| SelectedSuccessor {
        block: SelectedBlockId(b),
        role: SelectedSuccessorRole::Semantic,
        source_target: BlockId::new(u64::from(b) + 1).unwrap(),
        psi_edge: Some(EdgeId::new(u64::from(b) + 1).unwrap()),
        structural_case: None,
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        work: Vec::new(),
    };

    // Case 1: CompareI64Immediate(0) + ConditionalBranch (b.ne) -> BranchIfNonZeroI64 (cbnz)
    let mut f_cbnz = base_function(
        vec![],
        make_vregs(),
        vec![],
        SelectedInstructionId(10),
        keys.return_i64,
    );
    f_cbnz.blocks = SelectedBlocks::from(vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![make_cmp(
                0,
                SelectedInstructionKind::CompareI64Immediate {
                    immediate: IntegerValue::Unsigned(0),
                },
                keys.compare_i64_immediate,
                cmp_imm_row,
            )],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: make_term_inst(1, SelectedInstructionKind::ConditionalBranchNonZero),
                when_nonzero: edge(1),
                when_zero: edge(2),
            },
        },
        make_ret_block(1, 2),
        make_ret_block(2, 3),
    ]);
    assert!(super::cleanup::fuse_compare_zero_branches(
        &mut f_cbnz,
        &env,
        &keys
    ));
    assert!(f_cbnz.blocks[0].instructions.is_empty());
    let SelectedTerminator::ConditionalBranch { instruction, .. } = &f_cbnz.blocks[0].terminator
    else {
        panic!("expected ConditionalBranch");
    };
    assert_eq!(
        instruction.kind,
        SelectedInstructionKind::BranchIfNonZeroI64
    );
    assert_eq!(instruction.operands.len(), 1);
    assert_eq!(instruction.operands[0].virtual_register, v0);

    // Case 2: CompareI64Immediate(0) + ConditionalBranchZero (b.eq) -> BranchIfZeroI64 (cbz)
    let mut f_cbz = f_cbnz.clone();
    f_cbz.blocks[0].instructions = vec![make_cmp(
        0,
        SelectedInstructionKind::CompareI64Immediate {
            immediate: IntegerValue::Signed(0),
        },
        keys.compare_i64_immediate,
        cmp_imm_row,
    )];
    f_cbz.blocks[0].terminator = SelectedTerminator::ConditionalBranchZero {
        instruction: make_term_inst(1, SelectedInstructionKind::ConditionalBranchZero),
        when_zero: edge(1),
        when_nonzero: edge(2),
    };
    assert!(super::cleanup::fuse_compare_zero_branches(
        &mut f_cbz, &env, &keys
    ));
    assert!(f_cbz.blocks[0].instructions.is_empty());
    let SelectedTerminator::ConditionalBranchZero { instruction, .. } = &f_cbz.blocks[0].terminator
    else {
        panic!("expected ConditionalBranchZero");
    };
    assert_eq!(instruction.kind, SelectedInstructionKind::BranchIfZeroI64);

    // Case 3 (negative): CompareI64Immediate(0) + ConditionalBranchI64LessThan MUST NOT fuse
    // because b.lt reads N/V flags from nzcv, which cbz/cbnz cannot represent.
    let mut f_lt = f_cbnz.clone();
    f_lt.blocks[0].instructions = vec![make_cmp(
        0,
        SelectedInstructionKind::CompareI64Immediate {
            immediate: IntegerValue::Unsigned(0),
        },
        keys.compare_i64_immediate,
        cmp_imm_row,
    )];
    f_lt.blocks[0].terminator = SelectedTerminator::ConditionalBranchI64LessThan {
        instruction: make_term_inst(1, SelectedInstructionKind::ConditionalBranchI64LessThan),
        when_less: edge(1),
        when_not_less: edge(2),
    };
    assert!(!super::cleanup::fuse_compare_zero_branches(
        &mut f_lt, &env, &keys
    ));
    assert_eq!(f_lt.blocks[0].instructions.len(), 1);

    // Case 4 (negative): CompareI64Immediate(1) MUST NOT fuse
    let mut f_imm1 = f_cbnz.clone();
    f_imm1.blocks[0].instructions = vec![make_cmp(
        0,
        SelectedInstructionKind::CompareI64Immediate {
            immediate: IntegerValue::Unsigned(1),
        },
        keys.compare_i64_immediate,
        cmp_imm_row,
    )];
    f_imm1.blocks[0].terminator = SelectedTerminator::ConditionalBranch {
        instruction: make_term_inst(1, SelectedInstructionKind::ConditionalBranchNonZero),
        when_nonzero: edge(1),
        when_zero: edge(2),
    };
    assert!(!super::cleanup::fuse_compare_zero_branches(
        &mut f_imm1,
        &env,
        &keys
    ));
    assert_eq!(f_imm1.blocks[0].instructions.len(), 1);

    // Case 5 (negative): x86-64 has branch_if_zero = None -> MUST NOT fuse
    let x86_env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .expect("x86 env");
    let mut f_x86 = f_cbnz.clone();
    f_x86.blocks[0].instructions = vec![make_cmp(
        0,
        SelectedInstructionKind::CompareI64Zero,
        keys.compare_i64_zero,
        cmp_zero_row,
    )];
    f_x86.blocks[0].terminator = SelectedTerminator::ConditionalBranch {
        instruction: make_term_inst(1, SelectedInstructionKind::ConditionalBranchNonZero),
        when_nonzero: edge(1),
        when_zero: edge(2),
    };
    assert!(!super::cleanup::fuse_compare_zero_branches(
        &mut f_x86,
        &x86_env,
        &x86_env.selected_keys()
    ));
}

#[test]
fn fold_addressing_modes_folds_x86_64_frame_forms_unless_condition_flags_live() {
    use selected_instructions::{
        FrameStorageSlotId, LocalStorageSlotId, SelectedBlocks, SelectedSuccessor,
    };
    use semantic_vocabulary::{OperationId, PlaceId};

    let env = register_environment::baseline_target_register_environment(NativeTarget::macos_x64())
        .unwrap();
    let keys = env.selected_keys();
    let gpr_class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
    let fa_key = keys.frame_address.unwrap();
    let fa_row = env.constraint(fa_key).unwrap();
    let load64_key = keys.load64.unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let store_key = keys.store.unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let cmp_row = env.constraint(keys.compare_i64_zero).unwrap();
    let br_row = env.constraint(keys.conditional_branch).unwrap();
    let ret_row = env.constraint(keys.return_i64).unwrap();
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let local_id = LocalStorageSlotId::Structural {
        operation: OperationId::new(1).unwrap(),
        place: PlaceId::new(1).unwrap(),
    };

    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   key: register_model::RegisterConstraintKey,
                   row: &RegisterInstructionConstraint,
                   ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: (ops
            .iter()
            .enumerate()
            .map(|(i, &v)| op_from(row, i, v))
            .collect::<Vec<_>>())
        .into(),
        implicit_uses: (row.implicit_uses.as_slice()).into(),
        implicit_defs: (row.implicit_defs.as_slice()).into(),
        clobbers: (row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let build_func = |flags_live_across_load: bool| -> SelectedFunction {
        let v_in = VirtualRegisterId(0);
        let v_ptr = VirtualRegisterId(1);
        let v_val = VirtualRegisterId(2);
        let mut insts = vec![
            mk_inst(
                1,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(local_id),
                    byte_offset: 0,
                },
                fa_key,
                fa_row,
                &[v_ptr],
            ),
            mk_inst(
                2,
                SelectedInstructionKind::Store {
                    byte_offset: 8,
                    byte_size: 4,
                },
                store_key,
                store_row,
                &[v_ptr, v_in],
            ),
        ];
        if flags_live_across_load {
            insts.push(mk_inst(
                3,
                SelectedInstructionKind::CompareI64Zero,
                keys.compare_i64_zero,
                cmp_row,
                &[v_in],
            ));
        }
        insts.push(mk_inst(
            4,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            load64_key,
            load64_row,
            &[v_ptr, v_val],
        ));
        let mut func = base_function(
            vec![selected_instructions::SelectedLocalStorageSlot {
                id: local_id,
                byte_size: 16,
                alignment: 8,
                reason: selected_instructions::StackSlotReason::for_test_slot(local_id),
            }],
            vec![
                VirtualRegister {
                    id: v_in,
                    scalar_type: u64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                    entry_fixed_view: None,
                    definition_site: None,
                },
                VirtualRegister {
                    id: v_ptr,
                    scalar_type: u64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(1),
                        operand: 0,
                    },
                    entry_fixed_view: None,
                    definition_site: None,
                },
                VirtualRegister {
                    id: v_val,
                    scalar_type: u64_ty,
                    class: gpr_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(4),
                        operand: 1,
                    },
                    entry_fixed_view: None,
                    definition_site: None,
                },
            ],
            vec![],
            SelectedInstructionId(99),
            keys.return_i64,
        );
        let succ = |blk: u32, src: u64, edge: u64| SelectedSuccessor {
            block: SelectedBlockId(blk),
            role: SelectedSuccessorRole::Semantic,
            source_target: BlockId::new(src).unwrap(),
            psi_edge: Some(EdgeId::new(edge).unwrap()),
            structural_case: None,
            bindings: vec![],
            structural_bindings: vec![],
            work: vec![],
        };
        let terminator = if flags_live_across_load {
            SelectedTerminator::ConditionalBranch {
                instruction: mk_inst(
                    5,
                    SelectedInstructionKind::ConditionalBranchNonZero,
                    keys.conditional_branch,
                    br_row,
                    &[],
                ),
                when_nonzero: succ(1, 2, 1),
                when_zero: succ(1, 2, 2),
            }
        } else {
            SelectedTerminator::Return {
                instruction: mk_inst(
                    5,
                    SelectedInstructionKind::ReturnScalar,
                    keys.return_i64,
                    ret_row,
                    &[v_val],
                ),
                psi_return_edge: EdgeId::new(1).unwrap(),
            }
        };
        let mut blocks = vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: insts,
            terminator,
        }];
        if flags_live_across_load {
            blocks.push(SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: vec![],
                terminator: SelectedTerminator::Return {
                    instruction: mk_inst(
                        6,
                        SelectedInstructionKind::ReturnScalar,
                        keys.return_i64,
                        ret_row,
                        &[v_val],
                    ),
                    psi_return_edge: EdgeId::new(3).unwrap(),
                },
            });
        }
        func.blocks = SelectedBlocks::from(blocks);
        func
    };

    let empty_multi_def: std::collections::HashSet<VirtualRegisterId> =
        std::collections::HashSet::new();

    // Positive: dead condition_flags allows folding both Store(4) -> Store32Frame and Load64 -> Load64Frame.
    let mut dead_flags = build_func(false);
    assert!(super::address_mode_fold::fold_load_store_addressing_modes(
        &mut dead_flags,
        &env,
        &keys,
        gpr_class,
        |v| empty_multi_def.contains(&v),
    ));
    let kinds: Vec<_> = dead_flags.blocks[0]
        .instructions
        .iter()
        .map(|i| i.kind)
        .collect();
    assert_eq!(
        kinds,
        vec![
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(local_id),
                byte_offset: 0,
            },
            SelectedInstructionKind::Store32Frame {
                slot: FrameStorageSlotId::Local(local_id),
                byte_offset: 8,
            },
            SelectedInstructionKind::Load64Frame {
                slot: FrameStorageSlotId::Local(local_id),
                byte_offset: 0,
            },
        ]
    );

    // Negative twin: live condition_flags between CompareI64Zero and ConditionalBranchNonZero
    // blocks folding Load64 -> Load64Frame while still allowing Store32Frame before CompareI64Zero.
    let mut live_flags = build_func(true);
    assert!(super::address_mode_fold::fold_load_store_addressing_modes(
        &mut live_flags,
        &env,
        &keys,
        gpr_class,
        |v| empty_multi_def.contains(&v),
    ));
    let kinds: Vec<_> = live_flags.blocks[0]
        .instructions
        .iter()
        .map(|i| i.kind)
        .collect();
    assert_eq!(
        kinds,
        vec![
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(local_id),
                byte_offset: 0,
            },
            SelectedInstructionKind::Store32Frame {
                slot: FrameStorageSlotId::Local(local_id),
                byte_offset: 8,
            },
            SelectedInstructionKind::CompareI64Zero,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
        ]
    );
}

#[test]
fn if_convert_diamonds_rehomes_origin_of_elided_shared_mdef_copy_before_compaction() {
    use selected_instructions::compaction::{prune_dead_metadata, renumber_function};
    use selected_instructions::{SelectI64Condition, SelectedBlocks, SelectedSuccessor};

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let gpr_class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
    let cmp_row = env.constraint(keys.compare_i64).unwrap();
    let copy_row = env.constraint(keys.copy_i64).unwrap();
    let br_row = env.constraint(keys.conditional_branch).unwrap();
    let jump_row = env.constraint(keys.jump).unwrap();
    let ret_row = env.constraint(keys.return_i64).unwrap();
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   key: register_model::RegisterConstraintKey,
                   row: &RegisterInstructionConstraint,
                   ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: (ops
            .iter()
            .enumerate()
            .map(|(i, &v)| op_from(row, i, v))
            .collect::<Vec<_>>())
        .into(),
        implicit_uses: (row.implicit_uses.as_slice()).into(),
        implicit_defs: (row.implicit_defs.as_slice()).into(),
        clobbers: (row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };

    // v_shared is defined by CopyI64(id=10) in then_block and CopyI64(id=20) in else_block,
    // and its VirtualRegisterOrigin points to CopyI64(id=10). Both copies are elided by
    // lower_arm_shared_defs; if_convert_diamonds must rehome v_shared's origin to the new
    // SelectI64 instruction so prune_dead_metadata + renumber_function succeed without panicking.
    let v_a = VirtualRegisterId(0);
    let v_b = VirtualRegisterId(1);
    let v_shared = VirtualRegisterId(2);
    let mut func = base_function(
        vec![],
        vec![],
        vec![],
        SelectedInstructionId(999),
        keys.return_unit,
    );
    func.virtual_registers = vec![
        VirtualRegister {
            id: v_a,
            scalar_type: u64_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            entry_fixed_view: None,
            definition_site: None,
        },
        VirtualRegister {
            id: v_b,
            scalar_type: u64_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(2).unwrap(),
                parameter_index: 1,
            },
            entry_fixed_view: None,
            definition_site: None,
        },
        VirtualRegister {
            id: v_shared,
            scalar_type: u64_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(10),
                source_value: ValueId::new(3).unwrap(),
            },
            entry_fixed_view: None,
            definition_site: None,
        },
    ];
    func.blocks = SelectedBlocks::from(vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![mk_inst(
                0,
                SelectedInstructionKind::CompareI64,
                keys.compare_i64,
                cmp_row,
                &[v_a, v_b],
            )],
            terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                instruction: mk_inst(
                    1,
                    SelectedInstructionKind::ConditionalBranchU64LessThan,
                    keys.conditional_branch,
                    br_row,
                    &[],
                ),
                when_less: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(EdgeId::new(1).unwrap()),
                    block: SelectedBlockId(1),
                    source_target: BlockId::new(2).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
                when_not_less: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(EdgeId::new(2).unwrap()),
                    block: SelectedBlockId(2),
                    source_target: BlockId::new(3).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![mk_inst(
                10,
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                copy_row,
                &[v_a, v_shared],
            )],
            terminator: SelectedTerminator::Jump {
                instruction: mk_inst(11, SelectedInstructionKind::Jump, keys.jump, jump_row, &[]),
                successor: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(EdgeId::new(3).unwrap()),
                    block: SelectedBlockId(3),
                    source_target: BlockId::new(4).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: vec![mk_inst(
                20,
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                copy_row,
                &[v_b, v_shared],
            )],
            terminator: SelectedTerminator::Jump {
                instruction: mk_inst(21, SelectedInstructionKind::Jump, keys.jump, jump_row, &[]),
                successor: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(EdgeId::new(4).unwrap()),
                    block: SelectedBlockId(3),
                    source_target: BlockId::new(4).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Return {
                instruction: mk_inst(
                    30,
                    SelectedInstructionKind::ReturnScalar,
                    keys.return_i64,
                    ret_row,
                    &[v_shared],
                ),
                psi_return_edge: EdgeId::new(5).unwrap(),
            },
        },
    ]);

    assert!(super::if_convert::if_convert_diamonds(
        &mut func, &env, &keys, gpr_class
    ));
    prune_dead_metadata(&mut func);
    renumber_function(&mut func);

    assert!(
        func.blocks[0].instructions.iter().any(|i| matches!(
            i.kind,
            SelectedInstructionKind::SelectI64 {
                condition: SelectI64Condition::U64LessThan
            }
        )),
        "must emit SelectI64(U64LessThan) defining v_shared"
    );
}

#[test]
fn if_convert_diamonds_preserves_semantic_role_and_edge_arg_origin_for_multi_pred_join() {
    use operation_evidence::provenance::ValueDefinitionSite;
    use operation_operands::values::ValueBinding;
    use selected_instructions::compaction::{prune_dead_metadata, renumber_function};
    use selected_instructions::{SelectedBlocks, SelectedSuccessor, SelectedValueBinding};

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let gpr_class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
    let cmp_row = env.constraint(keys.compare_i64).unwrap();
    let br_row = env.constraint(keys.conditional_branch).unwrap();
    let jump_row = env.constraint(keys.jump).unwrap();
    let ret_row = env.constraint(keys.return_i64).unwrap();
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   key: register_model::RegisterConstraintKey,
                   row: &RegisterInstructionConstraint,
                   ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: (ops
            .iter()
            .enumerate()
            .map(|(i, &v)| op_from(row, i, v))
            .collect::<Vec<_>>())
        .into(),
        implicit_uses: (row.implicit_uses.as_slice()).into(),
        implicit_defs: (row.implicit_defs.as_slice()).into(),
        clobbers: (row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };

    // Block 0 (entry) branches to Block 1 (header) or Block 4 (join) so Block 4 has 3
    // incoming edges (pred_counts[join] == 3 > 2). Block 1 branches to EdgeTransfer Block 2
    // (EdgeTransferContinuation -> Block 4 with arg v_a) or Block 3 (-> Block 4 with arg v_b).
    let v_a = VirtualRegisterId(0);
    let v_b = VirtualRegisterId(1);
    let v_join = VirtualRegisterId(2);
    let sv_a = ValueId::new(1).unwrap();
    let sv_b = ValueId::new(2).unwrap();
    let sv_join = ValueId::new(3).unwrap();
    let join_source_block = BlockId::new(5).unwrap();

    let mk_binding = |arg_v: VirtualRegisterId, arg_sv: ValueId| SelectedValueBinding {
        semantic: ValueBinding {
            parameter: sv_join,
            argument: arg_sv,
            scalar_type: u64_ty,
        },
        transport: SelectedValueTransport::Registers {
            argument: arg_v,
            parameter: v_join,
        },
    };

    let mut func = base_function(
        vec![],
        vec![],
        vec![],
        SelectedInstructionId(999),
        keys.return_unit,
    );
    func.virtual_registers = vec![
        VirtualRegister {
            id: v_a,
            scalar_type: u64_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: sv_a,
                parameter_index: 0,
            },
            entry_fixed_view: None,
            definition_site: None,
        },
        VirtualRegister {
            id: v_b,
            scalar_type: u64_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: sv_b,
                parameter_index: 1,
            },
            entry_fixed_view: None,
            definition_site: None,
        },
        VirtualRegister {
            id: v_join,
            scalar_type: u64_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::BlockParameter {
                source_value: sv_join,
                block: SelectedBlockId(4),
                parameter_index: 0,
            },
            entry_fixed_view: None,
            definition_site: Some(ValueDefinitionSite::BlockParameter {
                block: join_source_block,
                position: 0,
            }),
        },
    ];
    func.blocks = SelectedBlocks::from(vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![mk_inst(
                0,
                SelectedInstructionKind::CompareI64,
                keys.compare_i64,
                cmp_row,
                &[v_a, v_b],
            )],
            terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                instruction: mk_inst(
                    1,
                    SelectedInstructionKind::ConditionalBranchU64LessThan,
                    keys.conditional_branch,
                    br_row,
                    &[],
                ),
                when_less: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(EdgeId::new(1).unwrap()),
                    block: SelectedBlockId(1),
                    source_target: BlockId::new(2).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
                when_not_less: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(EdgeId::new(2).unwrap()),
                    block: SelectedBlockId(4),
                    source_target: join_source_block,
                    bindings: vec![mk_binding(v_a, sv_a)],
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![mk_inst(
                10,
                SelectedInstructionKind::CompareI64,
                keys.compare_i64,
                cmp_row,
                &[v_b, v_a],
            )],
            terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                instruction: mk_inst(
                    11,
                    SelectedInstructionKind::ConditionalBranchU64LessThan,
                    keys.conditional_branch,
                    br_row,
                    &[],
                ),
                when_less: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(EdgeId::new(3).unwrap()),
                    block: SelectedBlockId(2),
                    source_target: join_source_block,
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
                when_not_less: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(EdgeId::new(4).unwrap()),
                    block: SelectedBlockId(3),
                    source_target: BlockId::new(4).unwrap(),
                    bindings: Vec::new(),
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::EdgeTransfer {
                edge: EdgeId::new(3).unwrap(),
                target: join_source_block,
            },
            instructions: Vec::new(),
            terminator: SelectedTerminator::Jump {
                instruction: mk_inst(20, SelectedInstructionKind::Jump, keys.jump, jump_row, &[]),
                successor: SelectedSuccessor {
                    role: SelectedSuccessorRole::EdgeTransferContinuation,
                    psi_edge: Some(EdgeId::new(3).unwrap()),
                    block: SelectedBlockId(4),
                    source_target: join_source_block,
                    bindings: vec![mk_binding(v_a, sv_a)],
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Jump {
                instruction: mk_inst(30, SelectedInstructionKind::Jump, keys.jump, jump_row, &[]),
                successor: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(EdgeId::new(5).unwrap()),
                    block: SelectedBlockId(4),
                    source_target: join_source_block,
                    bindings: vec![mk_binding(v_b, sv_b)],
                    structural_bindings: Vec::new(),
                    structural_case: None,
                    work: Vec::new(),
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(4),
            origin: SelectedBlockOrigin::Source(join_source_block),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Return {
                instruction: mk_inst(
                    40,
                    SelectedInstructionKind::ReturnScalar,
                    keys.return_i64,
                    ret_row,
                    &[v_join],
                ),
                psi_return_edge: EdgeId::new(6).unwrap(),
            },
        },
    ]);

    assert!(super::if_convert::if_convert_diamonds(
        &mut func, &env, &keys, gpr_class
    ));
    prune_dead_metadata(&mut func);
    renumber_function(&mut func);

    let SelectedTerminator::Jump { successor, .. } = &func.blocks[1].terminator else {
        panic!("header must become Jump after if-conversion");
    };
    assert_eq!(
        successor.role,
        SelectedSuccessorRole::Semantic,
        "header Jump must use Semantic role, not EdgeTransferContinuation"
    );
    let SelectedValueTransport::Registers { argument, .. } = successor.bindings[0].transport else {
        panic!("multi-pred join binding must remain Registers");
    };
    let arg_reg = func
        .virtual_registers
        .iter()
        .find(|r| r.id == argument)
        .expect("select argument register must exist");
    assert!(
        matches!(
            arg_reg.origin,
            VirtualRegisterOrigin::InstructionResult { source_value, .. }
                if source_value == successor.bindings[0].semantic.argument
        ),
        "SelectI64 binding argument must carry InstructionResult matching semantic.argument, got {:?}",
        arg_reg.origin
    );
}

#[test]
fn address_mode_fold_preserves_structural_observation_loads() {
    use selected_instructions::{FrameStorageSlotId, SelectedBlocks, SelectedLocalStorageSlot};
    use semantic_vocabulary::PlaceId;

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let gpr_class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
    let fa_key = keys.frame_address.unwrap();
    let fa_row = env.constraint(fa_key).unwrap();
    let load32_key = keys.load32.unwrap();
    let load32_row = env.constraint(load32_key).unwrap();
    let ret_row = env.constraint(keys.return_i64).unwrap();
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let i32_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap());

    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   key: register_model::RegisterConstraintKey,
                   row: &RegisterInstructionConstraint,
                   ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: (ops
            .iter()
            .enumerate()
            .map(|(i, &v)| op_from(row, i, v))
            .collect::<Vec<_>>())
        .into(),
        implicit_uses: (row.implicit_uses.as_slice()).into(),
        implicit_defs: (row.implicit_defs.as_slice()).into(),
        clobbers: (row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let slot_id = LocalStorageSlotId::Structural {
        operation: semantic_vocabulary::OperationId::new(1).unwrap(),
        place: PlaceId::new(1).unwrap(),
    };
    let v_addr = VirtualRegisterId(0);
    let v_obs = VirtualRegisterId(1);
    let mut func = base_function(
        vec![],
        vec![],
        vec![],
        SelectedInstructionId(999),
        keys.return_unit,
    );
    func.local_storage_slots = vec![SelectedLocalStorageSlot {
        id: slot_id,
        byte_size: 16,
        alignment: 8,
        reason: selected_instructions::StackSlotReason::for_test_slot(slot_id),
    }];
    func.virtual_registers = vec![
        VirtualRegister {
            id: v_addr,
            scalar_type: u64_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(0),
                operand: 0,
            },
            entry_fixed_view: None,
            definition_site: None,
        },
        VirtualRegister {
            id: v_obs,
            scalar_type: i32_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::StructuralObservation {
                instruction: SelectedInstructionId(1),
                place: PlaceId::new(1).unwrap(),
                byte_offset: 0,
            },
            entry_fixed_view: None,
            definition_site: None,
        },
    ];
    func.blocks = SelectedBlocks::from(vec![SelectedBlock {
        id: SelectedBlockId(0),
        origin: SelectedBlockOrigin::EdgeTransfer {
            edge: EdgeId::new(1).unwrap(),
            target: BlockId::new(2).unwrap(),
        },
        instructions: vec![
            mk_inst(
                0,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_id),
                    byte_offset: 0,
                },
                fa_key,
                fa_row,
                &[v_addr],
            ),
            mk_inst(
                1,
                SelectedInstructionKind::Load32 { byte_offset: 0 },
                load32_key,
                load32_row,
                &[v_addr, v_obs],
            ),
        ],
        terminator: SelectedTerminator::Return {
            instruction: mk_inst(
                2,
                SelectedInstructionKind::ReturnScalar,
                keys.return_i64,
                ret_row,
                &[v_obs],
            ),
            psi_return_edge: EdgeId::new(2).unwrap(),
        },
    }]);

    let changed = super::address_mode_fold::fold_load_store_addressing_modes(
        &mut func,
        &env,
        &keys,
        gpr_class,
        |_| false,
    );
    assert!(
        !changed,
        "StructuralObservation Load32 must not be folded into Load32Frame"
    );
    assert_eq!(
        func.blocks[0].instructions[1].kind,
        SelectedInstructionKind::Load32 { byte_offset: 0 }
    );
}

#[test]
fn if_convert_diamonds_handles_branch_if_zero_and_operation_join() {
    use selected_instructions::{SelectI64Condition, SelectedSuccessor};
    use semantic_vocabulary::OperationId;

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .expect("arm64 env");
    let keys = env.selected_keys();
    let copy_row = env.constraint(keys.copy_i64).unwrap();
    let mat_row = env.constraint(keys.materialize_i64).unwrap();
    let jump_row = env.constraint(keys.jump).unwrap();
    let ret_row = env.constraint(keys.return_i64).unwrap();
    let cbz_key = keys.branch_if_zero.expect("arm64 branch_if_zero");
    let cbz_row = env.constraint(cbz_key).unwrap();
    let cmp_row = env.constraint(keys.compare_i64).unwrap();
    let cset_row = env.constraint(keys.materialize_boolean).unwrap();
    let gpr_class = copy_row.operands[0].class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   key: RegisterConstraintKey,
                   row: &RegisterInstructionConstraint,
                   regs: &[VirtualRegisterId]| {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: (regs
                .iter()
                .enumerate()
                .map(|(i, &vr)| SelectedOperand {
                    operand: i as u16,
                    virtual_register: vr,
                    access: row.operands[i].access,
                    class: row.operands[i].class,
                    fixed_view: row.operands[i].fixed_view,
                    tied_to: row.operands[i].tied_to,
                    early_clobber: false,
                })
                .collect::<Vec<_>>())
            .into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        }
    };

    // Sub-case A: BranchIfNonZeroI64 (cbnz) diamond reconverging at an Operation join block.
    let v_cond = VirtualRegisterId(0);
    let v_out = VirtualRegisterId(1);
    let src_block = BlockId::new(1).unwrap();
    let op_id = OperationId::new(1).unwrap();
    let op_prov = SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            operations: vec![op_id],
            ..Default::default()
        },
    );
    let op_edge = |target_block: u32| SelectedSuccessor {
        role: SelectedSuccessorRole::OperationContinuation { operation: op_id },
        psi_edge: None,
        block: SelectedBlockId(target_block),
        source_target: src_block,
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        structural_case: None,
        work: Vec::new(),
    };

    let mut branch_inst = mk_inst(
        0,
        SelectedInstructionKind::BranchIfNonZeroI64,
        cbz_key,
        cbz_row,
        &[v_cond],
    );
    branch_inst.provenance = op_prov.clone();
    let mut then_jump = mk_inst(2, SelectedInstructionKind::Jump, keys.jump, jump_row, &[]);
    then_jump.provenance = op_prov.clone();
    let mut else_jump = mk_inst(4, SelectedInstructionKind::Jump, keys.jump, jump_row, &[]);
    else_jump.provenance = op_prov.clone();

    let mut func = base_function(
        vec![],
        vec![
            VirtualRegister {
                id: v_cond,
                scalar_type: u64_ty,
                class: gpr_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    parameter_index: 0,
                    source_value: ValueId::new(1).unwrap(),
                },
                entry_fixed_view: None,
                definition_site: None,
            },
            VirtualRegister {
                id: v_out,
                scalar_type: u64_ty,
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(1),
                    operand: 0,
                },
                entry_fixed_view: None,
                definition_site: None,
            },
        ],
        vec![],
        SelectedInstructionId(99),
        keys.return_i64,
    );
    func.blocks = SelectedBlocks::from(vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(src_block),
            instructions: Vec::new(),
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: branch_inst,
                when_nonzero: op_edge(1),
                when_zero: op_edge(2),
            },
        },
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Operation {
                source: src_block,
                operation: op_id,
            },
            instructions: vec![mk_inst(
                1,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(10),
                },
                keys.materialize_i64,
                mat_row,
                &[v_out],
            )],
            terminator: SelectedTerminator::Jump {
                instruction: then_jump,
                successor: op_edge(3),
            },
        },
        SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Operation {
                source: src_block,
                operation: op_id,
            },
            instructions: vec![mk_inst(
                3,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(20),
                },
                keys.materialize_i64,
                mat_row,
                &[v_out],
            )],
            terminator: SelectedTerminator::Jump {
                instruction: else_jump,
                successor: op_edge(3),
            },
        },
        SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Operation {
                source: src_block,
                operation: op_id,
            },
            instructions: Vec::new(),
            terminator: SelectedTerminator::Return {
                instruction: mk_inst(
                    5,
                    SelectedInstructionKind::ReturnScalar,
                    keys.return_i64,
                    ret_row,
                    &[v_out],
                ),
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        },
    ]);

    assert!(
        super::if_convert::if_convert_diamonds(&mut func, &env, &keys, gpr_class),
        "BranchIfNonZeroI64 diamond with Operation join must if-convert to SelectI64"
    );
    selected_instructions::compaction::prune_dead_metadata(&mut func);
    selected_instructions::compaction::renumber_function(&mut func);

    let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert!(
        kinds.contains(&SelectedInstructionKind::CompareI64Zero),
        "expected CompareI64Zero before SelectI64, got {kinds:?}"
    );
    assert!(
        kinds.contains(&SelectedInstructionKind::SelectI64 {
            condition: SelectI64Condition::NotEqual
        }),
        "expected SelectI64(NotEqual), got {kinds:?}"
    );
    let SelectedTerminator::Jump { successor, .. } = &func.blocks[0].terminator else {
        panic!("expected Jump terminator after if-conversion");
    };
    assert_eq!(
        successor.role,
        SelectedSuccessorRole::OperationContinuation { operation: op_id }
    );
    assert_eq!(successor.psi_edge, None);

    // Sub-case B: fold_boolean_branches folds [CompareI64, MaterializeBooleanI64LessThan] +
    // BranchIfNonZeroI64 into CompareI64 + ConditionalBranchI64LessThan.
    let v_a = VirtualRegisterId(0);
    let v_b = VirtualRegisterId(1);
    let v_flag = VirtualRegisterId(2);
    let sem_edge = |target: u32| SelectedSuccessor {
        role: SelectedSuccessorRole::Semantic,
        psi_edge: Some(EdgeId::new(u64::from(target) + 1).unwrap()),
        block: SelectedBlockId(target),
        source_target: BlockId::new(u64::from(target) + 1).unwrap(),
        bindings: Vec::new(),
        structural_bindings: Vec::new(),
        structural_case: None,
        work: Vec::new(),
    };
    let mut f_fold = base_function(
        vec![],
        vec![
            VirtualRegister {
                id: v_a,
                scalar_type: u64_ty,
                class: gpr_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    parameter_index: 0,
                    source_value: ValueId::new(1).unwrap(),
                },
                entry_fixed_view: None,
                definition_site: None,
            },
            VirtualRegister {
                id: v_b,
                scalar_type: u64_ty,
                class: gpr_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    parameter_index: 1,
                    source_value: ValueId::new(2).unwrap(),
                },
                entry_fixed_view: None,
                definition_site: None,
            },
            VirtualRegister {
                id: v_flag,
                scalar_type: u64_ty,
                class: gpr_class,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(1),
                    operand: 0,
                },
                entry_fixed_view: None,
                definition_site: None,
            },
        ],
        vec![],
        SelectedInstructionId(99),
        keys.return_i64,
    );
    f_fold.blocks = SelectedBlocks::from(vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![
                mk_inst(
                    0,
                    SelectedInstructionKind::CompareI64,
                    keys.compare_i64,
                    cmp_row,
                    &[v_a, v_b],
                ),
                mk_inst(
                    1,
                    SelectedInstructionKind::MaterializeBooleanI64LessThan,
                    keys.materialize_boolean,
                    cset_row,
                    &[v_flag],
                ),
            ],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: mk_inst(
                    2,
                    SelectedInstructionKind::BranchIfNonZeroI64,
                    cbz_key,
                    cbz_row,
                    &[v_flag],
                ),
                when_nonzero: sem_edge(1),
                when_zero: sem_edge(2),
            },
        },
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Return {
                instruction: mk_inst(
                    3,
                    SelectedInstructionKind::ReturnScalar,
                    keys.return_i64,
                    ret_row,
                    &[v_a],
                ),
                psi_return_edge: EdgeId::new(10).unwrap(),
            },
        },
        SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Return {
                instruction: mk_inst(
                    4,
                    SelectedInstructionKind::ReturnScalar,
                    keys.return_i64,
                    ret_row,
                    &[v_b],
                ),
                psi_return_edge: EdgeId::new(11).unwrap(),
            },
        },
    ]);
    assert!(
        super::cleanup::fold_boolean_branches(&mut f_fold, &env, |_| false),
        "fold_boolean_branches must fold CompareI64 + MaterializeBooleanI64LessThan + BranchIfNonZeroI64"
    );
    assert_eq!(f_fold.blocks[0].instructions.len(), 1);
    assert_eq!(
        f_fold.blocks[0].instructions[0].kind,
        SelectedInstructionKind::CompareI64
    );
    let SelectedTerminator::ConditionalBranchI64LessThan { instruction, .. } =
        &f_fold.blocks[0].terminator
    else {
        panic!("expected ConditionalBranchI64LessThan");
    };
    assert_eq!(instruction.constraint, keys.conditional_branch);
    assert!(instruction.operands.is_empty());
}

fn common_base_fixture(
    accesses: &[(u32, SelectedInstructionKind)],
    return_first_index: bool,
) -> (SelectedFunction, bool) {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .expect("arm64 env");
    let keys = env.selected_keys();
    let gpr_class = env.constraint(keys.add_i64).unwrap().operands[0].class;
    let inst = |id, kind, key, regs: &[u32]| {
        let row = env.constraint(key).unwrap();
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: (regs
                .iter()
                .enumerate()
                .map(|(i, &reg)| op_from(row, i, VirtualRegisterId(reg)))
                .collect::<Vec<_>>())
            .into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        }
    };
    let mut instructions = Vec::new();
    let mut vregs: Vec<_> = (0..2)
        .map(|id| VirtualRegister {
            id: VirtualRegisterId(id),
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(u64::from(id) + 1).unwrap(),
                parameter_index: id as usize,
            },
            definition_site: None,
            entry_fixed_view: None,
        })
        .collect();
    for (i, &(offset, kind)) in accesses.iter().enumerate() {
        let id = 2 * i as u32;
        let index = 2 + id;
        let (add, add_key) = if offset <= 4095 {
            (
                SelectedInstructionKind::ExactAddI64Immediate {
                    immediate: IntegerValue::Unsigned(u128::from(offset)),
                    obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
                    accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes(
                        [0; 32],
                    ),
                },
                keys.add_i64_immediate,
            )
        } else {
            (
                SelectedInstructionKind::AddressOffset {
                    byte_offset: offset,
                },
                keys.address_offset.unwrap(),
            )
        };
        instructions.push(inst(id, add, add_key, &[1, index]));
        vregs.push(make_vreg(
            VirtualRegisterId(index),
            gpr_class,
            SelectedInstructionId(id),
            1,
        ));
        #[allow(clippy::wildcard_enum_match_arm)] // The fixture takes only scalar indexed accesses.
        let (key, value) = match kind {
            SelectedInstructionKind::Load8Indexed => (keys.load8_indexed.unwrap(), index + 1),
            SelectedInstructionKind::Load16Indexed => {
                (keys.scaled_indexed_load.unwrap(), index + 1)
            }
            SelectedInstructionKind::LoadIndexed { .. } => (keys.load_indexed.unwrap(), index + 1),
            SelectedInstructionKind::StoreIndexed { .. } => (keys.store_indexed.unwrap(), 1),
            _ => unreachable!("expected an indexed scalar access"),
        };
        let access = inst(id + 1, kind, key, &[0, index, value]);
        if access.operands[2].access == RegisterOperandAccess::Def {
            vregs.push(make_vreg(VirtualRegisterId(value), gpr_class, access.id, 2));
        }
        instructions.push(access);
    }
    let term_id = SelectedInstructionId(instructions.len() as u32);
    let mut function = base_function(vec![], vregs, instructions, term_id, keys.return_unit);
    if return_first_index {
        function.blocks[0].terminator = SelectedTerminator::Return {
            instruction: inst(
                term_id.0,
                SelectedInstructionKind::ReturnScalar,
                keys.return_i64,
                &[2],
            ),
            psi_return_edge: EdgeId::new(1).unwrap(),
        };
    }
    let changed = super::address_mode_fold::fold_load_store_addressing_modes(
        &mut function,
        &env,
        &keys,
        gpr_class,
        |_| false,
    );
    super::run_baseline_dce(&mut function);
    (function, changed)
}

#[test]
fn aarch64_common_base_folds_five_byte_loads() {
    let offsets = [1, 12, 13, 2, 24];
    let accesses = offsets.map(|offset| (offset, SelectedInstructionKind::Load8Indexed));
    let (function, changed) = common_base_fixture(&accesses, false);
    assert!(changed);
    let [add, loads @ ..] = function.blocks[0].instructions.as_slice() else {
        panic!("expected one shared ADD followed by the loads");
    };
    assert_eq!(add.kind, SelectedInstructionKind::WrappingAddI64);
    assert_eq!(add.operands[0].virtual_register, VirtualRegisterId(0));
    assert_eq!(add.operands[1].virtual_register, VirtualRegisterId(1));
    assert_eq!(loads.len(), offsets.len());
    for (load, byte_offset) in loads.iter().zip(offsets) {
        assert_eq!(load.kind, SelectedInstructionKind::Load8 { byte_offset });
        assert_eq!(
            load.operands[0].virtual_register,
            add.operands[2].virtual_register
        );
    }
}

#[test]
fn aarch64_common_base_checks_scaled_offset_range_and_alignment() {
    use SelectedInstructionKind as Kind;
    let unscaled_load = Kind::LoadIndexed {
        byte_size: 2,
        scale: 1,
        byte_offset: 0,
        signed: false,
    };
    let scaled_store = Kind::StoreIndexed {
        byte_size: 2,
        scale: 2,
        byte_offset: 0,
    };
    let accesses = [
        (1, Kind::Load16Indexed),
        (4095, scaled_store),
        (4096, Kind::Load16Indexed),
        (2, unscaled_load),
        (4, unscaled_load),
        (3, unscaled_load),
    ];
    let (function, changed) = common_base_fixture(&accesses, false);
    assert!(changed);
    let kinds: Vec<_> = function.blocks[0]
        .instructions
        .iter()
        .map(|inst| inst.kind)
        .collect();
    assert!(kinds.contains(&Kind::AddShiftedLeftI64 { shift: 1 }));
    let memory: Vec<_> = function.blocks[0]
        .instructions
        .iter()
        .filter(|inst| inst.id.0 < 2 * accesses.len() as u32 && inst.id.0 % 2 == 1)
        .map(|inst| inst.kind)
        .collect();
    assert_eq!(
        memory,
        [
            Kind::Load16 { byte_offset: 2 },
            Kind::Store {
                byte_size: 2,
                byte_offset: 8190
            },
            Kind::Load16Indexed,
            Kind::Load16 { byte_offset: 2 },
            Kind::Load16 { byte_offset: 4 },
            unscaled_load,
        ]
    );
}

#[test]
fn aarch64_common_base_preserves_index_add_used_by_return() {
    let accesses = [1, 12].map(|offset| (offset, SelectedInstructionKind::Load8Indexed));
    let (function, changed) = common_base_fixture(&accesses, true);
    assert!(changed);
    let [original_add, shared_add, first, second] = function.blocks[0].instructions.as_slice()
    else {
        panic!("expected the live index add, shared add, and folded loads");
    };
    assert!(matches!(
        original_add.kind,
        SelectedInstructionKind::ExactAddI64Immediate {
            immediate: IntegerValue::Unsigned(1),
            ..
        }
    ));
    assert_eq!(shared_add.kind, SelectedInstructionKind::WrappingAddI64);
    assert_eq!(
        first.kind,
        SelectedInstructionKind::Load8 { byte_offset: 1 }
    );
    assert_eq!(
        second.kind,
        SelectedInstructionKind::Load8 { byte_offset: 12 }
    );
    assert_eq!(
        terminator_instruction(&function.blocks[0].terminator).operands[0].virtual_register,
        original_add.operands[1].virtual_register,
    );
}

#[test]
fn address_mode_fold_aarch64_indexed_stores_unscaled_loads_and_shifted_alu() {
    use selected_instructions::{ShiftDirection, ShiftedAluOp};

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .expect("arm64 env");
    let keys = env.selected_keys();
    let add_row = env.constraint(keys.add_i64).unwrap();
    let store_key = keys.store.unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let load64_key = keys.load64.unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let ret_row = env.constraint(keys.return_i64).unwrap();
    let gpr_class = add_row.operands[0].class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   key: register_model::RegisterConstraintKey,
                   row: &RegisterInstructionConstraint,
                   regs: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: (regs
            .iter()
            .enumerate()
            .map(|(i, &vr)| op_from(row, i, vr))
            .collect::<Vec<_>>())
        .into(),
        implicit_uses: (row.implicit_uses.as_slice()).into(),
        implicit_defs: (row.implicit_defs.as_slice()).into(),
        clobbers: (row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let v_base = VirtualRegisterId(0);
    let v_idx = VirtualRegisterId(1);
    let v_val = VirtualRegisterId(2);
    let v_addr_unscaled = VirtualRegisterId(3);
    let v_addr_lsl3 = VirtualRegisterId(4);
    let v_addr_lsl2 = VirtualRegisterId(5);
    let v_loaded = VirtualRegisterId(6);

    let mut func = base_function(
        vec![],
        vec![],
        vec![],
        SelectedInstructionId(999),
        keys.return_unit,
    );
    func.virtual_registers = (0..=6)
        .map(|i| VirtualRegister {
            id: VirtualRegisterId(i),
            scalar_type: u64_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(0),
                operand: i as u16,
            },
            definition_site: None,
            entry_fixed_view: None,
        })
        .collect();
    func.blocks = SelectedBlocks::from(vec![SelectedBlock {
        id: SelectedBlockId(0),
        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
        instructions: vec![
            mk_inst(
                0,
                SelectedInstructionKind::WrappingAddI64,
                keys.add_i64,
                add_row,
                &[v_base, v_idx, v_addr_unscaled],
            ),
            mk_inst(
                1,
                SelectedInstructionKind::ShiftedAluI64 {
                    op: ShiftedAluOp::Add,
                    shift_kind: ShiftDirection::Left,
                    shift: 3,
                },
                keys.add_i64,
                add_row,
                &[v_base, v_idx, v_addr_lsl3],
            ),
            mk_inst(
                2,
                SelectedInstructionKind::ShiftedAluI64 {
                    op: ShiftedAluOp::Add,
                    shift_kind: ShiftDirection::Left,
                    shift: 2,
                },
                keys.add_i64,
                add_row,
                &[v_base, v_idx, v_addr_lsl2],
            ),
            // Positive: unscaled byte store -> StoreIndexed { 0, 1, 1 }
            mk_inst(
                3,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 1,
                },
                store_key,
                store_row,
                &[v_addr_unscaled, v_val],
            ),
            // Positive: scaled 8-byte store via ShiftedAluI64 -> StoreIndexed { 0, 8, 8 }
            mk_inst(
                4,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[v_addr_lsl3, v_val],
            ),
            // Positive: unscaled 8-byte load -> LoadIndexed { 0, 8, 1 }
            mk_inst(
                5,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                load64_key,
                load64_row,
                &[v_addr_unscaled, v_loaded],
            ),
            // Negative: nonzero byte_offset must stay Store on AArch64
            mk_inst(
                6,
                SelectedInstructionKind::Store {
                    byte_offset: 8,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[v_addr_unscaled, v_val],
            ),
            // Negative: scale 4 != byte_size 8 must stay Store on AArch64
            mk_inst(
                7,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[v_addr_lsl2, v_val],
            ),
        ],
        terminator: SelectedTerminator::Return {
            instruction: mk_inst(
                8,
                SelectedInstructionKind::ReturnScalar,
                keys.return_i64,
                ret_row,
                &[v_loaded],
            ),
            psi_return_edge: EdgeId::new(1).unwrap(),
        },
    }]);

    let changed = super::address_mode_fold::fold_load_store_addressing_modes(
        &mut func,
        &env,
        &keys,
        gpr_class,
        |_| false,
    );
    assert!(changed);
    let insts = &func.blocks[0].instructions;
    assert_eq!(
        insts[3].kind,
        SelectedInstructionKind::StoreIndexed {
            byte_offset: 0,
            byte_size: 1,
            scale: 1,
        }
    );
    assert_eq!(
        insts[4].kind,
        SelectedInstructionKind::StoreIndexed {
            byte_offset: 0,
            byte_size: 8,
            scale: 8,
        }
    );
    assert_eq!(
        insts[5].kind,
        SelectedInstructionKind::LoadIndexed {
            byte_offset: 0,
            byte_size: 8,
            scale: 1,
            signed: false,
        }
    );
    assert_eq!(
        insts[6].kind,
        SelectedInstructionKind::Store {
            byte_offset: 8,
            byte_size: 8,
        }
    );
    assert_eq!(
        insts[7].kind,
        SelectedInstructionKind::Store {
            byte_offset: 0,
            byte_size: 8,
        }
    );
}

#[test]
fn fuse_compare_zero_branches_skips_operation_continuation_with_work_and_fuses_semantic() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let gpr_class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
    let cmp_zero_row = env.constraint(keys.compare_i64_zero).unwrap();
    let br_zero_row = env.constraint(keys.conditional_branch).unwrap();
    let ret_row = env.constraint(keys.return_unit).unwrap();
    let u64_type = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let op_work = semantic_vocabulary::OperationId::new(105).unwrap();
    let op_cont = semantic_vocabulary::OperationId::new(114).unwrap();

    let build_fn = |op_continuation: bool| {
        let v_arg = VirtualRegisterId(0);
        let mk_inst = |id,
                       kind,
                       constraint,
                       row: &register_model::RegisterInstructionConstraint,
                       vregs: &[VirtualRegisterId],
                       prov| {
            SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint,
                operands: (row
                    .operands
                    .iter()
                    .enumerate()
                    .map(|(i, c)| SelectedOperand {
                        operand: i as u16,
                        virtual_register: vregs[i],
                        access: c.access,
                        class: c.class,
                        fixed_view: c.fixed_view,
                        tied_to: c.tied_to,
                        early_clobber: c.early_clobber,
                    })
                    .collect::<Vec<_>>())
                .into(),
                implicit_uses: (row.implicit_uses.as_slice()).into(),
                implicit_defs: (row.implicit_defs.as_slice()).into(),
                clobbers: (row.clobbers.as_slice()).into(),
                provenance: prov,
            }
        };
        let cmp_prov = SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![op_work],
                values: vec![],
                edges: vec![],
                obligations: vec![],
                work: vec![operation_evidence::provenance::WorkSettlement {
                    site: operation_evidence::provenance::PsiProvenance::Operation(op_work),
                    units: 1,
                }],
            },
        );
        let term_prov = SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![op_cont],
                ..Default::default()
            },
        );
        let (role, psi_edge) = if op_continuation {
            (
                SelectedSuccessorRole::OperationContinuation { operation: op_cont },
                None,
            )
        } else {
            (
                SelectedSuccessorRole::Semantic,
                Some(EdgeId::new(1).unwrap()),
            )
        };
        let mut func = base_function(
            vec![],
            vec![VirtualRegister {
                id: v_arg,
                scalar_type: u64_type,
                class: gpr_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            }],
            vec![],
            SelectedInstructionId(4),
            keys.return_unit,
        );
        func.blocks = vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![mk_inst(
                    0,
                    SelectedInstructionKind::CompareI64Zero,
                    keys.compare_i64_zero,
                    cmp_zero_row,
                    &[v_arg],
                    cmp_prov,
                )],
                terminator: SelectedTerminator::ConditionalBranchZero {
                    instruction: mk_inst(
                        1,
                        SelectedInstructionKind::ConditionalBranchZero,
                        keys.conditional_branch,
                        br_zero_row,
                        &[],
                        term_prov,
                    ),
                    when_zero: selected_instructions::SelectedSuccessor {
                        role,
                        psi_edge,
                        block: SelectedBlockId(1),
                        source_target: BlockId::new(1).unwrap(),
                        bindings: vec![],
                        structural_bindings: vec![],
                        structural_case: None,
                        work: vec![],
                    },
                    when_nonzero: selected_instructions::SelectedSuccessor {
                        role,
                        psi_edge,
                        block: SelectedBlockId(1),
                        source_target: BlockId::new(1).unwrap(),
                        bindings: vec![],
                        structural_bindings: vec![],
                        structural_case: None,
                        work: vec![],
                    },
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: if op_continuation {
                    SelectedBlockOrigin::Operation {
                        source: BlockId::new(1).unwrap(),
                        operation: op_cont,
                    }
                } else {
                    SelectedBlockOrigin::Source(BlockId::new(2).unwrap())
                },
                instructions: vec![],
                terminator: SelectedTerminator::Return {
                    instruction: mk_inst(
                        2,
                        SelectedInstructionKind::ReturnUnit,
                        keys.return_unit,
                        ret_row,
                        &[],
                        SelectedInstructionProvenance::default(),
                    ),
                    psi_return_edge: EdgeId::new(2).unwrap(),
                },
            },
        ]
        .into();
        func
    };

    // Negative twin: OperationContinuation terminator must never absorb work provenance.
    let mut op_cont_fn = build_fn(true);
    assert!(
        !super::cleanup::fuse_compare_zero_branches(&mut op_cont_fn, &env, &keys),
        "OperationContinuation terminator must not fuse CompareI64Zero carrying work"
    );
    assert_eq!(op_cont_fn.blocks[0].instructions.len(), 1);
    assert!(
        selected_instructions::terminator_instruction(&op_cont_fn.blocks[0].terminator)
            .provenance
            .work
            .is_empty(),
        "OperationContinuation terminator must keep empty work provenance"
    );

    // Positive twin: ordinary Semantic branch still fuses into BranchIfZeroI64.
    let mut semantic_fn = build_fn(false);
    assert!(
        super::cleanup::fuse_compare_zero_branches(&mut semantic_fn, &env, &keys),
        "Semantic ConditionalBranchZero should still fuse into BranchIfZeroI64"
    );
    assert!(semantic_fn.blocks[0].instructions.is_empty());
    assert_eq!(
        selected_instructions::terminator_instruction(&semantic_fn.blocks[0].terminator).kind,
        SelectedInstructionKind::BranchIfZeroI64
    );
}

#[test]
fn folds_wrapping_subtract_u12_immediate_and_rejects_out_of_range() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let mat_row = env.constraint(keys.materialize_i64).unwrap();
    let sub_row = env.constraint(keys.subtract_i64).unwrap();
    let ret_row = env.constraint(keys.return_i64).unwrap();
    let gpr_class = mat_row.operands[0].class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   key: register_model::RegisterConstraintKey,
                   row: &RegisterInstructionConstraint,
                   ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: (ops
            .iter()
            .enumerate()
            .map(|(i, &v)| op_from(row, i, v))
            .collect::<Vec<_>>())
        .into(),
        implicit_uses: (row.implicit_uses.as_slice()).into(),
        implicit_defs: (row.implicit_defs.as_slice()).into(),
        clobbers: (row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let build = |imm: u64| {
        let mut func = base_function(
            vec![],
            vec![
                VirtualRegister {
                    id: VirtualRegisterId(0),
                    class: gpr_class,
                    scalar_type: u64_ty,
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
                    scalar_type: u64_ty,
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
                    scalar_type: u64_ty,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(1),
                        operand: 2,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ],
            vec![
                mk_inst(
                    0,
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(u128::from(imm)),
                    },
                    keys.materialize_i64,
                    mat_row,
                    &[VirtualRegisterId(1)],
                ),
                mk_inst(
                    1,
                    SelectedInstructionKind::WrappingSubtractI64,
                    keys.subtract_i64,
                    sub_row,
                    &[
                        VirtualRegisterId(0),
                        VirtualRegisterId(1),
                        VirtualRegisterId(2),
                    ],
                ),
            ],
            SelectedInstructionId(2),
            keys.return_i64,
        );
        func.blocks[0].terminator = SelectedTerminator::Return {
            instruction: mk_inst(
                2,
                SelectedInstructionKind::ReturnScalar,
                keys.return_i64,
                ret_row,
                &[VirtualRegisterId(2)],
            ),
            psi_return_edge: EdgeId::new(1).unwrap(),
        };
        func
    };

    // Positive: u12 immediate (55 == 0x37) folds to WrappingSubtractI64Immediate(55)
    // and DCE removes the dead MaterializeI64(55).
    let mut folded = build(55);
    promote_and_simplify(std::slice::from_mut(&mut folded), &env).unwrap();
    assert!(
        folded.blocks[0].instructions.iter().any(|i| matches!(
            i.kind,
            SelectedInstructionKind::WrappingSubtractI64Immediate {
                immediate: IntegerValue::Unsigned(55)
            }
        )),
        "expected WrappingSubtractI64(x, 55) to fold to WrappingSubtractI64Immediate(55), got {:?}",
        folded.blocks[0]
            .instructions
            .iter()
            .map(|i| i.kind)
            .collect::<Vec<_>>()
    );
    assert!(
        !folded.blocks[0]
            .instructions
            .iter()
            .any(|i| matches!(i.kind, SelectedInstructionKind::MaterializeI64 { .. })),
        "dead MaterializeI64(55) should be eliminated after folding"
    );

    for factor in [4096, 42 << 12, 4095 << 12] {
        let mut shifted = build(factor);
        promote_and_simplify(std::slice::from_mut(&mut shifted), &env).unwrap();
        assert!(matches!(
            shifted.blocks[0].instructions.as_slice(),
            [SelectedInstruction {
                kind: SelectedInstructionKind::WrappingSubtractI64Immediate {
                    immediate: IntegerValue::Unsigned(bits),
                },
                ..
            }] if *bits == u128::from(factor)
        ));
    }

    // A mixed high and low immediate still needs a register.
    let mut unsplit = build(5000);
    promote_and_simplify(std::slice::from_mut(&mut unsplit), &env).unwrap();
    assert!(
        unsplit.blocks[0]
            .instructions
            .iter()
            .any(|i| matches!(i.kind, SelectedInstructionKind::WrappingSubtractI64)),
        "out-of-range immediate 5000 must stay WrappingSubtractI64"
    );
}

#[test]
fn elides_redundant_mod64_shift_count_mask_and_preserves_narrow_mask() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let copy_row = env.constraint(keys.copy_i64).unwrap();
    let shift_row = env.constraint(keys.shift_i64).unwrap();
    let ret_row = env.constraint(keys.return_i64).unwrap();
    let gpr_class = copy_row.operands[0].class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   key: register_model::RegisterConstraintKey,
                   row: &RegisterInstructionConstraint,
                   ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: (ops
            .iter()
            .enumerate()
            .map(|(i, &v)| op_from(row, i, v))
            .collect::<Vec<_>>())
        .into(),
        implicit_uses: (row.implicit_uses.as_slice()).into(),
        implicit_defs: (row.implicit_defs.as_slice()).into(),
        clobbers: (row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let build = |mask_width: u8, shift_kind: SelectedInstructionKind| {
        let mut func = base_function(
            vec![],
            vec![
                VirtualRegister {
                    id: VirtualRegisterId(0),
                    class: gpr_class,
                    scalar_type: u64_ty,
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
                    scalar_type: u64_ty,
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
                    scalar_type: u64_ty,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(0),
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: VirtualRegisterId(3),
                    class: gpr_class,
                    scalar_type: u64_ty,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(1),
                        operand: 2,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
            ],
            vec![
                mk_inst(
                    0,
                    SelectedInstructionKind::BitwiseAndI64Mask { width: mask_width },
                    keys.copy_i64,
                    copy_row,
                    &[VirtualRegisterId(1), VirtualRegisterId(2)],
                ),
                mk_inst(
                    1,
                    shift_kind,
                    keys.shift_i64,
                    shift_row,
                    &[
                        VirtualRegisterId(0),
                        VirtualRegisterId(2),
                        VirtualRegisterId(3),
                    ],
                ),
            ],
            SelectedInstructionId(2),
            keys.return_i64,
        );
        func.blocks[0].terminator = SelectedTerminator::Return {
            instruction: mk_inst(
                2,
                SelectedInstructionKind::ReturnScalar,
                keys.return_i64,
                ret_row,
                &[VirtualRegisterId(3)],
            ),
            psi_return_edge: EdgeId::new(1).unwrap(),
        };
        func
    };

    // Positive: width == 6 (`& 63`) is redundant before 64-bit lsl/lsr/asr.
    for shift_kind in [
        SelectedInstructionKind::WrappingShiftLeftI64,
        SelectedInstructionKind::WrappingShiftRightU64,
        SelectedInstructionKind::WrappingShiftRightI64,
    ] {
        let mut func = build(6, shift_kind);
        promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();
        assert!(
            !func.blocks[0]
                .instructions
                .iter()
                .any(|i| matches!(i.kind, SelectedInstructionKind::BitwiseAndI64Mask { .. })),
            "redundant & 63 mask before {shift_kind:?} must be eliminated"
        );
        let shift_inst = func.blocks[0]
            .instructions
            .iter()
            .find(|i| i.kind == shift_kind)
            .expect("shift instruction must remain");
        assert_eq!(
            shift_inst.operands[1].virtual_register,
            VirtualRegisterId(1),
            "shift count must bypass & 63 mask directly to original count vreg"
        );
    }

    // Negative twin: width == 5 (`& 31`) MUST NOT be elided before a 64-bit shift.
    let mut narrow = build(5, SelectedInstructionKind::WrappingShiftLeftI64);
    promote_and_simplify(std::slice::from_mut(&mut narrow), &env).unwrap();
    assert!(
        narrow.blocks[0].instructions.iter().any(|i| matches!(
            i.kind,
            SelectedInstructionKind::BitwiseAndI64Mask { width: 5 }
        )),
        "narrow & 31 mask before 64-bit shift must be preserved"
    );
}

#[test]
fn licm_hoists_immutable_incoming_header_loads_and_cses_address_offset_while_refusing_mutated_slot()
{
    use calling_conventions::{ValueClass, ValuePlacement, ValueShape};
    use selected_instructions::{SelectedBlocks, SelectedSuccessor, SelectedSuccessorRole};
    use semantic_vocabulary::{PlaceId, StructuralTypeId};
    use std::sync::Arc;
    use target_vocabulary::{
        LegalizedCallUnitParameter, LegalizedStructuralContract, TargetStructuralParameter,
    };
    use terminal_psi::{StructuralAccess, StructuralMultiplicity, StructuralParameterDeclaration};

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let fa_row = env.constraint(fa_key).unwrap();
    let ao_key = keys.address_offset.unwrap();
    let ao_row = env.constraint(ao_key).unwrap();
    let load64_key = keys.load64.unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let store_key = keys.store.unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let add_row = env.constraint(keys.add_i64).unwrap();
    let cmp_row = env.constraint(keys.compare_i64_zero).unwrap();
    let jmp_row = env.constraint(keys.jump).unwrap();
    let br_row = env.constraint(keys.conditional_branch).unwrap();
    let ret_row = env.constraint(keys.return_unit).unwrap();
    let gpr_class = add_row.operands[0].class;
    let vec_class = env
        .constraint(keys.packed_add_i16x8_reg.unwrap())
        .unwrap()
        .operands[2]
        .class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   key: register_model::RegisterConstraintKey,
                   row: &RegisterInstructionConstraint,
                   ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: (ops
            .iter()
            .enumerate()
            .map(|(i, &v)| op_from(row, i, v))
            .collect::<Vec<_>>())
        .into(),
        implicit_uses: (row.implicit_uses.as_slice()).into(),
        implicit_defs: (row.implicit_defs.as_slice()).into(),
        clobbers: (row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let succ = |blk: u32, src: u64, edge: u64| SelectedSuccessor {
        block: SelectedBlockId(blk),
        role: SelectedSuccessorRole::Semantic,
        source_target: BlockId::new(src).unwrap(),
        psi_edge: Some(EdgeId::new(edge).unwrap()),
        structural_case: None,
        bindings: vec![],
        structural_bindings: vec![],
        work: vec![],
    };

    let incoming_slot = FrameStorageSlotId::Incoming {
        parameter_index: 0,
        abi_stack_byte_offset: 0,
    };
    let context_place = PlaceId::new(1).unwrap();
    let context_type = StructuralTypeId::new(1).unwrap();
    let pointer_shape = ValueShape {
        class: ValueClass::Integer,
        byte_size: 8,
        alignment: 8,
    };

    let build_loop = |mutate_incoming: bool, external_unrostered_store: bool| {
        let base_st = VirtualRegisterId(0);
        let inc_ptr = VirtualRegisterId(1);
        let hdr_ptr = VirtualRegisterId(2);
        let hdr_len = VirtualRegisterId(3);
        let ctx_a = VirtualRegisterId(4);
        let ctx_b = VirtualRegisterId(5);
        let sum = VirtualRegisterId(6);
        let mk_scratch = |id: VirtualRegisterId, inst_id: u32, operand: u16| VirtualRegister {
            id,
            class: gpr_class,
            scalar_type: u64_ty,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(inst_id),
                operand,
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        let base_origin = if external_unrostered_store {
            VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            }
        } else {
            VirtualRegisterOrigin::StructuralParameter {
                place: context_place,
                parameter_index: 1,
            }
        };
        let vregs = vec![
            VirtualRegister {
                id: base_st,
                class: gpr_class,
                scalar_type: u64_ty,
                origin: base_origin,
                definition_site: None,
                entry_fixed_view: None,
            },
            mk_scratch(inc_ptr, 0, 0),
            mk_scratch(hdr_ptr, 2, 1),
            mk_scratch(hdr_len, 3, 1),
            mk_scratch(ctx_a, 4, 1),
            mk_scratch(ctx_b, 5, 1),
            mk_scratch(sum, 6, 2),
        ];

        let mut loop_insts = vec![
            mk_inst(
                2,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                load64_key,
                load64_row,
                &[inc_ptr, hdr_ptr],
            ),
            mk_inst(
                3,
                SelectedInstructionKind::Load64 { byte_offset: 8 },
                load64_key,
                load64_row,
                &[inc_ptr, hdr_len],
            ),
            mk_inst(
                4,
                SelectedInstructionKind::AddressOffset { byte_offset: 0x20 },
                ao_key,
                ao_row,
                &[base_st, ctx_a],
            ),
            mk_inst(
                5,
                SelectedInstructionKind::AddressOffset { byte_offset: 0x20 },
                ao_key,
                ao_row,
                &[base_st, ctx_b],
            ),
            mk_inst(
                6,
                SelectedInstructionKind::WrappingAddI64,
                keys.add_i64,
                add_row,
                &[hdr_ptr, hdr_len, sum],
            ),
            // Store to an unrelated buffer (`ctx_a`) — proves incoming loads hoist even
            // when the loop mutates other memory.
            mk_inst(
                7,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[ctx_a, sum],
            ),
            mk_inst(
                8,
                SelectedInstructionKind::Store {
                    byte_offset: 8,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[ctx_b, sum],
            ),
        ];
        if mutate_incoming {
            loop_insts.push(mk_inst(
                9,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[inc_ptr, sum],
            ));
        }
        loop_insts.push(mk_inst(
            10,
            SelectedInstructionKind::CompareI64Zero,
            keys.compare_i64_zero,
            cmp_row,
            &[sum],
        ));

        let mut func = base_function(
            vec![],
            vregs,
            vec![],
            SelectedInstructionId(12),
            keys.return_unit,
        );
        if !external_unrostered_store {
            Arc::make_mut(&mut func.contracts).structural = Some(LegalizedStructuralContract {
                result: None,
                structural_types: Default::default(),
                parameters: vec![LegalizedCallUnitParameter {
                    semantic: StructuralParameterDeclaration {
                        place: context_place,
                        position: 1,
                        structural_type: context_type,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        access: StructuralAccess::MutableBorrow,
                        qualifications: vec![],
                        projected_qualifications: Vec::new(),
                        additional_input_qualifications: vec![],
                    },
                    target: TargetStructuralParameter {
                        place: context_place,
                        structural_type: context_type,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        access: StructuralAccess::MutableBorrow,
                        projected_qualifications: std::sync::Arc::from([]),
                        shape: pointer_shape,
                        placement: ValuePlacement {
                            shape: pointer_shape,
                            locations: vec![],
                        },
                    },
                }],
                structural_places: vec![],
                entry_claims: vec![],
                block_entry_claims: Vec::new(),
                published_service_ceiling: vec![],
            });
        }
        func.blocks = SelectedBlocks::from(vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![mk_inst(
                    0,
                    SelectedInstructionKind::FrameAddress {
                        slot: incoming_slot,
                        byte_offset: 0,
                    },
                    fa_key,
                    fa_row,
                    &[inc_ptr],
                )],
                terminator: SelectedTerminator::Jump {
                    instruction: mk_inst(1, SelectedInstructionKind::Jump, keys.jump, jmp_row, &[]),
                    successor: succ(1, 2, 1),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: loop_insts,
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: mk_inst(
                        11,
                        SelectedInstructionKind::ConditionalBranchNonZero,
                        keys.conditional_branch,
                        br_row,
                        &[],
                    ),
                    when_nonzero: succ(1, 2, 2),
                    when_zero: succ(2, 3, 3),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                instructions: vec![],
                terminator: SelectedTerminator::Return {
                    instruction: mk_inst(
                        12,
                        SelectedInstructionKind::ReturnUnit,
                        keys.return_unit,
                        ret_row,
                        &[],
                    ),
                    psi_return_edge: EdgeId::new(4).unwrap(),
                },
            },
        ]);
        func
    };

    let empty_slots: std::collections::HashMap<LocalStorageSlotId, usize> =
        std::collections::HashMap::new();
    let empty_multi_def: std::collections::HashSet<VirtualRegisterId> =
        std::collections::HashSet::new();

    // Positive: immutable Incoming header loads hoist to preheader across stores to
    // an unrelated MutableBorrow structural parameter, and duplicate
    // `AddressOffset { byte_offset: 0x20 }` CSEs into a single hoisted instruction.
    let mut immut = build_loop(false, false);
    assert!(super::licm::hoist_loop_invariants(
        &mut immut,
        &env,
        vec_class,
        |s| empty_slots.get(&s).copied().unwrap_or(0),
        |v| empty_multi_def.contains(&v),
    ));
    let preheader_loads = immut.blocks[0]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
        .count();
    assert_eq!(
        preheader_loads, 2,
        "both immutable Incoming header loads (0 and 8) must hoist to preheader"
    );
    let preheader_aos = immut.blocks[0]
        .instructions
        .iter()
        .filter(|i| {
            matches!(
                i.kind,
                SelectedInstructionKind::AddressOffset { byte_offset: 0x20 }
            )
        })
        .count();
    assert_eq!(
        preheader_aos, 1,
        "duplicate AddressOffset(base, 0x20) must CSE into a single hoisted preheader op"
    );
    assert!(
        !immut.blocks[1]
            .instructions
            .iter()
            .any(|i| matches!(i.kind, SelectedInstructionKind::AddressOffset { .. })),
        "no AddressOffset should remain in loop body"
    );

    // Negative twin 1: mutated Incoming slot must NOT hoist its Load64s.
    let mut mutated = build_loop(true, false);
    super::licm::hoist_loop_invariants(
        &mut mutated,
        &env,
        vec_class,
        |s| empty_slots.get(&s).copied().unwrap_or(0),
        |v| empty_multi_def.contains(&v),
    );
    let mutated_preheader_loads = mutated.blocks[0]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
        .count();
    assert_eq!(
        mutated_preheader_loads, 0,
        "mutated Incoming slot must not hoist Load64 out of loop"
    );
    let mutated_loop_loads = mutated.blocks[1]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
        .count();
    assert_eq!(
        mutated_loop_loads, 2,
        "mutated Incoming slot loads must remain in loop body"
    );

    // Negative twin 2: unrostered stores through an External pointer set
    // `has_unknown_ptr_write` and must NOT hoist Incoming Load64s (while pure
    // AddressOffset CSE still hoists).
    let mut external_write = build_loop(false, true);
    assert!(super::licm::hoist_loop_invariants(
        &mut external_write,
        &env,
        vec_class,
        |s| empty_slots.get(&s).copied().unwrap_or(0),
        |v| empty_multi_def.contains(&v),
    ));
    let external_preheader_loads = external_write.blocks[0]
        .instructions
        .iter()
        .filter(|instruction| matches!(instruction.kind, SelectedInstructionKind::Load64 { .. }))
        .count();
    assert_eq!(
        external_preheader_loads, 0,
        "unrostered External pointer store must block hoisting Incoming Load64s"
    );
    let external_loop_loads = external_write.blocks[1]
        .instructions
        .iter()
        .filter(|instruction| matches!(instruction.kind, SelectedInstructionKind::Load64 { .. }))
        .count();
    assert_eq!(
        external_loop_loads, 2,
        "Incoming Load64s must remain in loop body across unrostered External pointer stores"
    );
    let external_preheader_address_offsets = external_write.blocks[0]
        .instructions
        .iter()
        .filter(|instruction| {
            matches!(
                instruction.kind,
                SelectedInstructionKind::AddressOffset { byte_offset: 0x20 }
            )
        })
        .count();
    assert_eq!(
        external_preheader_address_offsets, 1,
        "pure AddressOffset(base, 0x20) must still hoist and CSE across unrostered stores"
    );
}

#[test]
fn if_convert_collapses_return_diamond_flag_chain_and_total_imm_shift_across_targets() {
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
    use selected_instructions::{
        SelectI64Condition, SelectedBlocks, SelectedInstructionProvenanceData, SelectedSuccessor,
        SelectedSuccessorRole,
    };
    use semantic_vocabulary::ObligationId;

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let gpr_class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
        let cmp_imm_key = keys.compare_i64_immediate;
        let cmp_imm_row = env.constraint(cmp_imm_key).unwrap();
        let mat_bool_row = env.constraint(keys.materialize_boolean).unwrap();
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let br_row = env.constraint(keys.conditional_branch).unwrap();
        let ret_row = env.constraint(keys.return_i64).unwrap();
        let ext_row = env.constraint(keys.extend_integer_word).unwrap();
        let add_row = env.constraint(keys.add_i64).unwrap();
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let mk_vreg = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
            id: VirtualRegisterId(id),
            class: gpr_class,
            scalar_type: u64_ty,
            origin,
            definition_site: None,
            entry_fixed_view: None,
        };
        let mk_inst = |id: u32,
                       kind: SelectedInstructionKind,
                       key: register_model::RegisterConstraintKey,
                       row: &RegisterInstructionConstraint,
                       ops: &[VirtualRegisterId]| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: (ops
                .iter()
                .enumerate()
                .map(|(i, &v)| op_from(row, i, v))
                .collect::<Vec<_>>())
            .into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        };

        // 1. Chained return diamond (`b == 13 || b == 9`) with a self-contained
        //    `CompareI64Immediate` + `MaterializeBooleanEqual` arm collapses to
        //    a single branchless block with `SelectI64` + `Return`.
        let edge_t = EdgeId::new(1).unwrap();
        let edge_e = EdgeId::new(2).unwrap();
        let ret_edge_t = EdgeId::new(3).unwrap();
        let ret_edge_e = EdgeId::new(4).unwrap();
        let mut ret_t = mk_inst(
            10,
            SelectedInstructionKind::ReturnScalar,
            keys.return_i64,
            ret_row,
            &[VirtualRegisterId(1)],
        );
        ret_t.provenance =
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                edges: vec![ret_edge_t],
                work: vec![WorkSettlement {
                    site: PsiProvenance::Edge(ret_edge_t),
                    units: 1,
                }],
                ..Default::default()
            });
        let mut ret_e = mk_inst(
            11,
            SelectedInstructionKind::ReturnScalar,
            keys.return_i64,
            ret_row,
            &[VirtualRegisterId(2)],
        );
        ret_e.provenance =
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                edges: vec![ret_edge_e],
                work: vec![WorkSettlement {
                    site: PsiProvenance::Edge(ret_edge_e),
                    units: 2,
                }],
                ..Default::default()
            });

        let mut func = SelectedFunction {
            contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                boundary_settlements: Vec::new(),
                memory_accesses: Vec::new(),
                virtual_registers: vec![
                    mk_vreg(
                        0,
                        VirtualRegisterOrigin::EntryParameter {
                            parameter_index: 0,
                            source_value: ValueId::new(1).unwrap(),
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
                ],
                structural_block_parameters: Vec::new(),
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![mk_inst(
                        0,
                        SelectedInstructionKind::CompareI64Immediate {
                            immediate: IntegerValue::Unsigned(13),
                        },
                        cmp_imm_key,
                        cmp_imm_row,
                        &[VirtualRegisterId(0)],
                    )],
                    terminator: SelectedTerminator::ConditionalBranchZero {
                        instruction: mk_inst(
                            1,
                            SelectedInstructionKind::ConditionalBranchZero,
                            keys.conditional_branch,
                            br_row,
                            &[],
                        ),
                        when_zero: SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(edge_t),
                            block: SelectedBlockId(1),
                            source_target: BlockId::new(2).unwrap(),
                            bindings: Vec::new(),
                            structural_bindings: Vec::new(),
                            structural_case: None,
                            work: vec![WorkSettlement {
                                site: PsiProvenance::Edge(edge_t),
                                units: 1,
                            }],
                        },
                        when_nonzero: SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(edge_e),
                            block: SelectedBlockId(2),
                            source_target: BlockId::new(3).unwrap(),
                            bindings: Vec::new(),
                            structural_bindings: Vec::new(),
                            structural_case: None,
                            work: vec![WorkSettlement {
                                site: PsiProvenance::Edge(edge_e),
                                units: 1,
                            }],
                        },
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: vec![mk_inst(
                        2,
                        SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Unsigned(1),
                        },
                        keys.materialize_i64,
                        mat_row,
                        &[VirtualRegisterId(1)],
                    )],
                    terminator: SelectedTerminator::Return {
                        instruction: ret_t,
                        psi_return_edge: ret_edge_t,
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: vec![
                        mk_inst(
                            3,
                            SelectedInstructionKind::CompareI64Immediate {
                                immediate: IntegerValue::Unsigned(9),
                            },
                            cmp_imm_key,
                            cmp_imm_row,
                            &[VirtualRegisterId(0)],
                        ),
                        mk_inst(
                            4,
                            SelectedInstructionKind::MaterializeBooleanEqual,
                            keys.materialize_boolean,
                            mat_bool_row,
                            &[VirtualRegisterId(2)],
                        ),
                    ],
                    terminator: SelectedTerminator::Return {
                        instruction: ret_e,
                        psi_return_edge: ret_edge_e,
                    },
                },
            ]),
        };

        assert!(
            super::if_convert::if_convert_diamonds(&mut func, &env, &keys, gpr_class),
            "{target:?}: return diamond with self-contained compare+cset arm must collapse"
        );
        assert_eq!(
            func.blocks.len(),
            1,
            "{target:?}: expected single return block"
        );
        assert!(
            func.blocks[0].instructions.iter().any(|i| matches!(
                i.kind,
                SelectedInstructionKind::SelectI64 {
                    condition: SelectI64Condition::Equal
                }
            )),
            "{target:?}: expected SelectI64(Equal)"
        );
        let SelectedTerminator::Return { instruction, .. } = &func.blocks[0].terminator else {
            panic!("{target:?}: expected Return terminator");
        };
        assert!(
            instruction.provenance.work_settles_only_claimed_sites(),
            "{target:?}: merged return provenance must satisfy work_settles_only_claimed_sites"
        );

        // 2. Unconditionally-total `ShiftRightU64Immediate` with a discharged obligation
        //    is if-convert-safe and retains its obligation; a branch-guarded `ExactAddI64`
        //    with an obligation must still be refused.
        let obligation = ObligationId::new(7).unwrap();
        let build_obligated_return_diamond = |use_shift: bool| {
            let mut arm_inst = if use_shift {
                mk_inst(
                    2,
                    SelectedInstructionKind::ShiftRightU64Immediate { shift: 8 },
                    keys.extend_integer_word,
                    ext_row,
                    &[VirtualRegisterId(0), VirtualRegisterId(1)],
                )
            } else {
                mk_inst(
                    2,
                    SelectedInstructionKind::ExactAddI64 {
                        obligation,
                        accepted_fact:
                            optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32]),
                    },
                    keys.add_i64,
                    add_row,
                    &[
                        VirtualRegisterId(0),
                        VirtualRegisterId(0),
                        VirtualRegisterId(1),
                    ],
                )
            };
            arm_inst.provenance =
                SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                    obligations: vec![obligation],
                    ..Default::default()
                });
            SelectedFunction {
                contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                    machine: MachineId::new(2).unwrap(),
                    attachment: None,
                    provenance: Default::default(),
                    structural: None,
                    local_storage_slots: Vec::new(),
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    boundary_settlements: Vec::new(),
                    memory_accesses: Vec::new(),
                    virtual_registers: vec![
                        mk_vreg(
                            0,
                            VirtualRegisterOrigin::EntryParameter {
                                parameter_index: 0,
                                source_value: ValueId::new(1).unwrap(),
                            },
                        ),
                        mk_vreg(
                            1,
                            VirtualRegisterOrigin::InstructionResult {
                                instruction: SelectedInstructionId(2),
                                source_value: ValueId::new(2).unwrap(),
                            },
                        ),
                    ],
                    structural_block_parameters: Vec::new(),
                }),
                entry_block: SelectedBlockId(0),
                blocks: SelectedBlocks::from(vec![
                    SelectedBlock {
                        id: SelectedBlockId(0),
                        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                        instructions: vec![mk_inst(
                            0,
                            SelectedInstructionKind::CompareI64Immediate {
                                immediate: IntegerValue::Unsigned(0),
                            },
                            cmp_imm_key,
                            cmp_imm_row,
                            &[VirtualRegisterId(0)],
                        )],
                        terminator: SelectedTerminator::ConditionalBranchZero {
                            instruction: mk_inst(
                                1,
                                SelectedInstructionKind::ConditionalBranchZero,
                                keys.conditional_branch,
                                br_row,
                                &[],
                            ),
                            when_zero: SelectedSuccessor {
                                role: SelectedSuccessorRole::Semantic,
                                psi_edge: Some(edge_t),
                                block: SelectedBlockId(1),
                                source_target: BlockId::new(2).unwrap(),
                                bindings: Vec::new(),
                                structural_bindings: Vec::new(),
                                structural_case: None,
                                work: Vec::new(),
                            },
                            when_nonzero: SelectedSuccessor {
                                role: SelectedSuccessorRole::Semantic,
                                psi_edge: Some(edge_e),
                                block: SelectedBlockId(2),
                                source_target: BlockId::new(3).unwrap(),
                                bindings: Vec::new(),
                                structural_bindings: Vec::new(),
                                structural_case: None,
                                work: Vec::new(),
                            },
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(1),
                        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                        instructions: vec![arm_inst],
                        terminator: SelectedTerminator::Return {
                            instruction: mk_inst(
                                10,
                                SelectedInstructionKind::ReturnScalar,
                                keys.return_i64,
                                ret_row,
                                &[VirtualRegisterId(1)],
                            ),
                            psi_return_edge: ret_edge_t,
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(2),
                        origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                        instructions: Vec::new(),
                        terminator: SelectedTerminator::Return {
                            instruction: mk_inst(
                                11,
                                SelectedInstructionKind::ReturnScalar,
                                keys.return_i64,
                                ret_row,
                                &[VirtualRegisterId(0)],
                            ),
                            psi_return_edge: ret_edge_e,
                        },
                    },
                ]),
            }
        };

        let mut shift_fn = build_obligated_return_diamond(true);
        assert!(
            super::if_convert::if_convert_diamonds(&mut shift_fn, &env, &keys, gpr_class),
            "{target:?}: constant ShiftRightU64Immediate arm must if-convert"
        );
        assert!(
            shift_fn.blocks[0].instructions.iter().any(|i| {
                matches!(
                    i.kind,
                    SelectedInstructionKind::ShiftRightU64Immediate { shift: 8 }
                ) && i.provenance.obligations == [obligation]
            }),
            "{target:?}: hoisted shift must preserve its proof obligation"
        );

        // On the zero edge, (input >> 8) | input equals input. The result
        // of that shift is zero only where originally defined. Its own
        // interval cannot justify using the shifted expression elsewhere.
        // Also test (input & 256) ^ input on the equality edge. At 255
        // it returns input. At 256 it returns zero and the choice matters.
        for (masked, upper) in [(false, 255), (false, 256), (true, 255), (true, 256)] {
            use operation_evidence::value_ranges::ValueRange;
            let mut guarded = build_obligated_return_diamond(true);
            if masked {
                guarded.blocks[0].instructions[0].kind =
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(upper as u128),
                    };
                guarded.blocks[1].instructions[0] = mk_inst(
                    2,
                    SelectedInstructionKind::BitwiseAndI64Immediate { mask: 256 },
                    keys.extend_integer_word,
                    ext_row,
                    &[VirtualRegisterId(0), VirtualRegisterId(1)],
                );
            }
            guarded.virtual_registers.push(mk_vreg(
                2,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(3),
                    source_value: ValueId::new(3).unwrap(),
                },
            ));
            guarded.blocks[1].instructions.push(mk_inst(
                3,
                if masked {
                    SelectedInstructionKind::BitwiseXorI64
                } else {
                    SelectedInstructionKind::BitwiseOrI64
                },
                keys.subtract_i64,
                env.constraint(keys.subtract_i64).unwrap(),
                &[
                    VirtualRegisterId(1),
                    VirtualRegisterId(0),
                    VirtualRegisterId(2),
                ],
            ));
            let SelectedTerminator::Return { instruction, .. } = &mut guarded.blocks[1].terminator
            else {
                unreachable!()
            };
            instruction.operands[0].virtual_register = VirtualRegisterId(2);
            let ranges = selected_instructions::SelectedValueRanges {
                register_ranges: if masked {
                    Default::default()
                } else {
                    [(VirtualRegisterId(1), ValueRange::new(0, 0).unwrap())].into()
                },
                block_offsets: [0, 0, 1, 1].into(),
                block_entries: [(VirtualRegisterId(0), ValueRange::new(0, upper).unwrap())].into(),
            };
            ranges.verify_for_function(&guarded).unwrap();
            assert!(super::if_convert::if_convert_diamonds_in(
                &mut guarded,
                &env,
                &keys,
                gpr_class,
                super::if_convert::IfConvertOptions {
                    ranges: Some(&ranges),
                    ..Default::default()
                },
            ));
            let header = &guarded.blocks[0];
            assert_eq!(
                header
                    .instructions
                    .iter()
                    .any(|row| row.kind.is_pure_flag_setter()),
                upper == 256
            );
            let SelectedTerminator::Return { instruction, .. } = &header.terminator else {
                unreachable!()
            };
            assert_eq!(
                instruction.operands[0].virtual_register == VirtualRegisterId(0),
                upper == 255
            );
            assert_eq!(
                header
                    .instructions
                    .iter()
                    .any(|row| matches!(row.kind, SelectedInstructionKind::SelectI64 { .. })),
                upper == 256
            );
        }

        // The other arm returns word. The select must survive even when
        // (word & (salt << 8)) ^ salt reduces to salt on its own edge.
        for (upper, opposite_only) in [(255, false), (256, false), (255, true)] {
            use operation_evidence::value_ranges::ValueRange;
            let mut guarded = build_obligated_return_diamond(true);
            let [word, shifted, intersection, combined, salt] =
                [0, 1, 2, 3, 4].map(VirtualRegisterId);
            guarded.blocks[0].instructions[0].kind = SelectedInstructionKind::CompareI64Immediate {
                immediate: IntegerValue::Unsigned(if opposite_only { 256 } else { upper as u128 }),
            };
            guarded.virtual_registers.push(mk_vreg(
                4,
                VirtualRegisterOrigin::EntryParameter {
                    parameter_index: 1,
                    source_value: ValueId::new(5).unwrap(),
                },
            ));
            let shift = &mut guarded.blocks[1].instructions[0];
            shift.kind = SelectedInstructionKind::ShiftLeftI64Immediate { shift: 8 };
            shift.operands[0].virtual_register = salt;
            for (instruction, kind, operands) in [
                (
                    3,
                    SelectedInstructionKind::BitwiseAndI64,
                    [word, shifted, intersection],
                ),
                (
                    4,
                    SelectedInstructionKind::BitwiseXorI64,
                    [intersection, salt, combined],
                ),
            ] {
                guarded.virtual_registers.insert(
                    (instruction - 1) as usize,
                    mk_vreg(
                        instruction - 1,
                        VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(instruction),
                            source_value: ValueId::new(u64::from(instruction)).unwrap(),
                        },
                    ),
                );
                guarded.blocks[1].instructions.push(mk_inst(
                    instruction,
                    kind,
                    keys.subtract_i64,
                    env.constraint(keys.subtract_i64).unwrap(),
                    &operands,
                ));
            }
            let SelectedTerminator::Return { instruction, .. } = &mut guarded.blocks[1].terminator
            else {
                unreachable!()
            };
            instruction.operands[0].virtual_register = combined;
            let ranges = selected_instructions::SelectedValueRanges {
                register_ranges: [(word, ValueRange::new(0, 256).unwrap())].into(),
                block_offsets: [0, 0, u32::from(!opposite_only), 1].into(),
                block_entries: [(word, ValueRange::new(0, upper).unwrap())].into(),
            };
            ranges.verify_for_function(&guarded).unwrap();
            assert!(super::if_convert::if_convert_diamonds_in(
                &mut guarded,
                &env,
                &keys,
                gpr_class,
                super::if_convert::IfConvertOptions {
                    ranges: Some(&ranges),
                    ..Default::default()
                },
            ));
            let select = guarded.blocks[0]
                .instructions
                .iter()
                .find(|row| matches!(row.kind, SelectedInstructionKind::SelectI64 { .. }))
                .unwrap();
            assert_eq!(
                select.operands[0].virtual_register,
                if upper == 255 && !opposite_only {
                    salt
                } else {
                    combined
                }
            );
            assert_eq!(select.operands[1].virtual_register, word);
        }

        let mut add_fn = build_obligated_return_diamond(false);
        assert!(
            !super::if_convert::if_convert_diamonds(&mut add_fn, &env, &keys, gpr_class),
            "{target:?}: branch-guarded ExactAddI64 with obligation must stay un-hoisted"
        );
    }
}

#[test]
fn fold_select_chains_to_ccmp_collapses_or_and_chains_and_respects_guards() {
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ScalarType, ValueId,
    };

    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let ret_edge = EdgeId::new(1).unwrap();

    let build_ws_chain = |target: NativeTarget| {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let mat_i64_row = env.constraint(keys.materialize_i64).unwrap();
        let cmp_imm_row = env.constraint(keys.compare_i64_immediate).unwrap();
        let mat_bool_row = env.constraint(keys.materialize_boolean).unwrap();
        let sel_key = keys.select_i64.unwrap();
        let sel_row = env.constraint(sel_key).unwrap();
        let ret_row = env.constraint(keys.return_i64).unwrap();
        let gpr_class = mat_i64_row.operands[0].class;

        let mk_vreg = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
            id: VirtualRegisterId(id),
            scalar_type: u64_ty,
            class: gpr_class,
            origin,
            definition_site: None,
            entry_fixed_view: None,
        };
        let mk_inst = |id: u32,
                       kind: SelectedInstructionKind,
                       key: RegisterConstraintKey,
                       row: &register_model::RegisterInstructionConstraint,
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

        // `b == 32 || b == 10 || b == 13 || b == 9`:
        // tests both Case A (13, 10 <= 31) and Case B (hoisting 32 > 31 before 9).
        let func = SelectedFunction {
            contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                machine: MachineId::new(201).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                boundary_settlements: Vec::new(),
                memory_accesses: Vec::new(),
                virtual_registers: vec![
                    mk_vreg(
                        0,
                        VirtualRegisterOrigin::EntryParameter {
                            parameter_index: 0,
                            source_value: ValueId::new(1).unwrap(),
                        },
                    ),
                    mk_vreg(
                        1,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(1),
                            operand: 0,
                        },
                    ),
                    mk_vreg(
                        2,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(2),
                            operand: 0,
                        },
                    ),
                    mk_vreg(
                        3,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(3),
                            operand: 0,
                        },
                    ),
                    mk_vreg(
                        4,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(5),
                            operand: 0,
                        },
                    ),
                    mk_vreg(
                        5,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(7),
                            operand: 2,
                        },
                    ),
                    mk_vreg(
                        6,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(9),
                            operand: 2,
                        },
                    ),
                    mk_vreg(
                        7,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(11),
                            operand: 2,
                        },
                    ),
                ],
                structural_block_parameters: Vec::new(),
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    mk_inst(
                        1,
                        SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Unsigned(1),
                        },
                        keys.materialize_i64,
                        mat_i64_row,
                        &[VirtualRegisterId(1)],
                    ),
                    mk_inst(
                        2,
                        SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Unsigned(1),
                        },
                        keys.materialize_i64,
                        mat_i64_row,
                        &[VirtualRegisterId(2)],
                    ),
                    mk_inst(
                        3,
                        SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Unsigned(1),
                        },
                        keys.materialize_i64,
                        mat_i64_row,
                        &[VirtualRegisterId(3)],
                    ),
                    mk_inst(
                        4,
                        SelectedInstructionKind::CompareI64Immediate {
                            immediate: IntegerValue::Unsigned(9),
                        },
                        keys.compare_i64_immediate,
                        cmp_imm_row,
                        &[VirtualRegisterId(0)],
                    ),
                    mk_inst(
                        5,
                        SelectedInstructionKind::MaterializeBooleanEqual,
                        keys.materialize_boolean,
                        mat_bool_row,
                        &[VirtualRegisterId(4)],
                    ),
                    mk_inst(
                        6,
                        SelectedInstructionKind::CompareI64Immediate {
                            immediate: IntegerValue::Unsigned(13),
                        },
                        keys.compare_i64_immediate,
                        cmp_imm_row,
                        &[VirtualRegisterId(0)],
                    ),
                    mk_inst(
                        7,
                        SelectedInstructionKind::SelectI64 {
                            condition: selected_instructions::SelectI64Condition::Equal,
                        },
                        sel_key,
                        sel_row,
                        &[
                            VirtualRegisterId(3),
                            VirtualRegisterId(4),
                            VirtualRegisterId(5),
                        ],
                    ),
                    mk_inst(
                        8,
                        SelectedInstructionKind::CompareI64Immediate {
                            immediate: IntegerValue::Unsigned(10),
                        },
                        keys.compare_i64_immediate,
                        cmp_imm_row,
                        &[VirtualRegisterId(0)],
                    ),
                    mk_inst(
                        9,
                        SelectedInstructionKind::SelectI64 {
                            condition: selected_instructions::SelectI64Condition::Equal,
                        },
                        sel_key,
                        sel_row,
                        &[
                            VirtualRegisterId(2),
                            VirtualRegisterId(5),
                            VirtualRegisterId(6),
                        ],
                    ),
                    mk_inst(
                        10,
                        SelectedInstructionKind::CompareI64Immediate {
                            immediate: IntegerValue::Unsigned(32),
                        },
                        keys.compare_i64_immediate,
                        cmp_imm_row,
                        &[VirtualRegisterId(0)],
                    ),
                    mk_inst(
                        11,
                        SelectedInstructionKind::SelectI64 {
                            condition: selected_instructions::SelectI64Condition::Equal,
                        },
                        sel_key,
                        sel_row,
                        &[
                            VirtualRegisterId(1),
                            VirtualRegisterId(6),
                            VirtualRegisterId(7),
                        ],
                    ),
                ],
                terminator: SelectedTerminator::Return {
                    instruction: mk_inst(
                        12,
                        SelectedInstructionKind::ReturnScalar,
                        keys.return_i64,
                        ret_row,
                        &[VirtualRegisterId(7)],
                    ),
                    psi_return_edge: ret_edge,
                },
            }]),
        };
        (func, env, keys)
    };

    // Positive (AArch64): folds into `cmp #32; ccmp #9; ccmp #13; ccmp #10; cset eq`,
    // eliminating all three `mov #1` and `csel` instructions and rehoming v7's scratch operand.
    let (mut arm_fn, arm_env, arm_keys) = build_ws_chain(NativeTarget::macos_arm64());
    assert!(super::ccmp::fold_select_chains_to_ccmp(
        &mut arm_fn,
        &arm_env,
        &arm_keys
    ));
    let kinds: Vec<_> = arm_fn.blocks[0]
        .instructions
        .iter()
        .map(|i| i.kind)
        .collect();
    assert_eq!(
        kinds,
        vec![
            SelectedInstructionKind::CompareI64Immediate {
                immediate: IntegerValue::Unsigned(32),
            },
            SelectedInstructionKind::ConditionalCompareI64Immediate {
                immediate: 9,
                condition: selected_instructions::SelectI64Condition::NotEqual,
                nzcv: 4,
            },
            SelectedInstructionKind::ConditionalCompareI64Immediate {
                immediate: 13,
                condition: selected_instructions::SelectI64Condition::NotEqual,
                nzcv: 4,
            },
            SelectedInstructionKind::ConditionalCompareI64Immediate {
                immediate: 10,
                condition: selected_instructions::SelectI64Condition::NotEqual,
                nzcv: 4,
            },
            SelectedInstructionKind::MaterializeBooleanEqual,
        ]
    );
    let v7 = arm_fn
        .virtual_registers
        .iter()
        .find(|r| r.id == VirtualRegisterId(7))
        .unwrap();
    assert_eq!(
        v7.origin,
        VirtualRegisterOrigin::InstructionScratch {
            instruction: SelectedInstructionId(11),
            operand: 0,
        }
    );

    // Negative 1 (x86-64): no ccmp keys -> unchanged.
    let (mut x86_fn, x86_env, x86_keys) = build_ws_chain(NativeTarget::linux_x64());
    assert!(!super::ccmp::fold_select_chains_to_ccmp(
        &mut x86_fn,
        &x86_env,
        &x86_keys
    ));

    // Negative 2 (AArch64): mixed `(b == 9 && b == 13) || (b == 32)` must NOT hoist
    // `cmp #32` before the AND chain, because `ccmp #13, #0, eq` would clobber the
    // short-circuited `true` result of `b == 32`.
    let (mut mixed_fn, mixed_env, mixed_keys) = build_ws_chain(NativeTarget::macos_arm64());
    // Change `v3` (id 3) from `1` to `0` and swap `sel(id 7)` operands so id 7 computes AND:
    // `(b == 13) ? (b == 9) : 0`, then id 11 computes `(b == 32) ? 1 : (AND result)`.
    mixed_fn.blocks[0].instructions[2].kind = SelectedInstructionKind::MaterializeI64 {
        value: IntegerValue::Unsigned(0),
    };
    mixed_fn.blocks[0].instructions[6].operands[0].virtual_register = VirtualRegisterId(4);
    mixed_fn.blocks[0].instructions[6].operands[1].virtual_register = VirtualRegisterId(3);
    // Remove the middle `b == 10` step (id 8, 9) and wire id 11 to consume v5 directly.
    mixed_fn.blocks[0].instructions.remove(8);
    mixed_fn.blocks[0].instructions.remove(7);
    mixed_fn.blocks[0].instructions[8].operands[1].virtual_register = VirtualRegisterId(5);
    assert!(super::ccmp::fold_select_chains_to_ccmp(
        &mut mixed_fn,
        &mixed_env,
        &mixed_keys
    ));
    // The inner AND (`b == 9 && b == 13`) folds into `cmp #9; ccmp #13, #0, eq; cset eq`,
    // while the outer `|| (b == 32)` stays a `SelectI64` because `32 > 31` cannot fold via
    // Case A and hoisting via Case B across an AND chain is forbidden.
    assert!(
        mixed_fn.blocks[0]
            .instructions
            .iter()
            .any(|i| matches!(i.kind, SelectedInstructionKind::SelectI64 { .. })),
        "mixed AND-inside-OR must refuse unsound Case B hoist of imm > 31"
    );
    assert_eq!(
        mixed_fn.blocks[0]
            .instructions
            .iter()
            .filter(|i| matches!(
                i.kind,
                SelectedInstructionKind::ConditionalCompareI64Immediate {
                    immediate: 13,
                    condition: selected_instructions::SelectI64Condition::Equal,
                    nzcv: 0,
                }
            ))
            .count(),
        1
    );
}

#[test]
fn aarch64_page_split_and_same_block_address_immediate_cse_preserve_guards() {
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ScalarType, ValueId,
    };

    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let ret_edge = EdgeId::new(1).unwrap();

    let build_fn = |target: NativeTarget, off_a: u32, off_b: u32, insert_call_between: bool| {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let addr_key = keys.address_offset.unwrap();
        let addr_row = env.constraint(addr_key).unwrap();
        let load64_key = keys.load64.unwrap();
        let load64_row = env.constraint(load64_key).unwrap();
        let store_key = keys.store.unwrap();
        let store_row = env.constraint(store_key).unwrap();
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let ret_row = env.constraint(keys.return_i64).unwrap();
        let call_key = keys.call_unit[0];
        let call_row = env.constraint(call_key).unwrap();
        let gpr_class = mat_row.operands[0].class;

        let mk_vreg = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
            id: VirtualRegisterId(id),
            scalar_type: u64_ty,
            class: gpr_class,
            origin,
            definition_site: None,
            entry_fixed_view: None,
        };
        let mk_inst = |id: u32,
                       kind: SelectedInstructionKind,
                       key: RegisterConstraintKey,
                       row: &register_model::RegisterInstructionConstraint,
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

        let mut instructions = vec![
            mk_inst(
                1,
                SelectedInstructionKind::AddressOffset { byte_offset: off_a },
                addr_key,
                addr_row,
                &[VirtualRegisterId(0), VirtualRegisterId(1)],
            ),
            mk_inst(
                2,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                load64_key,
                load64_row,
                &[VirtualRegisterId(1), VirtualRegisterId(2)],
            ),
            mk_inst(
                3,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(1),
                },
                keys.materialize_i64,
                mat_row,
                &[VirtualRegisterId(3)],
            ),
        ];
        if insert_call_between {
            instructions.push(mk_inst(
                4,
                SelectedInstructionKind::CallUnit {
                    target: selected_instructions::SelectedCallTarget::Machine(
                        MachineId::new(9).unwrap(),
                    ),
                },
                call_key,
                call_row,
                &[],
            ));
        }
        instructions.extend([
            mk_inst(
                5,
                SelectedInstructionKind::AddressOffset { byte_offset: off_b },
                addr_key,
                addr_row,
                &[VirtualRegisterId(0), VirtualRegisterId(4)],
            ),
            mk_inst(
                6,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(1),
                },
                keys.materialize_i64,
                mat_row,
                &[VirtualRegisterId(5)],
            ),
            mk_inst(
                7,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 1,
                },
                store_key,
                store_row,
                &[VirtualRegisterId(4), VirtualRegisterId(5)],
            ),
        ]);

        let func = SelectedFunction {
            contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                machine: MachineId::new(202).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                boundary_settlements: Vec::new(),
                memory_accesses: Vec::new(),
                virtual_registers: vec![
                    mk_vreg(
                        0,
                        VirtualRegisterOrigin::EntryParameter {
                            parameter_index: 0,
                            source_value: ValueId::new(1).unwrap(),
                        },
                    ),
                    mk_vreg(
                        1,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(1),
                            operand: 1,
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
                            operand: 0,
                        },
                    ),
                    mk_vreg(
                        4,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(5),
                            operand: 1,
                        },
                    ),
                    mk_vreg(
                        5,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(6),
                            operand: 0,
                        },
                    ),
                    mk_vreg(
                        6,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(4),
                            operand: 1,
                        },
                    ),
                ],
                structural_block_parameters: Vec::new(),
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions,
                terminator: SelectedTerminator::Return {
                    instruction: mk_inst(
                        8,
                        SelectedInstructionKind::ReturnScalar,
                        keys.return_i64,
                        ret_row,
                        &[VirtualRegisterId(3)],
                    ),
                    psi_return_edge: ret_edge,
                },
            }]),
        };
        (func, env)
    };

    // Positive (AArch64): `0x18008` (Load64) and `0x18010` (Store 1) both split to page
    // `0x18000` with low offsets `8` and `16`, and CSE then collapses both `AddressOffset(0x18000)`
    // and both `MaterializeI64(1)` into single definitions.
    let (mut arm_fn, arm_env) = build_fn(NativeTarget::macos_arm64(), 0x18008, 0x18010, false);
    assert!(super::address_cse::split_aarch64_large_address_offsets(
        &mut arm_fn,
        &arm_env
    ));
    assert!(super::address_cse::cse_same_block_address_offsets_and_immediates(&mut arm_fn));
    let kinds: Vec<_> = arm_fn.blocks[0]
        .instructions
        .iter()
        .map(|i| i.kind)
        .collect();
    assert_eq!(
        kinds,
        vec![
            SelectedInstructionKind::AddressOffset {
                byte_offset: 0x18000,
            },
            SelectedInstructionKind::Load64 { byte_offset: 8 },
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(1),
            },
            SelectedInstructionKind::Store {
                byte_offset: 16,
                byte_size: 1,
            },
        ]
    );
    // Store now reuses v1 (the single page base) and v3 (the single MaterializeI64(1)).
    assert_eq!(
        arm_fn.blocks[0].instructions[3].operands[0].virtual_register,
        VirtualRegisterId(1)
    );
    assert_eq!(
        arm_fn.blocks[0].instructions[3].operands[1].virtual_register,
        VirtualRegisterId(3)
    );

    // Negative 1 (AArch64): unaligned `0x18004` for `Load64` (scale 8) refuses page split,
    // while `0x18010` for `Store(1)` still splits cleanly.
    let (mut unaligned_fn, unaligned_env) =
        build_fn(NativeTarget::macos_arm64(), 0x18004, 0x18010, false);
    assert!(super::address_cse::split_aarch64_large_address_offsets(
        &mut unaligned_fn,
        &unaligned_env
    ));
    assert_eq!(
        unaligned_fn.blocks[0].instructions[0].kind,
        SelectedInstructionKind::AddressOffset {
            byte_offset: 0x18004,
        }
    );
    assert_eq!(
        unaligned_fn.blocks[0].instructions[1].kind,
        SelectedInstructionKind::Load64 { byte_offset: 0 }
    );

    // Negative 2 (AArch64): intervening call clears the CSE table so neither `AddressOffset`
    // nor `MaterializeI64` is extended across the call boundary.
    let (mut call_fn, call_env) = build_fn(NativeTarget::macos_arm64(), 0x18008, 0x18010, true);
    assert!(super::address_cse::split_aarch64_large_address_offsets(
        &mut call_fn,
        &call_env
    ));
    assert!(!super::address_cse::cse_same_block_address_offsets_and_immediates(&mut call_fn));

    // Negative 3 (x86-64): page split is AArch64-only; same-block CSE still deduplicates `MaterializeI64(1)`.
    let (mut x86_fn, x86_env) = build_fn(NativeTarget::linux_x64(), 0x18008, 0x18010, false);
    assert!(!super::address_cse::split_aarch64_large_address_offsets(
        &mut x86_fn,
        &x86_env
    ));
    assert!(super::address_cse::cse_same_block_address_offsets_and_immediates(&mut x86_fn));
    assert_eq!(
        x86_fn.blocks[0]
            .instructions
            .iter()
            .filter(|i| matches!(i.kind, SelectedInstructionKind::MaterializeI64 { .. }))
            .count(),
        1
    );
}

#[test]
fn fold_constant_branches_prunes_dead_outgoing_arguments_even_when_tail_call_shares_owner() {
    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let cmp_imm_key = keys.compare_i64_immediate;
        let cmp_imm_row = env.constraint(cmp_imm_key).unwrap();
        let br_row = env.constraint(keys.conditional_branch).unwrap();
        let frame_addr_key = keys.frame_address.unwrap();
        let frame_addr_row = env.constraint(frame_addr_key).unwrap();
        let call_key = keys.call_unit[0];
        let call_row = env.constraint(call_key).unwrap();
        let ret_row = env.constraint(keys.return_unit).unwrap();
        let gpr_class = mat_row.operands[0].class;
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let op7 = semantic_vocabulary::OperationId::new(7).unwrap();
        let out_slot = selected_instructions::OutgoingArgumentSlotId {
            invocation_site: semantic_vocabulary::InvocationSite::Operation(op7),
            argument_index: 1,
            role: selected_instructions::OutgoingArgumentSlotRole::ValueCopy,
        };
        let out_slot_desc = selected_instructions::SelectedOutgoingArgumentSlot {
            id: out_slot,
            byte_size: 48,
            alignment: 8,
            abi_stack_byte_offset: 0,
        };

        let mk_vreg = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
            id: VirtualRegisterId(id),
            scalar_type: u64_ty,
            class: gpr_class,
            origin,
            definition_site: None,
            entry_fixed_view: None,
        };
        let mk_inst = |id: u32,
                       kind: SelectedInstructionKind,
                       key: register_model::RegisterConstraintKey,
                       row: &register_model::RegisterInstructionConstraint,
                       ops: &[VirtualRegisterId]| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: (row
                .operands
                .iter()
                .zip(ops)
                .map(|(c, &v)| SelectedOperand {
                    operand: c.operand,
                    virtual_register: v,
                    access: c.access,
                    class: c.class,
                    fixed_view: c.fixed_view,
                    tied_to: c.tied_to,
                    early_clobber: c.early_clobber,
                })
                .collect::<Vec<_>>())
            .into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let mk_contract = |inst_id: u32, callee: u64| selected_instructions::SelectedCallContract {
            instruction: SelectedInstructionId(inst_id),
            owner: target_vocabulary::CallSiteOwner::Operation(op7),
            call: std::sync::Arc::new(target_vocabulary::LegalizedScalarCall {
                suspension_crossing: None,
                descriptor_origins: std::sync::Arc::from([]),
                access_bindings: std::sync::Arc::from([]),
                source: target_vocabulary::NativeCallOrigin::Authored,
                target: target_vocabulary::NativeCallTarget::Machine(
                    MachineId::new(callee).unwrap(),
                ),
                call_plan: calling_conventions::CallPlan {
                    policy: calling_conventions::CallingPolicy::MicrosoftX64,
                    parameters: Vec::new(),
                    result: None,
                    callback_materializations: Vec::new(),
                    ordinary_clobbers: Default::default(),
                    stack_alignment: 16,
                    shadow_bytes: 0,
                    entry_control: calling_conventions::EntryControl::CallReturn,
                },
                arguments: std::sync::Arc::from([]),
                result_placement: None,
                structural_result: None,
                claim_transfers: std::sync::Arc::from([]),
                requirement_obligations: std::sync::Arc::from([]),
                crash_continuations: std::sync::Arc::from([]),
            }),
            effect: operation_evidence::provenance::EffectLink {
                input: 0,
                output: 1,
            },
            ownership: std::sync::Arc::from([]),
            inline_path: selected_instructions::InlineCallPath::default().through(
                MachineId::new(1).unwrap(),
                semantic_vocabulary::OperationId::new(u64::from(inst_id) + 1).unwrap(),
                &Default::default(),
            ),
        };

        let build_case = |frame_addr_in_entry: bool| {
            let frame_addr_inst = mk_inst(
                4,
                SelectedInstructionKind::FrameAddress {
                    slot: selected_instructions::FrameStorageSlotId::Outgoing(out_slot),
                    byte_offset: 0,
                },
                frame_addr_key,
                frame_addr_row,
                &[VirtualRegisterId(1)],
            );
            let mut entry_insts = Vec::new();
            let mut dead_insts = Vec::new();
            if frame_addr_in_entry {
                entry_insts.push(frame_addr_inst);
            } else {
                dead_insts.push(frame_addr_inst);
            }
            entry_insts.push(mk_inst(
                0,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(0),
                },
                keys.materialize_i64,
                mat_row,
                &[VirtualRegisterId(0)],
            ));
            entry_insts.push(mk_inst(
                1,
                SelectedInstructionKind::CompareI64Immediate {
                    immediate: IntegerValue::Unsigned(0),
                },
                cmp_imm_key,
                cmp_imm_row,
                &[VirtualRegisterId(0)],
            ));
            dead_insts.push(mk_inst(
                5,
                SelectedInstructionKind::CallUnit {
                    target: selected_instructions::SelectedCallTarget::Machine(
                        MachineId::new(4).unwrap(),
                    ),
                },
                call_key,
                call_row,
                &[],
            ));
            SelectedFunction {
                contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                    machine: MachineId::new(2).unwrap(),
                    attachment: None,
                    provenance: Default::default(),
                    structural: None,
                    local_storage_slots: Vec::new(),
                    outgoing_arguments: vec![out_slot_desc.clone()],
                    calls: vec![mk_contract(3, 3), mk_contract(5, 4)],
                    normalized_foreign_calls: Vec::new(),
                    boundary_settlements: Vec::new(),
                    memory_accesses: Vec::new(),
                    virtual_registers: vec![
                        mk_vreg(
                            0,
                            VirtualRegisterOrigin::InstructionResult {
                                instruction: SelectedInstructionId(0),
                                source_value: ValueId::new(1).unwrap(),
                            },
                        ),
                        mk_vreg(
                            1,
                            VirtualRegisterOrigin::InstructionResult {
                                instruction: SelectedInstructionId(4),
                                source_value: ValueId::new(2).unwrap(),
                            },
                        ),
                    ],
                    structural_block_parameters: Vec::new(),
                }),
                entry_block: SelectedBlockId(0),
                blocks: SelectedBlocks::from(vec![
                    SelectedBlock {
                        id: SelectedBlockId(0),
                        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                        instructions: entry_insts,
                        terminator: SelectedTerminator::ConditionalBranchZero {
                            instruction: mk_inst(
                                2,
                                SelectedInstructionKind::ConditionalBranchZero,
                                keys.conditional_branch,
                                br_row,
                                &[],
                            ),
                            when_zero: selected_instructions::SelectedSuccessor {
                                role: SelectedSuccessorRole::Semantic,
                                psi_edge: Some(EdgeId::new(1).unwrap()),
                                block: SelectedBlockId(1),
                                source_target: BlockId::new(2).unwrap(),
                                bindings: Vec::new(),
                                structural_bindings: Vec::new(),
                                structural_case: None,
                                work: Vec::new(),
                            },
                            when_nonzero: selected_instructions::SelectedSuccessor {
                                role: SelectedSuccessorRole::Semantic,
                                psi_edge: Some(EdgeId::new(2).unwrap()),
                                block: SelectedBlockId(2),
                                source_target: BlockId::new(3).unwrap(),
                                bindings: Vec::new(),
                                structural_bindings: Vec::new(),
                                structural_case: None,
                                work: Vec::new(),
                            },
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(1),
                        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                        instructions: Vec::new(),
                        terminator: SelectedTerminator::TailCall {
                            instruction: mk_inst(
                                3,
                                SelectedInstructionKind::TailCall {
                                    target: selected_instructions::SelectedCallTarget::Machine(
                                        MachineId::new(3).unwrap(),
                                    ),
                                },
                                call_key,
                                call_row,
                                &[],
                            ),
                            psi_return_edge: EdgeId::new(3).unwrap(),
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(2),
                        origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                        instructions: dead_insts,
                        terminator: SelectedTerminator::Return {
                            instruction: mk_inst(
                                6,
                                SelectedInstructionKind::ReturnUnit,
                                keys.return_unit,
                                ret_row,
                                &[],
                            ),
                            psi_return_edge: EdgeId::new(4).unwrap(),
                        },
                    },
                ]),
            }
        };

        // Positive: dead block holds both FrameAddress(Outgoing) and CallUnit; surviving TailCall
        // shares the remapped Operation(7) owner. Folding must prune the dead block AND its
        // orphaned outgoing_arguments slot so frame layout does not reject !contains_call.
        let mut dead_in_branch = build_case(false);
        assert!(
            super::cleanup::fold_constant_branches(
                &mut dead_in_branch,
                &env,
                &keys,
                |_| false,
                false,
            ),
            "{target:?}: constant branch must fold"
        );
        assert_eq!(
            dead_in_branch.blocks.len(),
            2,
            "{target:?}: unreachable call block must be pruned"
        );
        assert_eq!(
            dead_in_branch.calls.len(),
            1,
            "{target:?}: only surviving TailCall contract should remain"
        );
        assert!(
            dead_in_branch.outgoing_arguments.is_empty(),
            "{target:?}: orphaned outgoing_arguments from pruned call must be removed even when a surviving TailCall shares its Operation owner"
        );

        // Negative guard: if a surviving block still references Outgoing(slot) and pruning the
        // dead block would leave zero non-tail calls, keep the dead block so frame layout stays valid.
        let mut escaped_outgoing = build_case(true);
        assert!(
            super::cleanup::fold_constant_branches(
                &mut escaped_outgoing,
                &env,
                &keys,
                |_| false,
                false,
            ),
            "{target:?}: branch still folds to jump"
        );
        assert_eq!(
            escaped_outgoing.blocks.len(),
            3,
            "{target:?}: must not drop sole non-tail call while a surviving block still addresses an outgoing slot"
        );
        assert_eq!(
            escaped_outgoing.outgoing_arguments.len(),
            1,
            "{target:?}: outgoing_arguments must remain intact when call block is retained"
        );
    }
}

#[test]
fn if_convert_local_slot_diamonds_emit_cset_csel_and_eliminate_stack_stlf_across_targets() {
    use selected_instructions::{
        SelectI64Condition, SelectedBlocks, SelectedInstructionProvenanceData,
        SelectedLocalStorageSlot, SelectedMemoryAccess, SelectedMemoryAccessOrigin,
        SelectedMemoryAccessRole, SelectedSuccessor, SelectedSuccessorRole,
    };
    use semantic_vocabulary::{ObligationId, OperationId, PlaceId};

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let gpr_class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
        let cmp_row = env.constraint(keys.compare_i64).unwrap();
        let cmp_imm_row = env.constraint(keys.compare_i64_immediate).unwrap();
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let br_row = env.constraint(keys.conditional_branch).unwrap();
        let jmp_row = env.constraint(keys.jump).unwrap();
        let ret_row = env.constraint(keys.return_i64).unwrap();
        let add_row = env.constraint(keys.add_i64).unwrap();
        let store64_key = keys.store64.unwrap();
        let store64_row = env.constraint(store64_key).unwrap();
        let load64_frame_key = keys.load64_frame.unwrap();
        let load64_frame_row = env.constraint(load64_frame_key).unwrap();
        let store32_frame_key = keys.store32_frame.unwrap();
        let store32_frame_row = env.constraint(store32_frame_key).unwrap();
        let load32_frame_key = keys.load32_frame.unwrap();
        let load32_frame_row = env.constraint(load32_frame_key).unwrap();
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let slot_a = LocalStorageSlotId::Structural {
            operation: OperationId::new(1).unwrap(),
            place: PlaceId::new(1).unwrap(),
        };
        let slot_b = LocalStorageSlotId::Structural {
            operation: OperationId::new(2).unwrap(),
            place: PlaceId::new(2).unwrap(),
        };
        let edge_t = EdgeId::new(1).unwrap();
        let edge_e = EdgeId::new(2).unwrap();
        let edge_j1 = EdgeId::new(3).unwrap();
        let edge_j2 = EdgeId::new(4).unwrap();
        let ret_edge = EdgeId::new(5).unwrap();

        let mk_vreg = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
            id: VirtualRegisterId(id),
            class: gpr_class,
            scalar_type: u64_ty,
            origin,
            definition_site: None,
            entry_fixed_view: None,
        };
        let mk_inst = |id: u32,
                       kind: SelectedInstructionKind,
                       key: register_model::RegisterConstraintKey,
                       row: &RegisterInstructionConstraint,
                       ops: &[VirtualRegisterId]| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: (ops
                .iter()
                .enumerate()
                .map(|(i, &v)| op_from(row, i, v))
                .collect::<Vec<_>>())
            .into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let mk_store = |id: u32,
                        kind: SelectedInstructionKind,
                        key: register_model::RegisterConstraintKey,
                        row: &RegisterInstructionConstraint,
                        val: VirtualRegisterId,
                        scratch: VirtualRegisterId| {
            let ops: Vec<VirtualRegisterId> = if row.operands.len() == 2 {
                vec![val, scratch]
            } else {
                vec![val]
            };
            mk_inst(id, kind, key, row, &ops)
        };
        let mk_succ = |edge: EdgeId, block: u32, src: u64| SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: Some(edge),
            block: SelectedBlockId(block),
            source_target: BlockId::new(src).unwrap(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        };
        let mk_mem = |inst_id: u32, slot: LocalStorageSlotId, write: bool, byte_count: u32| {
            SelectedMemoryAccess {
                instruction: SelectedInstructionId(inst_id),
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(1).unwrap()),
                place: PlaceId::new(1).unwrap(),
                byte_offset: 0,
                byte_count,
                role: if write {
                    SelectedMemoryAccessRole::WriteLocal { slot }
                } else {
                    SelectedMemoryAccessRole::ReadLocal { slot }
                },
            }
        };

        let run_if_convert_and_cleanup = |func: &mut SelectedFunction| -> bool {
            let changed = super::if_convert::if_convert_diamonds(func, &env, &keys, gpr_class);
            if changed {
                super::prune_dead_metadata(func);
                crate::selected_rewrites::cfg_cleanup::thread_trivial_jump_blocks(func);
                crate::selected_rewrites::cfg_cleanup::merge_single_predecessor_blocks(func);
                let slot_sizes: super::SlotMap<usize> = func
                    .local_storage_slots
                    .iter()
                    .map(|s| (s.id, s.byte_size as usize))
                    .collect();
                let multi_def = super::collect_multi_def_vregs(func);
                let sa = super::analyze_non_escaping_slots(func, &slot_sizes, &multi_def);
                super::dce_and_copy_prop(
                    func,
                    &slot_sizes,
                    &sa.non_escaping_slots,
                    &sa.structural_edge_read_slots,
                    |v| multi_def.contains(&v),
                    |_| false,
                );
                super::reconcile_memory_accesses_with(func, |_| None, |_| false);
                super::prune_dead_metadata(func);
            }
            changed
        };

        // 1. Positive (cset): `0`/`1` local-slot Store64 diamond collapses to
        //    `MaterializeBooleanI64LessThan` with 0 branches, 0 Store64, 0 Load64Frame.
        let mut cset_vregs = vec![
            mk_vreg(
                0,
                VirtualRegisterOrigin::EntryParameter {
                    parameter_index: 0,
                    source_value: ValueId::new(1).unwrap(),
                },
            ),
            mk_vreg(
                1,
                VirtualRegisterOrigin::EntryParameter {
                    parameter_index: 1,
                    source_value: ValueId::new(2).unwrap(),
                },
            ),
            mk_vreg(
                2,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(2),
                    source_value: ValueId::new(3).unwrap(),
                },
            ),
            mk_vreg(
                3,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(4),
                    source_value: ValueId::new(4).unwrap(),
                },
            ),
            mk_vreg(
                4,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(6),
                    source_value: ValueId::new(5).unwrap(),
                },
            ),
        ];
        if store64_row.operands.len() == 2 {
            cset_vregs.push(mk_vreg(
                5,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(3),
                    operand: 1,
                },
            ));
            cset_vregs.push(mk_vreg(
                6,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(5),
                    operand: 1,
                },
            ));
        }
        let mut cset_fn = SelectedFunction {
            contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                local_storage_slots: vec![SelectedLocalStorageSlot {
                    id: slot_a,
                    byte_size: 8,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(slot_a),
                }],
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                boundary_settlements: Vec::new(),
                memory_accesses: vec![
                    mk_mem(3, slot_a, true, 8),
                    mk_mem(5, slot_a, true, 8),
                    mk_mem(6, slot_a, false, 8),
                ],
                virtual_registers: cset_vregs,
                structural_block_parameters: Vec::new(),
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![mk_inst(
                        0,
                        SelectedInstructionKind::CompareI64,
                        keys.compare_i64,
                        cmp_row,
                        &[VirtualRegisterId(0), VirtualRegisterId(1)],
                    )],
                    terminator: SelectedTerminator::ConditionalBranchI64LessThan {
                        instruction: mk_inst(
                            1,
                            SelectedInstructionKind::ConditionalBranchI64LessThan,
                            keys.conditional_branch,
                            br_row,
                            &[],
                        ),
                        when_less: mk_succ(edge_t, 1, 2),
                        when_not_less: mk_succ(edge_e, 2, 3),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: vec![
                        mk_inst(
                            2,
                            SelectedInstructionKind::MaterializeI64 {
                                value: IntegerValue::Unsigned(1),
                            },
                            keys.materialize_i64,
                            mat_row,
                            &[VirtualRegisterId(2)],
                        ),
                        mk_store(
                            3,
                            SelectedInstructionKind::Store64 {
                                slot: FrameStorageSlotId::Local(slot_a),
                                byte_offset: 0,
                            },
                            store64_key,
                            store64_row,
                            VirtualRegisterId(2),
                            VirtualRegisterId(5),
                        ),
                    ],
                    terminator: SelectedTerminator::Jump {
                        instruction: mk_inst(
                            10,
                            SelectedInstructionKind::Jump,
                            keys.jump,
                            jmp_row,
                            &[],
                        ),
                        successor: mk_succ(edge_j1, 3, 4),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: vec![
                        mk_inst(
                            4,
                            SelectedInstructionKind::MaterializeI64 {
                                value: IntegerValue::Unsigned(0),
                            },
                            keys.materialize_i64,
                            mat_row,
                            &[VirtualRegisterId(3)],
                        ),
                        mk_store(
                            5,
                            SelectedInstructionKind::Store64 {
                                slot: FrameStorageSlotId::Local(slot_a),
                                byte_offset: 0,
                            },
                            store64_key,
                            store64_row,
                            VirtualRegisterId(3),
                            VirtualRegisterId(6),
                        ),
                    ],
                    terminator: SelectedTerminator::Jump {
                        instruction: mk_inst(
                            11,
                            SelectedInstructionKind::Jump,
                            keys.jump,
                            jmp_row,
                            &[],
                        ),
                        successor: mk_succ(edge_j2, 3, 4),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(3),
                    origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                    instructions: vec![mk_inst(
                        6,
                        SelectedInstructionKind::Load64Frame {
                            slot: FrameStorageSlotId::Local(slot_a),
                            byte_offset: 0,
                        },
                        load64_frame_key,
                        load64_frame_row,
                        &[VirtualRegisterId(4)],
                    )],
                    terminator: SelectedTerminator::Return {
                        instruction: mk_inst(
                            12,
                            SelectedInstructionKind::ReturnScalar,
                            keys.return_i64,
                            ret_row,
                            &[VirtualRegisterId(4)],
                        ),
                        psi_return_edge: ret_edge,
                    },
                },
            ]),
        };

        assert!(
            run_if_convert_and_cleanup(&mut cset_fn),
            "{target:?}: 0/1 local-slot diamond must if-convert"
        );
        assert_eq!(
            cset_fn.blocks.len(),
            1,
            "{target:?}: 0/1 local-slot diamond must collapse to a single block"
        );
        let cset_kinds: Vec<_> = cset_fn.blocks[0]
            .instructions
            .iter()
            .map(|i| i.kind)
            .collect();
        assert!(
            cset_kinds.contains(&SelectedInstructionKind::MaterializeBooleanI64LessThan),
            "{target:?}: 0/1 local-slot diamond must emit MaterializeBooleanI64LessThan (cset), got {cset_kinds:?}"
        );
        assert!(
            !cset_kinds.iter().any(|k| matches!(
                k,
                SelectedInstructionKind::Store64 { .. }
                    | SelectedInstructionKind::Load64Frame { .. }
                    | SelectedInstructionKind::MaterializeI64 { .. }
            )),
            "{target:?}: 0/1 local-slot diamond must eliminate stack store, load, and 0/1 constants, got {cset_kinds:?}"
        );

        // 2. Positive (csel): general `a`/`b` local-slot Store64 diamond collapses
        //    to `SelectI64(I64GreaterOrEqual)` with 0 branches, 0 Store64, 0 Load64Frame.
        let mut csel_vregs = vec![
            mk_vreg(
                0,
                VirtualRegisterOrigin::EntryParameter {
                    parameter_index: 0,
                    source_value: ValueId::new(1).unwrap(),
                },
            ),
            mk_vreg(
                1,
                VirtualRegisterOrigin::EntryParameter {
                    parameter_index: 1,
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
        ];
        if store64_row.operands.len() == 2 {
            csel_vregs.push(mk_vreg(
                3,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(2),
                    operand: 1,
                },
            ));
            csel_vregs.push(mk_vreg(
                4,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(3),
                    operand: 1,
                },
            ));
        }
        let mut csel_fn = SelectedFunction {
            contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                local_storage_slots: vec![SelectedLocalStorageSlot {
                    id: slot_a,
                    byte_size: 8,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(slot_a),
                }],
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                boundary_settlements: Vec::new(),
                memory_accesses: vec![
                    mk_mem(2, slot_a, true, 8),
                    mk_mem(3, slot_a, true, 8),
                    mk_mem(4, slot_a, false, 8),
                ],
                virtual_registers: csel_vregs,
                structural_block_parameters: Vec::new(),
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![mk_inst(
                        0,
                        SelectedInstructionKind::CompareI64Immediate {
                            immediate: IntegerValue::Signed(0x800),
                        },
                        keys.compare_i64_immediate,
                        cmp_imm_row,
                        &[VirtualRegisterId(0)],
                    )],
                    terminator: SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
                        instruction: mk_inst(
                            1,
                            SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual,
                            keys.conditional_branch,
                            br_row,
                            &[],
                        ),
                        when_not_less: mk_succ(edge_t, 1, 2),
                        when_less: mk_succ(edge_e, 2, 3),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: vec![mk_store(
                        2,
                        SelectedInstructionKind::Store64 {
                            slot: FrameStorageSlotId::Local(slot_a),
                            byte_offset: 0,
                        },
                        store64_key,
                        store64_row,
                        VirtualRegisterId(1),
                        VirtualRegisterId(3),
                    )],
                    terminator: SelectedTerminator::Jump {
                        instruction: mk_inst(
                            10,
                            SelectedInstructionKind::Jump,
                            keys.jump,
                            jmp_row,
                            &[],
                        ),
                        successor: mk_succ(edge_j1, 3, 4),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: vec![mk_store(
                        3,
                        SelectedInstructionKind::Store64 {
                            slot: FrameStorageSlotId::Local(slot_a),
                            byte_offset: 0,
                        },
                        store64_key,
                        store64_row,
                        VirtualRegisterId(0),
                        VirtualRegisterId(4),
                    )],
                    terminator: SelectedTerminator::Jump {
                        instruction: mk_inst(
                            11,
                            SelectedInstructionKind::Jump,
                            keys.jump,
                            jmp_row,
                            &[],
                        ),
                        successor: mk_succ(edge_j2, 3, 4),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(3),
                    origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                    instructions: vec![mk_inst(
                        4,
                        SelectedInstructionKind::Load64Frame {
                            slot: FrameStorageSlotId::Local(slot_a),
                            byte_offset: 0,
                        },
                        load64_frame_key,
                        load64_frame_row,
                        &[VirtualRegisterId(2)],
                    )],
                    terminator: SelectedTerminator::Return {
                        instruction: mk_inst(
                            12,
                            SelectedInstructionKind::ReturnScalar,
                            keys.return_i64,
                            ret_row,
                            &[VirtualRegisterId(2)],
                        ),
                        psi_return_edge: ret_edge,
                    },
                },
            ]),
        };

        assert!(
            run_if_convert_and_cleanup(&mut csel_fn),
            "{target:?}: general a/b local-slot diamond must if-convert"
        );
        assert_eq!(
            csel_fn.blocks.len(),
            1,
            "{target:?}: general a/b local-slot diamond must collapse to a single block"
        );
        let csel_kinds: Vec<_> = csel_fn.blocks[0]
            .instructions
            .iter()
            .map(|i| i.kind)
            .collect();
        assert!(
            csel_kinds.contains(&SelectedInstructionKind::SelectI64 {
                condition: SelectI64Condition::I64GreaterOrEqual
            }),
            "{target:?}: general a/b local-slot diamond must emit SelectI64(I64GreaterOrEqual), got {csel_kinds:?}"
        );
        assert!(
            !csel_kinds.iter().any(|k| matches!(
                k,
                SelectedInstructionKind::Store64 { .. }
                    | SelectedInstructionKind::Load64Frame { .. }
            )),
            "{target:?}: general a/b local-slot diamond must eliminate stack store and load, got {csel_kinds:?}"
        );

        // 3. Positive (Store32Frame): matching narrow local-slot store sinks past
        //    the join with SelectI64 and 0 branches, preserving Load32Frame zero-extension.
        let mut s32_vregs = vec![
            mk_vreg(
                0,
                VirtualRegisterOrigin::EntryParameter {
                    parameter_index: 0,
                    source_value: ValueId::new(1).unwrap(),
                },
            ),
            mk_vreg(
                1,
                VirtualRegisterOrigin::EntryParameter {
                    parameter_index: 1,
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
        ];
        if store32_frame_row.operands.len() == 2 {
            s32_vregs.push(mk_vreg(
                3,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(2),
                    operand: 1,
                },
            ));
            s32_vregs.push(mk_vreg(
                4,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(3),
                    operand: 1,
                },
            ));
        }
        let mut s32_fn = SelectedFunction {
            contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                local_storage_slots: vec![SelectedLocalStorageSlot {
                    id: slot_a,
                    byte_size: 4,
                    alignment: 4,
                    reason: selected_instructions::StackSlotReason::for_test_slot(slot_a),
                }],
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                boundary_settlements: Vec::new(),
                memory_accesses: vec![
                    mk_mem(2, slot_a, true, 4),
                    mk_mem(3, slot_a, true, 4),
                    mk_mem(4, slot_a, false, 4),
                ],
                virtual_registers: s32_vregs,
                structural_block_parameters: Vec::new(),
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![mk_inst(
                        0,
                        SelectedInstructionKind::CompareI64,
                        keys.compare_i64,
                        cmp_row,
                        &[VirtualRegisterId(0), VirtualRegisterId(1)],
                    )],
                    terminator: SelectedTerminator::ConditionalBranchI64LessThan {
                        instruction: mk_inst(
                            1,
                            SelectedInstructionKind::ConditionalBranchI64LessThan,
                            keys.conditional_branch,
                            br_row,
                            &[],
                        ),
                        when_less: mk_succ(edge_t, 1, 2),
                        when_not_less: mk_succ(edge_e, 2, 3),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: vec![mk_store(
                        2,
                        SelectedInstructionKind::Store32Frame {
                            slot: FrameStorageSlotId::Local(slot_a),
                            byte_offset: 0,
                        },
                        store32_frame_key,
                        store32_frame_row,
                        VirtualRegisterId(0),
                        VirtualRegisterId(3),
                    )],
                    terminator: SelectedTerminator::Jump {
                        instruction: mk_inst(
                            10,
                            SelectedInstructionKind::Jump,
                            keys.jump,
                            jmp_row,
                            &[],
                        ),
                        successor: mk_succ(edge_j1, 3, 4),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: vec![mk_store(
                        3,
                        SelectedInstructionKind::Store32Frame {
                            slot: FrameStorageSlotId::Local(slot_a),
                            byte_offset: 0,
                        },
                        store32_frame_key,
                        store32_frame_row,
                        VirtualRegisterId(1),
                        VirtualRegisterId(4),
                    )],
                    terminator: SelectedTerminator::Jump {
                        instruction: mk_inst(
                            11,
                            SelectedInstructionKind::Jump,
                            keys.jump,
                            jmp_row,
                            &[],
                        ),
                        successor: mk_succ(edge_j2, 3, 4),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(3),
                    origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                    instructions: vec![mk_inst(
                        4,
                        SelectedInstructionKind::Load32Frame {
                            slot: FrameStorageSlotId::Local(slot_a),
                            byte_offset: 0,
                        },
                        load32_frame_key,
                        load32_frame_row,
                        &[VirtualRegisterId(2)],
                    )],
                    terminator: SelectedTerminator::Return {
                        instruction: mk_inst(
                            12,
                            SelectedInstructionKind::ReturnScalar,
                            keys.return_i64,
                            ret_row,
                            &[VirtualRegisterId(2)],
                        ),
                        psi_return_edge: ret_edge,
                    },
                },
            ]),
        };

        assert!(
            run_if_convert_and_cleanup(&mut s32_fn),
            "{target:?}: Store32Frame local-slot diamond must if-convert"
        );
        assert_eq!(s32_fn.blocks.len(), 1);
        let s32_kinds: Vec<_> = s32_fn.blocks[0]
            .instructions
            .iter()
            .map(|i| i.kind)
            .collect();
        assert!(
            s32_kinds.contains(&SelectedInstructionKind::SelectI64 {
                condition: SelectI64Condition::I64LessThan
            }),
            "{target:?}: Store32Frame diamond must emit SelectI64, got {s32_kinds:?}"
        );
        assert_eq!(
            s32_kinds
                .iter()
                .filter(|k| matches!(k, SelectedInstructionKind::Store32Frame { .. }))
                .count(),
            1,
            "{target:?}: Store32Frame diamond must sink to a single Store32Frame, got {s32_kinds:?}"
        );

        // 4. Negative twin 1: arms storing to DIFFERENT local slots must NOT if-convert.
        let mut diff_slot_fn = {
            let mut vregs = vec![
                mk_vreg(
                    0,
                    VirtualRegisterOrigin::EntryParameter {
                        parameter_index: 0,
                        source_value: ValueId::new(1).unwrap(),
                    },
                ),
                mk_vreg(
                    1,
                    VirtualRegisterOrigin::EntryParameter {
                        parameter_index: 1,
                        source_value: ValueId::new(2).unwrap(),
                    },
                ),
            ];
            if store64_row.operands.len() == 2 {
                vregs.push(mk_vreg(
                    3,
                    VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(2),
                        operand: 1,
                    },
                ));
                vregs.push(mk_vreg(
                    4,
                    VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(3),
                        operand: 1,
                    },
                ));
            }
            SelectedFunction {
                contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: Default::default(),
                    structural: None,
                    local_storage_slots: vec![
                        SelectedLocalStorageSlot {
                            id: slot_a,
                            byte_size: 8,
                            alignment: 8,
                            reason: selected_instructions::StackSlotReason::for_test_slot(slot_a),
                        },
                        SelectedLocalStorageSlot {
                            id: slot_b,
                            byte_size: 8,
                            alignment: 8,
                            reason: selected_instructions::StackSlotReason::for_test_slot(slot_b),
                        },
                    ],
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    boundary_settlements: Vec::new(),
                    memory_accesses: vec![mk_mem(2, slot_a, true, 8), mk_mem(3, slot_b, true, 8)],
                    virtual_registers: vregs,
                    structural_block_parameters: Vec::new(),
                }),
                entry_block: SelectedBlockId(0),
                blocks: SelectedBlocks::from(vec![
                    SelectedBlock {
                        id: SelectedBlockId(0),
                        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                        instructions: vec![mk_inst(
                            0,
                            SelectedInstructionKind::CompareI64,
                            keys.compare_i64,
                            cmp_row,
                            &[VirtualRegisterId(0), VirtualRegisterId(1)],
                        )],
                        terminator: SelectedTerminator::ConditionalBranchI64LessThan {
                            instruction: mk_inst(
                                1,
                                SelectedInstructionKind::ConditionalBranchI64LessThan,
                                keys.conditional_branch,
                                br_row,
                                &[],
                            ),
                            when_less: mk_succ(edge_t, 1, 2),
                            when_not_less: mk_succ(edge_e, 2, 3),
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(1),
                        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                        instructions: vec![mk_store(
                            2,
                            SelectedInstructionKind::Store64 {
                                slot: FrameStorageSlotId::Local(slot_a),
                                byte_offset: 0,
                            },
                            store64_key,
                            store64_row,
                            VirtualRegisterId(0),
                            VirtualRegisterId(3),
                        )],
                        terminator: SelectedTerminator::Jump {
                            instruction: mk_inst(
                                10,
                                SelectedInstructionKind::Jump,
                                keys.jump,
                                jmp_row,
                                &[],
                            ),
                            successor: mk_succ(edge_j1, 3, 4),
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(2),
                        origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                        instructions: vec![mk_store(
                            3,
                            SelectedInstructionKind::Store64 {
                                slot: FrameStorageSlotId::Local(slot_b),
                                byte_offset: 0,
                            },
                            store64_key,
                            store64_row,
                            VirtualRegisterId(1),
                            VirtualRegisterId(4),
                        )],
                        terminator: SelectedTerminator::Jump {
                            instruction: mk_inst(
                                11,
                                SelectedInstructionKind::Jump,
                                keys.jump,
                                jmp_row,
                                &[],
                            ),
                            successor: mk_succ(edge_j2, 3, 4),
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(3),
                        origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                        instructions: Vec::new(),
                        terminator: SelectedTerminator::Return {
                            instruction: mk_inst(
                                12,
                                SelectedInstructionKind::ReturnScalar,
                                keys.return_i64,
                                ret_row,
                                &[VirtualRegisterId(0)],
                            ),
                            psi_return_edge: ret_edge,
                        },
                    },
                ]),
            }
        };
        assert!(
            !super::if_convert::if_convert_diamonds(&mut diff_slot_fn, &env, &keys, gpr_class),
            "{target:?}: arms storing to different local slots must NOT if-convert"
        );

        // 5. Negative twin 2: arm containing an obligated/trapping op before Store64
        //    must NOT if-convert.
        let obligation = ObligationId::new(1).unwrap();
        let mut trap_add = mk_inst(
            2,
            SelectedInstructionKind::ExactAddI64 {
                obligation,
                accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes(
                    [1; 32],
                ),
            },
            keys.add_i64,
            add_row,
            &[
                VirtualRegisterId(0),
                VirtualRegisterId(1),
                VirtualRegisterId(2),
            ],
        );
        trap_add.provenance =
            SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
                obligations: vec![obligation],
                ..Default::default()
            });
        let mut trap_vregs = vec![
            mk_vreg(
                0,
                VirtualRegisterOrigin::EntryParameter {
                    parameter_index: 0,
                    source_value: ValueId::new(1).unwrap(),
                },
            ),
            mk_vreg(
                1,
                VirtualRegisterOrigin::EntryParameter {
                    parameter_index: 1,
                    source_value: ValueId::new(2).unwrap(),
                },
            ),
            mk_vreg(
                2,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(2),
                    source_value: ValueId::new(3).unwrap(),
                },
            ),
        ];
        if store64_row.operands.len() == 2 {
            trap_vregs.push(mk_vreg(
                3,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(3),
                    operand: 1,
                },
            ));
            trap_vregs.push(mk_vreg(
                4,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(4),
                    operand: 1,
                },
            ));
        }
        let mut trap_fn = SelectedFunction {
            contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                local_storage_slots: vec![SelectedLocalStorageSlot {
                    id: slot_a,
                    byte_size: 8,
                    alignment: 8,
                    reason: selected_instructions::StackSlotReason::for_test_slot(slot_a),
                }],
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                boundary_settlements: Vec::new(),
                memory_accesses: vec![mk_mem(3, slot_a, true, 8), mk_mem(4, slot_a, true, 8)],
                virtual_registers: trap_vregs,
                structural_block_parameters: Vec::new(),
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![mk_inst(
                        0,
                        SelectedInstructionKind::CompareI64,
                        keys.compare_i64,
                        cmp_row,
                        &[VirtualRegisterId(0), VirtualRegisterId(1)],
                    )],
                    terminator: SelectedTerminator::ConditionalBranchI64LessThan {
                        instruction: mk_inst(
                            1,
                            SelectedInstructionKind::ConditionalBranchI64LessThan,
                            keys.conditional_branch,
                            br_row,
                            &[],
                        ),
                        when_less: mk_succ(edge_t, 1, 2),
                        when_not_less: mk_succ(edge_e, 2, 3),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: vec![
                        trap_add,
                        mk_store(
                            3,
                            SelectedInstructionKind::Store64 {
                                slot: FrameStorageSlotId::Local(slot_a),
                                byte_offset: 0,
                            },
                            store64_key,
                            store64_row,
                            VirtualRegisterId(2),
                            VirtualRegisterId(3),
                        ),
                    ],
                    terminator: SelectedTerminator::Jump {
                        instruction: mk_inst(
                            10,
                            SelectedInstructionKind::Jump,
                            keys.jump,
                            jmp_row,
                            &[],
                        ),
                        successor: mk_succ(edge_j1, 3, 4),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: vec![mk_store(
                        4,
                        SelectedInstructionKind::Store64 {
                            slot: FrameStorageSlotId::Local(slot_a),
                            byte_offset: 0,
                        },
                        store64_key,
                        store64_row,
                        VirtualRegisterId(1),
                        VirtualRegisterId(4),
                    )],
                    terminator: SelectedTerminator::Jump {
                        instruction: mk_inst(
                            11,
                            SelectedInstructionKind::Jump,
                            keys.jump,
                            jmp_row,
                            &[],
                        ),
                        successor: mk_succ(edge_j2, 3, 4),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(3),
                    origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: mk_inst(
                            12,
                            SelectedInstructionKind::ReturnScalar,
                            keys.return_i64,
                            ret_row,
                            &[VirtualRegisterId(0)],
                        ),
                        psi_return_edge: ret_edge,
                    },
                },
            ]),
        };
        assert!(
            !super::if_convert::if_convert_diamonds(&mut trap_fn, &env, &keys, gpr_class),
            "{target:?}: arm with obligated/trapping ExactAddI64 before Store64 must NOT if-convert"
        );
    }
}

#[test]
fn if_convert_local_slot_bool_chain_to_ccmp_and_flag_reuse_imm1_across_targets() {
    use selected_instructions::{
        SelectedBlocks, SelectedLocalStorageSlot, SelectedMemoryAccess, SelectedMemoryAccessOrigin,
        SelectedMemoryAccessRole, SelectedSuccessor, SelectedSuccessorRole,
    };
    use semantic_vocabulary::{OperationId, PlaceId};

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let gpr_class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
        let cmp_row = env.constraint(keys.compare_i64).unwrap();
        let cmp_imm_row = env.constraint(keys.compare_i64_immediate).unwrap();
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let mat_bool_row = env.constraint(keys.materialize_boolean).unwrap();
        let br_row = env.constraint(keys.conditional_branch).unwrap();
        let jmp_row = env.constraint(keys.jump).unwrap();
        let ret_row = env.constraint(keys.return_i64).unwrap();
        let add_row = env.constraint(keys.add_i64).unwrap();
        let store64_key = keys.store64.unwrap();
        let store64_row = env.constraint(store64_key).unwrap();
        let load64_frame_key = keys.load64_frame.unwrap();
        let load64_frame_row = env.constraint(load64_frame_key).unwrap();
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        let slot_a = LocalStorageSlotId::Structural {
            operation: OperationId::new(10).unwrap(),
            place: PlaceId::new(10).unwrap(),
        };
        let slot_b = LocalStorageSlotId::Structural {
            operation: OperationId::new(11).unwrap(),
            place: PlaceId::new(11).unwrap(),
        };
        let mk_vreg = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
            id: VirtualRegisterId(id),
            class: gpr_class,
            scalar_type: u64_ty,
            origin,
            definition_site: None,
            entry_fixed_view: None,
        };
        let mk_inst = |id: u32,
                       kind: SelectedInstructionKind,
                       key: register_model::RegisterConstraintKey,
                       row: &RegisterInstructionConstraint,
                       ops: &[VirtualRegisterId]| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: (ops
                .iter()
                .enumerate()
                .map(|(i, &v)| op_from(row, i, v))
                .collect::<Vec<_>>())
            .into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let mk_store = |id: u32,
                        slot: LocalStorageSlotId,
                        val: VirtualRegisterId,
                        scratch: VirtualRegisterId| {
            let ops: Vec<VirtualRegisterId> = if store64_row.operands.len() == 2 {
                vec![val, scratch]
            } else {
                vec![val]
            };
            mk_inst(
                id,
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                store64_key,
                store64_row,
                &ops,
            )
        };
        let mk_succ = |edge_id: u64, block: u32, src: u64| SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: Some(EdgeId::new(edge_id).unwrap()),
            block: SelectedBlockId(block),
            source_target: BlockId::new(src).unwrap(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        };
        let mk_mem = |inst_id: u32, slot: LocalStorageSlotId, write: bool| SelectedMemoryAccess {
            instruction: SelectedInstructionId(inst_id),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(10).unwrap()),
            place: PlaceId::new(10).unwrap(),
            byte_offset: 0,
            byte_count: 8,
            role: if write {
                SelectedMemoryAccessRole::WriteLocal { slot }
            } else {
                SelectedMemoryAccessRole::ReadLocal { slot }
            },
        };

        // 1. Positive: 4-condition short-circuit OR chain (`x == 32 || x == 9 || x == 13 || x == 10`)
        //    storing `1`/`0` to `slot_a`, where `Join` first reads an unrelated `slot_b` and then
        //    reloads `slot_a`. Iterated `if_convert_diamonds` + `ccmp::fold_select_chains_to_ccmp`
        //    + `dce_and_copy_prop` collapses all 10 blocks into 1 block, forwards `slot_a`'s reload
        //    past `slot_b`'s load, deletes `Store64(slot_a)`, and on AArch64 emits
        //    `cmp #32; ccmp #9; ccmp #13; ccmp #10; cset eq` (after hoisting 32 > 31).
        let build_chain_fn = |clobber_in_join: bool| {
            let mut vregs = vec![
                mk_vreg(
                    0,
                    VirtualRegisterOrigin::EntryParameter {
                        parameter_index: 0,
                        source_value: ValueId::new(1).unwrap(),
                    },
                ),
                mk_vreg(
                    1,
                    VirtualRegisterOrigin::EntryParameter {
                        parameter_index: 1,
                        source_value: ValueId::new(2).unwrap(),
                    },
                ),
                mk_vreg(
                    2,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(10),
                        source_value: ValueId::new(3).unwrap(),
                    },
                ),
                mk_vreg(
                    3,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(12),
                        source_value: ValueId::new(4).unwrap(),
                    },
                ),
                mk_vreg(
                    4,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(14),
                        source_value: ValueId::new(5).unwrap(),
                    },
                ),
                mk_vreg(
                    5,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(16),
                        source_value: ValueId::new(6).unwrap(),
                    },
                ),
                mk_vreg(
                    6,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(18),
                        source_value: ValueId::new(7).unwrap(),
                    },
                ),
                mk_vreg(
                    7,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(20),
                        source_value: ValueId::new(8).unwrap(),
                    },
                ),
                mk_vreg(
                    8,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(21),
                        source_value: ValueId::new(9).unwrap(),
                    },
                ),
                mk_vreg(
                    9,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(22),
                        source_value: ValueId::new(10).unwrap(),
                    },
                ),
            ];
            let mut mems = vec![
                mk_mem(11, slot_a, true),
                mk_mem(13, slot_a, true),
                mk_mem(15, slot_a, true),
                mk_mem(17, slot_a, true),
                mk_mem(19, slot_a, true),
                mk_mem(20, slot_b, !clobber_in_join),
                mk_mem(21, slot_a, false),
            ];
            if store64_row.operands.len() == 2 {
                for (id, st_inst) in [(100, 11), (101, 13), (102, 15), (103, 17), (104, 19)] {
                    vregs.push(mk_vreg(
                        id,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(st_inst),
                            operand: 1,
                        },
                    ));
                }
                if clobber_in_join {
                    vregs.push(mk_vreg(
                        105,
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(20),
                            operand: 1,
                        },
                    ));
                }
            }
            if clobber_in_join {
                mems[5] = mk_mem(20, slot_a, true);
            }
            let join_insts = if clobber_in_join {
                vec![
                    mk_store(20, slot_a, VirtualRegisterId(1), VirtualRegisterId(105)),
                    mk_inst(
                        21,
                        SelectedInstructionKind::Load64Frame {
                            slot: FrameStorageSlotId::Local(slot_a),
                            byte_offset: 0,
                        },
                        load64_frame_key,
                        load64_frame_row,
                        &[VirtualRegisterId(8)],
                    ),
                    mk_inst(
                        22,
                        SelectedInstructionKind::WrappingAddI64,
                        keys.add_i64,
                        add_row,
                        &[
                            VirtualRegisterId(8),
                            VirtualRegisterId(1),
                            VirtualRegisterId(9),
                        ],
                    ),
                ]
            } else {
                vec![
                    mk_inst(
                        20,
                        SelectedInstructionKind::Load64Frame {
                            slot: FrameStorageSlotId::Local(slot_b),
                            byte_offset: 0,
                        },
                        load64_frame_key,
                        load64_frame_row,
                        &[VirtualRegisterId(7)],
                    ),
                    mk_inst(
                        21,
                        SelectedInstructionKind::Load64Frame {
                            slot: FrameStorageSlotId::Local(slot_a),
                            byte_offset: 0,
                        },
                        load64_frame_key,
                        load64_frame_row,
                        &[VirtualRegisterId(8)],
                    ),
                    mk_inst(
                        22,
                        SelectedInstructionKind::WrappingAddI64,
                        keys.add_i64,
                        add_row,
                        &[
                            VirtualRegisterId(8),
                            VirtualRegisterId(7),
                            VirtualRegisterId(9),
                        ],
                    ),
                ]
            };

            let mk_cmp_imm_block = |blk_id: u32,
                                    src_blk: u64,
                                    cmp_id: u32,
                                    br_id: u32,
                                    imm: u128,
                                    t_blk: u32,
                                    f_blk: u32,
                                    e_t: u64,
                                    e_f: u64| {
                SelectedBlock {
                    id: SelectedBlockId(blk_id),
                    origin: SelectedBlockOrigin::Source(BlockId::new(src_blk).unwrap()),
                    instructions: vec![mk_inst(
                        cmp_id,
                        SelectedInstructionKind::CompareI64Immediate {
                            immediate: IntegerValue::Unsigned(imm),
                        },
                        keys.compare_i64_immediate,
                        cmp_imm_row,
                        &[VirtualRegisterId(0)],
                    )],
                    terminator: SelectedTerminator::ConditionalBranchZero {
                        instruction: mk_inst(
                            br_id,
                            SelectedInstructionKind::ConditionalBranchZero,
                            keys.conditional_branch,
                            br_row,
                            &[],
                        ),
                        when_zero: mk_succ(e_t, t_blk, (t_blk + 1) as u64),
                        when_nonzero: mk_succ(e_f, f_blk, (f_blk + 1) as u64),
                    },
                }
            };
            let mk_store_const_block = |blk_id: u32,
                                        mat_id: u32,
                                        st_id: u32,
                                        jmp_id: u32,
                                        val: u128,
                                        dst_v: u32,
                                        scratch_v: u32,
                                        edge_id: u64| {
                SelectedBlock {
                    id: SelectedBlockId(blk_id),
                    origin: SelectedBlockOrigin::Source(BlockId::new((blk_id + 1) as u64).unwrap()),
                    instructions: vec![
                        mk_inst(
                            mat_id,
                            SelectedInstructionKind::MaterializeI64 {
                                value: IntegerValue::Unsigned(val),
                            },
                            keys.materialize_i64,
                            mat_row,
                            &[VirtualRegisterId(dst_v)],
                        ),
                        mk_store(
                            st_id,
                            slot_a,
                            VirtualRegisterId(dst_v),
                            VirtualRegisterId(scratch_v),
                        ),
                    ],
                    terminator: SelectedTerminator::Jump {
                        instruction: mk_inst(
                            jmp_id,
                            SelectedInstructionKind::Jump,
                            keys.jump,
                            jmp_row,
                            &[],
                        ),
                        successor: mk_succ(edge_id, 9, 10),
                    },
                }
            };

            SelectedFunction {
                contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: Default::default(),
                    structural: None,
                    local_storage_slots: vec![
                        SelectedLocalStorageSlot {
                            id: slot_a,
                            byte_size: 8,
                            alignment: 8,
                            reason: selected_instructions::StackSlotReason::for_test_slot(slot_a),
                        },
                        SelectedLocalStorageSlot {
                            id: slot_b,
                            byte_size: 8,
                            alignment: 8,
                            reason: selected_instructions::StackSlotReason::for_test_slot(slot_b),
                        },
                    ],
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    boundary_settlements: Vec::new(),
                    memory_accesses: mems,
                    virtual_registers: vregs,
                    structural_block_parameters: Vec::new(),
                }),
                entry_block: SelectedBlockId(0),
                blocks: SelectedBlocks::from(vec![
                    mk_cmp_imm_block(0, 1, 0, 1, 32, 4, 1, 1, 2),
                    mk_cmp_imm_block(1, 2, 2, 3, 9, 5, 2, 3, 4),
                    mk_cmp_imm_block(2, 3, 4, 5, 13, 6, 3, 5, 6),
                    mk_cmp_imm_block(3, 4, 6, 7, 10, 7, 8, 7, 8),
                    mk_store_const_block(4, 10, 11, 30, 1, 2, 100, 9),
                    mk_store_const_block(5, 12, 13, 31, 1, 3, 101, 10),
                    mk_store_const_block(6, 14, 15, 32, 1, 4, 102, 11),
                    mk_store_const_block(7, 16, 17, 33, 1, 5, 103, 12),
                    mk_store_const_block(8, 18, 19, 34, 0, 6, 104, 13),
                    SelectedBlock {
                        id: SelectedBlockId(9),
                        origin: SelectedBlockOrigin::Source(BlockId::new(10).unwrap()),
                        instructions: join_insts,
                        terminator: SelectedTerminator::Return {
                            instruction: mk_inst(
                                23,
                                SelectedInstructionKind::ReturnScalar,
                                keys.return_i64,
                                ret_row,
                                &[VirtualRegisterId(9)],
                            ),
                            psi_return_edge: EdgeId::new(14).unwrap(),
                        },
                    },
                ]),
            }
        };

        let run_full_chain = |func: &mut SelectedFunction| {
            for _ in 0..6 {
                if !super::if_convert::if_convert_diamonds(func, &env, &keys, gpr_class) {
                    break;
                }
                super::prune_dead_metadata(func);
                crate::selected_rewrites::cfg_cleanup::thread_trivial_jump_blocks(func);
                crate::selected_rewrites::cfg_cleanup::merge_single_predecessor_blocks(func);
            }
            super::if_convert::fold_select_flag_reuse(func, &env, &keys);
            if super::ccmp::fold_select_chains_to_ccmp(func, &env, &keys) {
                super::if_convert::fold_select_flag_reuse(func, &env, &keys);
            }
            let slot_sizes: super::SlotMap<usize> = func
                .local_storage_slots
                .iter()
                .map(|s| (s.id, s.byte_size as usize))
                .collect();
            let multi_def = super::collect_multi_def_vregs(func);
            let sa = super::analyze_non_escaping_slots(func, &slot_sizes, &multi_def);
            super::dce_and_copy_prop(
                func,
                &slot_sizes,
                &sa.non_escaping_slots,
                &sa.structural_edge_read_slots,
                |v| multi_def.contains(&v),
                |_| false,
            );
            super::reconcile_memory_accesses_with(func, |_| None, |_| false);
            super::prune_dead_metadata(func);
            super::renumber_function(func);
        };

        let mut chain_fn = build_chain_fn(false);
        run_full_chain(&mut chain_fn);
        assert_eq!(
            selected_instructions::verify_selected_function_invariants(&chain_fn),
            Ok(())
        );
        assert_eq!(
            chain_fn.blocks.len(),
            1,
            "{target:?}: 4-condition local-slot OR chain must collapse to 1 branchless block"
        );
        let chain_kinds: Vec<_> = chain_fn.blocks[0]
            .instructions
            .iter()
            .map(|i| i.kind)
            .collect();
        assert!(
            !chain_kinds
                .iter()
                .any(|k| matches!(k, SelectedInstructionKind::Store64 { .. })),
            "{target:?}: dead local Store64(slot_a) must be eliminated after forwarding past Load64Frame(slot_b), got {chain_kinds:?}"
        );
        assert_eq!(
            chain_kinds
                .iter()
                .filter(|k| matches!(k, SelectedInstructionKind::Load64Frame { .. }))
                .count(),
            1,
            "{target:?}: only unrelated Load64Frame(slot_b) should remain, got {chain_kinds:?}"
        );
        if target == NativeTarget::macos_arm64() {
            assert_eq!(
                chain_kinds
                    .iter()
                    .filter(|k| matches!(
                        k,
                        SelectedInstructionKind::ConditionalCompareI64Immediate { .. }
                    ))
                    .count(),
                3,
                "macos_arm64: 4-condition OR slot chain must collapse to cmp + 3 ccmp + cset, got {chain_kinds:?}"
            );
            assert!(
                chain_kinds.contains(&SelectedInstructionKind::MaterializeBooleanEqual),
                "macos_arm64: collapsed ccmp slot chain must end with cset eq, got {chain_kinds:?}"
            );
        }

        // 2. Negative twin: if Join writes Store64(slot_a, v1) BEFORE Load64Frame(slot_a),
        //    if_convert must NOT forward Load64Frame(slot_a) to the cset/SelectI64 value;
        //    instead `dce_and_copy_prop` forwards it to `v1` and eliminates the dead store.
        let mut clobber_fn = build_chain_fn(true);
        run_full_chain(&mut clobber_fn);
        assert_eq!(
            selected_instructions::verify_selected_function_invariants(&clobber_fn),
            Ok(())
        );
        let add_inst = clobber_fn.blocks[0]
            .instructions
            .iter()
            .find(|i| matches!(i.kind, SelectedInstructionKind::WrappingAddI64))
            .expect("WrappingAddI64 must remain");
        assert_eq!(
            add_inst.operands[0].virtual_register,
            VirtualRegisterId(1),
            "{target:?}: Load64Frame(slot_a) after Store64(slot_a, v1) must forward to v1, never the diamond cset/csel value"
        );

        // 3. `fold_select_flag_reuse` with `CompareI64Immediate(1)` on a materialized boolean:
        //    `cmp x0, x1; cset b, lo; cmp b, #1; b.eq L1` -> folds to `cmp x0, x1; b.lo L1`,
        //    removing `cmp b, #1` and dead `cset b, lo`.
        //    Negative twin: `cmp x0, #1; b.eq L1` on untracked `EntryParameter` stays unchanged.
        let build_cmp1_fn = |use_bool: bool| {
            let cond_vreg = if use_bool {
                VirtualRegisterId(2)
            } else {
                VirtualRegisterId(0)
            };
            SelectedFunction {
                contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                    machine: MachineId::new(2).unwrap(),
                    attachment: None,
                    provenance: Default::default(),
                    structural: None,
                    local_storage_slots: Vec::new(),
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    boundary_settlements: Vec::new(),
                    memory_accesses: Vec::new(),
                    virtual_registers: vec![
                        mk_vreg(
                            0,
                            VirtualRegisterOrigin::EntryParameter {
                                parameter_index: 0,
                                source_value: ValueId::new(1).unwrap(),
                            },
                        ),
                        mk_vreg(
                            1,
                            VirtualRegisterOrigin::EntryParameter {
                                parameter_index: 1,
                                source_value: ValueId::new(2).unwrap(),
                            },
                        ),
                        mk_vreg(
                            2,
                            VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(1),
                                operand: 0,
                            },
                        ),
                    ],
                    structural_block_parameters: Vec::new(),
                }),
                entry_block: SelectedBlockId(0),
                blocks: SelectedBlocks::from(vec![
                    SelectedBlock {
                        id: SelectedBlockId(0),
                        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                        instructions: vec![
                            mk_inst(
                                0,
                                SelectedInstructionKind::CompareI64,
                                keys.compare_i64,
                                cmp_row,
                                &[VirtualRegisterId(0), VirtualRegisterId(1)],
                            ),
                            mk_inst(
                                1,
                                SelectedInstructionKind::MaterializeBooleanU64LessThan,
                                keys.materialize_boolean,
                                mat_bool_row,
                                &[VirtualRegisterId(2)],
                            ),
                            mk_inst(
                                2,
                                SelectedInstructionKind::CompareI64Immediate {
                                    immediate: IntegerValue::Unsigned(1),
                                },
                                keys.compare_i64_immediate,
                                cmp_imm_row,
                                &[cond_vreg],
                            ),
                        ],
                        terminator: SelectedTerminator::ConditionalBranchZero {
                            instruction: mk_inst(
                                3,
                                SelectedInstructionKind::ConditionalBranchZero,
                                keys.conditional_branch,
                                br_row,
                                &[],
                            ),
                            when_zero: mk_succ(1, 1, 2),
                            when_nonzero: mk_succ(2, 2, 3),
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(1),
                        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                        instructions: Vec::new(),
                        terminator: SelectedTerminator::Return {
                            instruction: mk_inst(
                                4,
                                SelectedInstructionKind::ReturnScalar,
                                keys.return_i64,
                                ret_row,
                                &[VirtualRegisterId(0)],
                            ),
                            psi_return_edge: EdgeId::new(3).unwrap(),
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(2),
                        origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                        instructions: Vec::new(),
                        terminator: SelectedTerminator::Return {
                            instruction: mk_inst(
                                5,
                                SelectedInstructionKind::ReturnScalar,
                                keys.return_i64,
                                ret_row,
                                &[VirtualRegisterId(1)],
                            ),
                            psi_return_edge: EdgeId::new(4).unwrap(),
                        },
                    },
                ]),
            }
        };

        let mut cmp1_pos = build_cmp1_fn(true);
        assert!(
            super::if_convert::fold_select_flag_reuse(&mut cmp1_pos, &env, &keys),
            "{target:?}: CompareI64Immediate(1) on live MaterializeBoolean must fold"
        );
        super::prune_dead_metadata(&mut cmp1_pos);
        super::renumber_function(&mut cmp1_pos);
        assert_eq!(
            selected_instructions::verify_selected_function_invariants(&cmp1_pos),
            Ok(())
        );
        assert_eq!(cmp1_pos.blocks[0].instructions.len(), 1);
        assert_eq!(
            cmp1_pos.blocks[0].instructions[0].kind,
            SelectedInstructionKind::CompareI64
        );
        assert!(matches!(
            cmp1_pos.blocks[0].terminator,
            SelectedTerminator::ConditionalBranchU64LessThan { .. }
        ));

        let mut cmp1_neg = build_cmp1_fn(false);
        assert!(
            !super::if_convert::fold_select_flag_reuse(&mut cmp1_neg, &env, &keys),
            "{target:?}: CompareI64Immediate(1) on non-boolean EntryParameter must NOT fold"
        );
    }
}

#[test]
fn strength_reduce_constant_multiplies_handles_madd_and_mul_and_respects_shift_limits() {
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ScalarType, ValueId,
    };

    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let ret_edge = EdgeId::new(1).unwrap();

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let gpr_class = mat_row.operands[0].class;
        let ret_row = env.constraint(keys.return_i64).unwrap();

        let mk_vreg = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
            id: VirtualRegisterId(id),
            class: gpr_class,
            scalar_type: u64_ty,
            origin,
            definition_site: None,
            entry_fixed_view: None,
        };
        let mk_inst = |id: u32,
                       kind: SelectedInstructionKind,
                       key: register_model::RegisterConstraintKey,
                       row: &register_model::RegisterInstructionConstraint,
                       regs: &[VirtualRegisterId]| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: (super::make_operands(row, regs)).into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        };

        if let Some(madd_key) = keys.multiply_add_i64 {
            let build_madd = |stride: u64| {
                let madd_row = env.constraint(madd_key).unwrap();
                SelectedFunction {
                    contracts: std::sync::Arc::new(
                        selected_instructions::SelectedFunctionContracts {
                            machine: MachineId::new(10).unwrap(),
                            attachment: None,
                            provenance: Default::default(),
                            structural: None,
                            local_storage_slots: Vec::new(),
                            outgoing_arguments: Vec::new(),
                            calls: Vec::new(),
                            normalized_foreign_calls: Vec::new(),
                            boundary_settlements: Vec::new(),
                            memory_accesses: Vec::new(),
                            virtual_registers: vec![
                                mk_vreg(
                                    0,
                                    VirtualRegisterOrigin::EntryParameter {
                                        parameter_index: 0,
                                        source_value: ValueId::new(1).unwrap(),
                                    },
                                ),
                                mk_vreg(
                                    1,
                                    VirtualRegisterOrigin::EntryParameter {
                                        parameter_index: 1,
                                        source_value: ValueId::new(2).unwrap(),
                                    },
                                ),
                                mk_vreg(
                                    2,
                                    VirtualRegisterOrigin::InstructionScratch {
                                        instruction: SelectedInstructionId(0),
                                        operand: 0,
                                    },
                                ),
                                mk_vreg(
                                    3,
                                    VirtualRegisterOrigin::InstructionResult {
                                        instruction: SelectedInstructionId(1),
                                        source_value: ValueId::new(3).unwrap(),
                                    },
                                ),
                            ],
                            structural_block_parameters: Vec::new(),
                        },
                    ),
                    entry_block: SelectedBlockId(0),
                    blocks: SelectedBlocks::from(vec![SelectedBlock {
                        id: SelectedBlockId(0),
                        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                        instructions: vec![
                            mk_inst(
                                0,
                                SelectedInstructionKind::MaterializeI64 {
                                    value: IntegerValue::Unsigned(u128::from(stride)),
                                },
                                keys.materialize_i64,
                                mat_row,
                                &[VirtualRegisterId(2)],
                            ),
                            mk_inst(
                                1,
                                SelectedInstructionKind::MultiplyAddI64,
                                madd_key,
                                madd_row,
                                &[
                                    VirtualRegisterId(0),
                                    VirtualRegisterId(2),
                                    VirtualRegisterId(1),
                                    VirtualRegisterId(3),
                                ],
                            ),
                        ],
                        terminator: SelectedTerminator::Return {
                            instruction: mk_inst(
                                2,
                                SelectedInstructionKind::ReturnScalar,
                                keys.return_i64,
                                ret_row,
                                &[VirtualRegisterId(3)],
                            ),
                            psi_return_edge: ret_edge,
                        },
                    }]),
                }
            };

            let mut f24 = build_madd(24);
            assert!(
                super::strength_reduce::strength_reduce_constant_multiplies(
                    &mut f24, &env, &keys, gpr_class
                ),
                "{target:?}: madd by 24 must strength-reduce"
            );
            let kinds24: Vec<_> = f24.blocks[0].instructions.iter().map(|i| i.kind).collect();
            assert!(
                kinds24.contains(&SelectedInstructionKind::AddShiftedLeftI64 { shift: 1 })
                    && kinds24.contains(&SelectedInstructionKind::AddShiftedLeftI64 { shift: 3 })
                    && !kinds24.contains(&SelectedInstructionKind::MultiplyAddI64),
                "{target:?}: expected AddShiftedLeftI64(1) + AddShiftedLeftI64(3), got {kinds24:?}"
            );

            let mut f48 = build_madd(48);
            assert!(
                super::strength_reduce::strength_reduce_constant_multiplies(
                    &mut f48, &env, &keys, gpr_class
                ),
                "{target:?}: madd by 48 must strength-reduce"
            );
            assert!(
                f48.blocks[0]
                    .instructions
                    .iter()
                    .any(|i| i.kind == SelectedInstructionKind::AddShiftedLeftI64 { shift: 4 })
            );

            let mut f200 = build_madd(200);
            assert!(
                !super::strength_reduce::strength_reduce_constant_multiplies(
                    &mut f200, &env, &keys, gpr_class
                ),
                "{target:?}: non-decomposable constant 200 must stay MultiplyAddI64"
            );
        }

        // Arm64 uses a scaled add and a shift for 48. x86-64 has a four-byte IMUL.
        let mul_row = env.constraint(keys.multiply_i64).unwrap();
        let mut fmul48 = SelectedFunction {
            contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                machine: MachineId::new(11).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                boundary_settlements: Vec::new(),
                memory_accesses: Vec::new(),
                virtual_registers: vec![
                    mk_vreg(
                        0,
                        VirtualRegisterOrigin::EntryParameter {
                            parameter_index: 0,
                            source_value: ValueId::new(1).unwrap(),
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
                        VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(1),
                            source_value: ValueId::new(2).unwrap(),
                        },
                    ),
                ],
                structural_block_parameters: Vec::new(),
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    mk_inst(
                        0,
                        SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Unsigned(48),
                        },
                        keys.materialize_i64,
                        mat_row,
                        &[VirtualRegisterId(1)],
                    ),
                    mk_inst(
                        1,
                        SelectedInstructionKind::WrappingMultiplyI64,
                        keys.multiply_i64,
                        mul_row,
                        &[
                            VirtualRegisterId(0),
                            VirtualRegisterId(1),
                            VirtualRegisterId(2),
                        ],
                    ),
                ],
                terminator: SelectedTerminator::Return {
                    instruction: mk_inst(
                        2,
                        SelectedInstructionKind::ReturnScalar,
                        keys.return_i64,
                        ret_row,
                        &[VirtualRegisterId(2)],
                    ),
                    psi_return_edge: ret_edge,
                },
            }]),
        };
        if target == NativeTarget::linux_x64() {
            check_immediate_products(&fmul48, &env, &keys, gpr_class);
        } else {
            assert!(keys.multiply_i64_immediate.is_none());
        }
        let mul48_changed = super::strength_reduce::strength_reduce_constant_multiplies(
            &mut fmul48,
            &env,
            &keys,
            gpr_class,
        );
        let mul_kinds: Vec<_> = fmul48.blocks[0]
            .instructions
            .iter()
            .map(|i| i.kind)
            .collect();
        if target == NativeTarget::macos_arm64() {
            assert!(
                mul48_changed
                    && mul_kinds.contains(&SelectedInstructionKind::AddShiftedLeftI64 { shift: 1 })
                    && mul_kinds
                        .contains(&SelectedInstructionKind::ShiftLeftI64Immediate { shift: 4 }),
                "{target:?}: expected AddShiftedLeftI64(1) + ShiftLeftI64Immediate(4), got {mul_kinds:?}"
            );
        } else {
            assert!(
                mul48_changed
                    && mul_kinds.contains(&SelectedInstructionKind::WrappingMultiplyI64Immediate {
                        immediate: 48
                    }),
                "{target:?}: expected a single immediate multiply, got {mul_kinds:?}"
            );
        }
    }
}

fn check_immediate_products(
    original: &SelectedFunction,
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    keys: &selected_instructions::SelectedConstraintKeys,
    class: register_model::RegisterClassId,
) {
    use selected_instructions::SelectedInstructionKind as Kind;
    let obligation = semantic_vocabulary::ObligationId::new(1).unwrap();
    let accepted_fact = optimization_core::AcceptedObligationFactIdentity::from_bytes([27; 32]);
    let reduce = |function: &mut SelectedFunction| {
        super::strength_reduce::strength_reduce_constant_multiplies(
            function,
            environment,
            keys,
            class,
        )
    };
    for factor in [
        -2_147_483_649i64,
        i64::from(i32::MIN),
        -129,
        -128,
        -1,
        17,
        127,
        129,
        i64::from(i32::MAX),
        2_147_483_649,
        4_294_967_295,
    ] {
        for constant_first in [false, true] {
            for product in [
                Kind::WrappingMultiplyI64,
                Kind::ExactMultiplyI64 {
                    obligation,
                    accepted_fact,
                },
            ] {
                let mut function = original.clone();
                let instructions = &mut function.blocks[0].instructions;
                instructions[0].kind = Kind::MaterializeI64 {
                    value: IntegerValue::Unsigned(u128::from(factor as u64)),
                };
                instructions[1].kind = product;
                if constant_first {
                    instructions[1].operands[0].virtual_register = VirtualRegisterId(1);
                    instructions[1].operands[1].virtual_register = VirtualRegisterId(0);
                }
                // Preserve the original product through the pre-DAG constant pass.
                super::cleanup::fold_scalar_immediates(&mut function, environment, keys, |_| false);
                assert_eq!(function.blocks[0].instructions[1].kind, product);
                let changed = reduce(&mut function);
                let Ok(immediate) = i32::try_from(factor) else {
                    assert!(!changed);
                    assert_eq!(function.blocks[0].instructions[1].kind, product);
                    continue;
                };
                assert!(changed);
                super::run_baseline_dce(&mut function);
                let [selected] = function.blocks[0].instructions.as_slice() else {
                    panic!("single-use materialization survived for {factor}");
                };
                let expected = if product == Kind::WrappingMultiplyI64 {
                    Kind::WrappingMultiplyI64Immediate { immediate }
                } else {
                    Kind::ExactMultiplyI64Immediate {
                        immediate,
                        obligation,
                        accepted_fact,
                    }
                };
                assert_eq!(selected.kind, expected);
                assert_eq!(selected.constraint, keys.multiply_i64_immediate.unwrap());
                assert_eq!(selected.operands.len(), 2);
                assert_eq!(selected.operands[0].virtual_register, VirtualRegisterId(0));
                assert_eq!(selected.operands[1].virtual_register, VirtualRegisterId(2));
                assert_eq!(
                    selected.clobbers,
                    original.blocks[0].instructions[1].clobbers
                );
            }
        }
    }
    for tied in [false, true] {
        let mut function = original.clone();
        let instructions = &mut function.blocks[0].instructions;
        instructions[0].kind = Kind::MaterializeI64 {
            value: IntegerValue::Unsigned(17),
        };
        if tied {
            instructions[1].operands[2].tied_to = Some(0);
        } else {
            instructions[1].clobbers.clear();
        }
        assert!(!reduce(&mut function));
        assert_eq!(
            function.blocks[0].instructions[1].kind,
            Kind::WrappingMultiplyI64
        );
    }
}

#[test]
fn fold_range_checks_collapses_branch_and_select_ranges_with_negative_guards() {
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
    use operation_operands::values::ValueBinding;
    use selected_instructions::{
        SelectI64Condition, SelectedSuccessor, SelectedValueBinding, SelectedValueTransport,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ScalarType, ValueId,
    };

    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let gpr_class = mat_row.operands[0].class;
        let cmp_row = env.constraint(keys.compare_i64_immediate).unwrap();
        let br_row = env.constraint(keys.conditional_branch).unwrap();
        let mat_bool_row = env.constraint(keys.materialize_boolean).unwrap();
        let sel_key = keys.select_i64.expect("target has select_i64");
        let sel_row = env.constraint(sel_key).unwrap();
        let ret_row = env.constraint(keys.return_i64).unwrap();

        let mk_vreg = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
            id: VirtualRegisterId(id),
            class: gpr_class,
            scalar_type: u64_ty,
            origin,
            definition_site: None,
            entry_fixed_view: None,
        };
        let mk_inst = |id: u32,
                       kind: SelectedInstructionKind,
                       key: register_model::RegisterConstraintKey,
                       row: &register_model::RegisterInstructionConstraint,
                       regs: &[VirtualRegisterId]| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: (super::make_operands(row, regs)).into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        };

        let build_branch_range = |lo: u64, hi_excl: u64, mismatch_binding: bool| {
            let e_fail1 = EdgeId::new(1).unwrap();
            let e_fall1 = EdgeId::new(2).unwrap();
            let e_fail2 = EdgeId::new(3).unwrap();
            let e_ok = EdgeId::new(4).unwrap();
            let shared_binding_1 = SelectedValueBinding {
                semantic: ValueBinding {
                    argument: ValueId::new(1).unwrap(),
                    parameter: ValueId::new(10).unwrap(),
                    scalar_type: u64_ty,
                },
                transport: SelectedValueTransport::Registers {
                    argument: VirtualRegisterId(0),
                    parameter: VirtualRegisterId(1),
                },
            };
            let shared_binding_2 = SelectedValueBinding {
                semantic: ValueBinding {
                    // Refined Psi value ID with identical runtime register transport
                    argument: ValueId::new(2).unwrap(),
                    parameter: ValueId::new(10).unwrap(),
                    scalar_type: u64_ty,
                },
                transport: SelectedValueTransport::Registers {
                    argument: if mismatch_binding {
                        VirtualRegisterId(2)
                    } else {
                        VirtualRegisterId(0)
                    },
                    parameter: VirtualRegisterId(1),
                },
            };
            SelectedFunction {
                contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                    machine: MachineId::new(20).unwrap(),
                    attachment: None,
                    provenance: Default::default(),
                    structural: None,
                    local_storage_slots: Vec::new(),
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    boundary_settlements: Vec::new(),
                    memory_accesses: Vec::new(),
                    virtual_registers: vec![
                        mk_vreg(
                            0,
                            VirtualRegisterOrigin::EntryParameter {
                                parameter_index: 0,
                                source_value: ValueId::new(1).unwrap(),
                            },
                        ),
                        mk_vreg(
                            1,
                            VirtualRegisterOrigin::BlockParameter {
                                block: SelectedBlockId(2),
                                parameter_index: 0,
                                source_value: ValueId::new(10).unwrap(),
                            },
                        ),
                        mk_vreg(
                            2,
                            VirtualRegisterOrigin::EntryParameter {
                                parameter_index: 1,
                                source_value: ValueId::new(2).unwrap(),
                            },
                        ),
                    ],
                    structural_block_parameters: Vec::new(),
                }),
                entry_block: SelectedBlockId(0),
                blocks: SelectedBlocks::from(vec![
                    SelectedBlock {
                        id: SelectedBlockId(0),
                        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                        instructions: vec![mk_inst(
                            0,
                            SelectedInstructionKind::CompareI64Immediate {
                                immediate: IntegerValue::Unsigned(u128::from(lo)),
                            },
                            keys.compare_i64_immediate,
                            cmp_row,
                            &[VirtualRegisterId(0)],
                        )],
                        terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                            instruction: mk_inst(
                                1,
                                SelectedInstructionKind::ConditionalBranchU64LessThan,
                                keys.conditional_branch,
                                br_row,
                                &[],
                            ),
                            when_less: SelectedSuccessor {
                                role: SelectedSuccessorRole::Semantic,
                                psi_edge: Some(e_fail1),
                                block: SelectedBlockId(2),
                                source_target: BlockId::new(3).unwrap(),
                                bindings: vec![shared_binding_1],
                                structural_bindings: Vec::new(),
                                structural_case: None,
                                work: vec![WorkSettlement {
                                    site: PsiProvenance::Edge(e_fail1),
                                    units: 1,
                                }],
                            },
                            when_not_less: SelectedSuccessor {
                                role: SelectedSuccessorRole::Semantic,
                                psi_edge: Some(e_fall1),
                                block: SelectedBlockId(1),
                                source_target: BlockId::new(2).unwrap(),
                                bindings: Vec::new(),
                                structural_bindings: Vec::new(),
                                structural_case: None,
                                work: vec![WorkSettlement {
                                    site: PsiProvenance::Edge(e_fall1),
                                    units: 1,
                                }],
                            },
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(1),
                        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                        instructions: vec![mk_inst(
                            2,
                            SelectedInstructionKind::CompareI64Immediate {
                                immediate: IntegerValue::Unsigned(u128::from(hi_excl)),
                            },
                            keys.compare_i64_immediate,
                            cmp_row,
                            &[VirtualRegisterId(0)],
                        )],
                        terminator: SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                            instruction: mk_inst(
                                3,
                                SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual,
                                keys.conditional_branch,
                                br_row,
                                &[],
                            ),
                            when_not_less: SelectedSuccessor {
                                role: SelectedSuccessorRole::Semantic,
                                psi_edge: Some(e_fail2),
                                block: SelectedBlockId(2),
                                source_target: BlockId::new(3).unwrap(),
                                bindings: vec![shared_binding_2],
                                structural_bindings: Vec::new(),
                                structural_case: None,
                                work: vec![WorkSettlement {
                                    site: PsiProvenance::Edge(e_fail2),
                                    units: 1,
                                }],
                            },
                            when_less: SelectedSuccessor {
                                role: SelectedSuccessorRole::Semantic,
                                psi_edge: Some(e_ok),
                                block: SelectedBlockId(3),
                                source_target: BlockId::new(4).unwrap(),
                                bindings: Vec::new(),
                                structural_bindings: Vec::new(),
                                structural_case: None,
                                work: vec![WorkSettlement {
                                    site: PsiProvenance::Edge(e_ok),
                                    units: 1,
                                }],
                            },
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(2),
                        origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                        instructions: Vec::new(),
                        terminator: SelectedTerminator::Return {
                            instruction: mk_inst(
                                4,
                                SelectedInstructionKind::ReturnScalar,
                                keys.return_i64,
                                ret_row,
                                &[VirtualRegisterId(1)],
                            ),
                            psi_return_edge: EdgeId::new(5).unwrap(),
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(3),
                        origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                        instructions: Vec::new(),
                        terminator: SelectedTerminator::Return {
                            instruction: mk_inst(
                                5,
                                SelectedInstructionKind::ReturnScalar,
                                keys.return_i64,
                                ret_row,
                                &[VirtualRegisterId(0)],
                            ),
                            psi_return_edge: EdgeId::new(6).unwrap(),
                        },
                    },
                ]),
            }
        };

        // Positive branch range fold: `0x61 <= x < 0x7b` collapses into `sub #0x61; cmp #0x1a; b.hs`.
        let mut br_ok = build_branch_range(0x61, 0x7b, false);
        assert!(
            super::strength_reduce::fold_range_checks(&mut br_ok, &env, &keys, gpr_class),
            "{target:?}: two-block range guard must fold"
        );
        assert_eq!(
            br_ok.blocks.len(),
            3,
            "{target:?}: intermediate check block must be eliminated"
        );
        assert!(
            br_ok.blocks[0].instructions.iter().any(|i| matches!(
                i.kind,
                SelectedInstructionKind::WrappingSubtractI64Immediate {
                    immediate: IntegerValue::Unsigned(0x61)
                }
            )) && br_ok.blocks[0].instructions.iter().any(|i| matches!(
                i.kind,
                SelectedInstructionKind::CompareI64Immediate {
                    immediate: IntegerValue::Unsigned(0x1a)
                }
            )),
            "{target:?}: expected sub #0x61 + cmp #0x1a"
        );
        let SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
            instruction: br_inst,
            when_not_less,
            when_less,
        } = &br_ok.blocks[0].terminator
        else {
            panic!("{target:?}: expected ConditionalBranchU64GreaterOrEqual");
        };
        assert_eq!(when_not_less.block, SelectedBlockId(2));
        assert_eq!(when_less.block, SelectedBlockId(3));
        assert!(
            br_inst.provenance.work_settles_only_claimed_sites(),
            "{target:?}: folded branch provenance must settle only claimed sites"
        );

        // Negative branch guards: mismatched edge transport, lo == 0, and width > 4095.
        let mut br_mismatch = build_branch_range(0x61, 0x7b, true);
        assert!(
            !super::strength_reduce::fold_range_checks(&mut br_mismatch, &env, &keys, gpr_class),
            "{target:?}: mismatched shared-edge register transport must not fold"
        );
        let mut br_lo0 = build_branch_range(0, 0x10, false);
        assert!(
            !super::strength_reduce::fold_range_checks(&mut br_lo0, &env, &keys, gpr_class),
            "{target:?}: lo == 0 must not emit redundant sub #0"
        );
        let mut br_wide = build_branch_range(0x10, 0x10 + 5000, false);
        assert!(
            !super::strength_reduce::fold_range_checks(&mut br_wide, &env, &keys, gpr_class),
            "{target:?}: width > 4095 must not fold"
        );

        // Select range check (`is_digit`: 0x30 <= x && x <= 0x39).
        let build_select_range = |flags_live_after: bool| {
            let mut insts = vec![
                mk_inst(
                    0,
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(0),
                    },
                    keys.materialize_i64,
                    mat_row,
                    &[VirtualRegisterId(1)],
                ),
                mk_inst(
                    1,
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(0x39),
                    },
                    keys.compare_i64_immediate,
                    cmp_row,
                    &[VirtualRegisterId(0)],
                ),
                mk_inst(
                    2,
                    SelectedInstructionKind::MaterializeBooleanU64LessOrEqual,
                    keys.materialize_boolean,
                    mat_bool_row,
                    &[VirtualRegisterId(2)],
                ),
                mk_inst(
                    3,
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(0x30),
                    },
                    keys.compare_i64_immediate,
                    cmp_row,
                    &[VirtualRegisterId(0)],
                ),
                mk_inst(
                    4,
                    SelectedInstructionKind::SelectI64 {
                        condition: SelectI64Condition::U64LessThan,
                    },
                    sel_key,
                    sel_row,
                    &[
                        VirtualRegisterId(1),
                        VirtualRegisterId(2),
                        VirtualRegisterId(3),
                    ],
                ),
            ];
            if flags_live_after {
                insts.push(mk_inst(
                    5,
                    SelectedInstructionKind::MaterializeBooleanEqual,
                    keys.materialize_boolean,
                    mat_bool_row,
                    &[VirtualRegisterId(3)],
                ));
            }
            SelectedFunction {
                contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                    machine: MachineId::new(21).unwrap(),
                    attachment: None,
                    provenance: Default::default(),
                    structural: None,
                    local_storage_slots: Vec::new(),
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    boundary_settlements: Vec::new(),
                    memory_accesses: Vec::new(),
                    virtual_registers: vec![
                        mk_vreg(
                            0,
                            VirtualRegisterOrigin::EntryParameter {
                                parameter_index: 0,
                                source_value: ValueId::new(1).unwrap(),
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
                                operand: 0,
                            },
                        ),
                        mk_vreg(
                            3,
                            VirtualRegisterOrigin::InstructionResult {
                                instruction: SelectedInstructionId(4),
                                source_value: ValueId::new(2).unwrap(),
                            },
                        ),
                    ],
                    structural_block_parameters: Vec::new(),
                }),
                entry_block: SelectedBlockId(0),
                blocks: SelectedBlocks::from(vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: insts,
                    terminator: SelectedTerminator::Return {
                        instruction: mk_inst(
                            6,
                            SelectedInstructionKind::ReturnScalar,
                            keys.return_i64,
                            ret_row,
                            &[VirtualRegisterId(3)],
                        ),
                        psi_return_edge: EdgeId::new(1).unwrap(),
                    },
                }]),
            }
        };

        let mut sel_ok = build_select_range(false);
        assert!(
            super::strength_reduce::fold_range_checks(&mut sel_ok, &env, &keys, gpr_class),
            "{target:?}: is_digit select range check must fold"
        );
        let sel_kinds: Vec<_> = sel_ok.blocks[0]
            .instructions
            .iter()
            .map(|i| i.kind)
            .collect();
        assert!(
            sel_kinds.contains(&SelectedInstructionKind::WrappingSubtractI64Immediate {
                immediate: IntegerValue::Unsigned(0x30)
            }) && sel_kinds.contains(&SelectedInstructionKind::CompareI64Immediate {
                immediate: IntegerValue::Unsigned(0x9)
            }) && sel_kinds.contains(&SelectedInstructionKind::MaterializeBooleanU64LessOrEqual)
                && !sel_kinds
                    .iter()
                    .any(|k| matches!(k, SelectedInstructionKind::SelectI64 { .. })),
            "{target:?}: expected sub #0x30 + cmp #0x9 + cset ls, got {sel_kinds:?}"
        );

        let mut sel_live_flags = build_select_range(true);
        assert!(
            !super::strength_reduce::fold_range_checks(&mut sel_live_flags, &env, &keys, gpr_class),
            "{target:?}: select range check must not fold when flags are live afterward"
        );
    }
}

#[test]
fn fold_range_checks_preserves_unique_acyclic_fallthrough_chains() {
    use selected_instructions::SelectedSuccessor;
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ScalarType, ValueId,
    };

    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let assert_valid_fallthrough_forest = |func: &SelectedFunction, context: &str| {
        let count = func.blocks.len();
        let mut positions: Vec<_> = func
            .blocks
            .iter()
            .enumerate()
            .map(|(idx, block)| (block.id, idx))
            .collect();
        positions.sort_unstable_by_key(|(id, _)| *id);
        let pos_of = |id: SelectedBlockId| -> Option<usize> {
            positions
                .binary_search_by_key(&id, |(block_id, _)| *block_id)
                .ok()
                .map(|pos| positions[pos].1)
        };
        let entry_idx = pos_of(func.entry_block).expect("entry block must exist");
        let mut following = vec![None; count];
        let mut preceding = vec![None; count];
        for (src, block) in func.blocks.iter().enumerate() {
            let ft = match &block.terminator {
                SelectedTerminator::ConditionalBranch { when_zero, .. } => Some(when_zero.block),
                SelectedTerminator::ConditionalBranchZero { when_nonzero, .. } => {
                    Some(when_nonzero.block)
                }
                SelectedTerminator::ConditionalBranchU64LessThan { when_not_less, .. }
                | SelectedTerminator::ConditionalBranchI64LessThan { when_not_less, .. } => {
                    Some(when_not_less.block)
                }
                SelectedTerminator::ConditionalBranchU64GreaterOrEqual { when_less, .. }
                | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { when_less, .. } => {
                    Some(when_less.block)
                }
                SelectedTerminator::ConditionalBranchU64LessOrEqual { when_greater, .. } => {
                    Some(when_greater.block)
                }
                SelectedTerminator::ConditionalBranchU64GreaterThan {
                    when_less_or_equal, ..
                } => Some(when_less_or_equal.block),
                SelectedTerminator::EliminateEmpty { .. }
                | SelectedTerminator::InvokeNoNormal { .. }
                | SelectedTerminator::OperationInvokeNoNormal { .. }
                | SelectedTerminator::OperationTrap { .. }
                | SelectedTerminator::Crash { .. }
                | SelectedTerminator::PrivilegeExit { .. }
                | SelectedTerminator::HostedExitProcess { .. }
                | SelectedTerminator::Jump { .. }
                | SelectedTerminator::Return { .. }
                | SelectedTerminator::TailCall { .. } => None,
            };
            if let Some(ft_block) = ft {
                let dst = pos_of(ft_block).expect("fallthrough target must exist");
                assert_ne!(
                    dst, src,
                    "{context}: self-fallthrough on block {:?}",
                    block.id
                );
                assert!(
                    preceding[dst].replace(src).is_none(),
                    "{context}: duplicate fallthrough predecessor into block {:?}",
                    ft_block
                );
                following[src] = Some(dst);
            }
        }
        assert!(
            preceding[entry_idx].is_none(),
            "{context}: conditional branch falls through into entry block"
        );
        let mut visited = vec![false; count];
        let mut order_len = 0usize;
        for root in (0..count).filter(|&i| preceding[i].is_none()) {
            let mut cur = Some(root);
            while let Some(idx) = cur {
                assert!(
                    !std::mem::replace(&mut visited[idx], true),
                    "{context}: fallthrough cycle through block {:?}",
                    func.blocks[idx].id
                );
                order_len += 1;
                cur = following[idx];
            }
        }
        assert_eq!(
            order_len, count,
            "{context}: fallthrough graph contains an unreachable cycle"
        );
    };

    for target in [NativeTarget::windows_x64(), NativeTarget::macos_arm64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let gpr_class = mat_row.operands[0].class;
        let cmp_row = env.constraint(keys.compare_i64_immediate).unwrap();
        let br_row = env.constraint(keys.conditional_branch).unwrap();
        let ret_row = env.constraint(keys.return_i64).unwrap();

        let mk_inst = |id: u32,
                       kind: SelectedInstructionKind,
                       key: register_model::RegisterConstraintKey,
                       row: &register_model::RegisterInstructionConstraint,
                       regs: &[VirtualRegisterId]| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: (super::make_operands(row, regs)).into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let mk_succ = |block: u32, src: u64, edge: u64| SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: Some(EdgeId::new(edge).unwrap()),
            block: SelectedBlockId(block),
            source_target: BlockId::new(src).unwrap(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        };
        let mk_contracts = |machine: u64| {
            std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                machine: MachineId::new(machine).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                boundary_settlements: Vec::new(),
                memory_accesses: Vec::new(),
                virtual_registers: vec![VirtualRegister {
                    id: VirtualRegisterId(0),
                    class: gpr_class,
                    scalar_type: u64_ty,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        parameter_index: 0,
                        source_value: ValueId::new(1).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                }],
                structural_block_parameters: Vec::new(),
            })
        };

        // Case 1 (`resolve_val_scalar_ty` shape: `ty > 0 && (ty < 2000 || ty >= 3000)`):
        // B0 falls through to B4 (`arm2`), B1 falls through to B2, and B2 falls through to B3 (`arm1`)
        // while branching to B4 (`other2`). Folding B1+B2 must preserve the `B1 -> B3` fallthrough
        // chain (`ConditionalBranchU64LessThan`) instead of redirecting `B1`'s fallthrough to B4
        // (which already has B0 as its fallthrough predecessor).
        let mut shared_ft_func = SelectedFunction {
            contracts: mk_contracts(30),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![mk_inst(
                        0,
                        SelectedInstructionKind::CompareI64Immediate {
                            immediate: IntegerValue::Unsigned(1),
                        },
                        keys.compare_i64_immediate,
                        cmp_row,
                        &[VirtualRegisterId(0)],
                    )],
                    terminator: SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                        instruction: mk_inst(
                            1,
                            SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual,
                            keys.conditional_branch,
                            br_row,
                            &[],
                        ),
                        when_not_less: mk_succ(1, 2, 1),
                        when_less: mk_succ(4, 5, 2),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: vec![mk_inst(
                        2,
                        SelectedInstructionKind::CompareI64Immediate {
                            immediate: IntegerValue::Unsigned(2000),
                        },
                        keys.compare_i64_immediate,
                        cmp_row,
                        &[VirtualRegisterId(0)],
                    )],
                    terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                        instruction: mk_inst(
                            3,
                            SelectedInstructionKind::ConditionalBranchU64LessThan,
                            keys.conditional_branch,
                            br_row,
                            &[],
                        ),
                        when_less: mk_succ(3, 4, 3),
                        when_not_less: mk_succ(2, 3, 4),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: vec![mk_inst(
                        4,
                        SelectedInstructionKind::CompareI64Immediate {
                            immediate: IntegerValue::Unsigned(3000),
                        },
                        keys.compare_i64_immediate,
                        cmp_row,
                        &[VirtualRegisterId(0)],
                    )],
                    terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                        instruction: mk_inst(
                            5,
                            SelectedInstructionKind::ConditionalBranchU64LessThan,
                            keys.conditional_branch,
                            br_row,
                            &[],
                        ),
                        when_less: mk_succ(4, 5, 5),
                        when_not_less: mk_succ(3, 4, 6),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(3),
                    origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: mk_inst(
                            6,
                            SelectedInstructionKind::ReturnScalar,
                            keys.return_i64,
                            ret_row,
                            &[VirtualRegisterId(0)],
                        ),
                        psi_return_edge: EdgeId::new(7).unwrap(),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(4),
                    origin: SelectedBlockOrigin::Source(BlockId::new(5).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: mk_inst(
                            7,
                            SelectedInstructionKind::ReturnScalar,
                            keys.return_i64,
                            ret_row,
                            &[VirtualRegisterId(0)],
                        ),
                        psi_return_edge: EdgeId::new(8).unwrap(),
                    },
                },
            ]),
        };
        assert_valid_fallthrough_forest(&shared_ft_func, "shared_ft before fold");
        assert!(
            super::strength_reduce::fold_range_checks(&mut shared_ft_func, &env, &keys, gpr_class),
            "{target:?}: shared-fallthrough range check should fold via inverted polarity"
        );
        assert_eq!(shared_ft_func.blocks.len(), 4);
        assert!(
            matches!(
                &shared_ft_func.blocks[1].terminator,
                SelectedTerminator::ConditionalBranchU64LessThan {
                    when_less,
                    when_not_less,
                    ..
                } if when_less.block == SelectedBlockId(4) && when_not_less.block == SelectedBlockId(3)
            ),
            "{target:?}: expected B1 to branch to B4 and fall through to B3, got {:?}",
            shared_ft_func.blocks[1].terminator
        );
        assert_valid_fallthrough_forest(&shared_ft_func, "shared_ft after fold");

        // Case 2 (backedge into entry): B0 -> B1 -> B2 -> B3, where B2 branches back to B0 (`other2`).
        // Folding B1+B2 must keep B3 as fallthrough (`ConditionalBranchU64LessThan`) so B1 never
        // falls through into entry block B0 or closes a fallthrough cycle.
        let mut entry_backedge_func = SelectedFunction {
            contracts: mk_contracts(31),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![mk_inst(
                        0,
                        SelectedInstructionKind::CompareI64Immediate {
                            immediate: IntegerValue::Unsigned(1),
                        },
                        keys.compare_i64_immediate,
                        cmp_row,
                        &[VirtualRegisterId(0)],
                    )],
                    terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                        instruction: mk_inst(
                            1,
                            SelectedInstructionKind::ConditionalBranchU64LessThan,
                            keys.conditional_branch,
                            br_row,
                            &[],
                        ),
                        when_less: mk_succ(3, 4, 1),
                        when_not_less: mk_succ(1, 2, 2),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: vec![mk_inst(
                        2,
                        SelectedInstructionKind::CompareI64Immediate {
                            immediate: IntegerValue::Unsigned(2000),
                        },
                        keys.compare_i64_immediate,
                        cmp_row,
                        &[VirtualRegisterId(0)],
                    )],
                    terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                        instruction: mk_inst(
                            3,
                            SelectedInstructionKind::ConditionalBranchU64LessThan,
                            keys.conditional_branch,
                            br_row,
                            &[],
                        ),
                        when_less: mk_succ(3, 4, 3),
                        when_not_less: mk_succ(2, 3, 4),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: vec![mk_inst(
                        4,
                        SelectedInstructionKind::CompareI64Immediate {
                            immediate: IntegerValue::Unsigned(3000),
                        },
                        keys.compare_i64_immediate,
                        cmp_row,
                        &[VirtualRegisterId(0)],
                    )],
                    terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                        instruction: mk_inst(
                            5,
                            SelectedInstructionKind::ConditionalBranchU64LessThan,
                            keys.conditional_branch,
                            br_row,
                            &[],
                        ),
                        when_less: mk_succ(0, 1, 5),
                        when_not_less: mk_succ(3, 4, 6),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(3),
                    origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: mk_inst(
                            6,
                            SelectedInstructionKind::ReturnScalar,
                            keys.return_i64,
                            ret_row,
                            &[VirtualRegisterId(0)],
                        ),
                        psi_return_edge: EdgeId::new(7).unwrap(),
                    },
                },
            ]),
        };
        assert_valid_fallthrough_forest(&entry_backedge_func, "entry_backedge before fold");
        assert!(
            super::strength_reduce::fold_range_checks(
                &mut entry_backedge_func,
                &env,
                &keys,
                gpr_class
            ),
            "{target:?}: entry-backedge range check should fold via inverted polarity"
        );
        assert_eq!(entry_backedge_func.blocks.len(), 3);
        assert!(
            matches!(
                &entry_backedge_func.blocks[1].terminator,
                SelectedTerminator::ConditionalBranchU64LessThan {
                    when_less,
                    when_not_less,
                    ..
                } if when_less.block == SelectedBlockId(0) && when_not_less.block == SelectedBlockId(3)
            ),
            "{target:?}: expected B1 to branch to entry B0 and fall through to B3"
        );
        assert_valid_fallthrough_forest(&entry_backedge_func, "entry_backedge after fold");

        // Case 3 (negative guard): if neither successor can legally serve as B1's fallthrough
        // (`shared` is already claimed by B0, and `other2` is the entry block B0), do not fold.
        let mut blocked_func = SelectedFunction {
            contracts: mk_contracts(32),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![mk_inst(
                        0,
                        SelectedInstructionKind::CompareI64Immediate {
                            immediate: IntegerValue::Unsigned(1),
                        },
                        keys.compare_i64_immediate,
                        cmp_row,
                        &[VirtualRegisterId(0)],
                    )],
                    terminator: SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                        instruction: mk_inst(
                            1,
                            SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual,
                            keys.conditional_branch,
                            br_row,
                            &[],
                        ),
                        when_not_less: mk_succ(1, 2, 1),
                        when_less: mk_succ(3, 4, 2),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: vec![mk_inst(
                        2,
                        SelectedInstructionKind::CompareI64Immediate {
                            immediate: IntegerValue::Unsigned(2000),
                        },
                        keys.compare_i64_immediate,
                        cmp_row,
                        &[VirtualRegisterId(0)],
                    )],
                    terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                        instruction: mk_inst(
                            3,
                            SelectedInstructionKind::ConditionalBranchU64LessThan,
                            keys.conditional_branch,
                            br_row,
                            &[],
                        ),
                        when_less: mk_succ(3, 4, 3),
                        when_not_less: mk_succ(2, 3, 4),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: vec![mk_inst(
                        4,
                        SelectedInstructionKind::CompareI64Immediate {
                            immediate: IntegerValue::Unsigned(3000),
                        },
                        keys.compare_i64_immediate,
                        cmp_row,
                        &[VirtualRegisterId(0)],
                    )],
                    terminator: SelectedTerminator::ConditionalBranchU64GreaterOrEqual {
                        instruction: mk_inst(
                            5,
                            SelectedInstructionKind::ConditionalBranchU64GreaterOrEqual,
                            keys.conditional_branch,
                            br_row,
                            &[],
                        ),
                        when_not_less: mk_succ(3, 4, 5),
                        when_less: mk_succ(0, 1, 6),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(3),
                    origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: mk_inst(
                            6,
                            SelectedInstructionKind::ReturnScalar,
                            keys.return_i64,
                            ret_row,
                            &[VirtualRegisterId(0)],
                        ),
                        psi_return_edge: EdgeId::new(7).unwrap(),
                    },
                },
            ]),
        };
        assert!(
            !super::strength_reduce::fold_range_checks(&mut blocked_func, &env, &keys, gpr_class),
            "{target:?}: fold must be skipped when neither successor can legally be B1's fallthrough"
        );
        assert_eq!(blocked_func.blocks.len(), 4);
    }
}

#[test]
fn strength_reduce_power_of_two_unsigned_div_and_rem_across_targets() {
    use optimization_core::AcceptedObligationFactIdentity;
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedBlocks, SelectedFunction,
        SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
        SelectedInstructionKind, SelectedInstructionProvenance, SelectedTerminator,
        VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, IntegerValue, MachineId, ObligationId,
        ScalarType, ValueId,
    };

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let is_x86 = target == NativeTarget::linux_x64();
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let gpr_class = mat_row.operands[0].class;
        let copy_row = env.constraint(keys.copy_i64).unwrap();
        let div_row = env.constraint(keys.divide_u64).unwrap();
        let rem_row = env.constraint(keys.remainder_u64).unwrap();
        let ret_row = env.constraint(keys.return_i64).unwrap();

        let mk_vreg = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
            id: VirtualRegisterId(id),
            class: gpr_class,
            scalar_type: u64_ty,
            origin,
            definition_site: None,
            entry_fixed_view: None,
        };
        let mk_inst = |id: u32,
                       kind: SelectedInstructionKind,
                       key: register_model::RegisterConstraintKey,
                       row: &register_model::RegisterInstructionConstraint,
                       regs: &[VirtualRegisterId]| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: (super::make_operands(row, regs)).into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        };

        let build_fn = |is_rem: bool, divisor: u64| -> SelectedFunction {
            let mut insts = vec![
                mk_inst(
                    0,
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(u128::from(divisor)),
                    },
                    keys.materialize_i64,
                    mat_row,
                    &[VirtualRegisterId(1)],
                ),
                // Exercise CopyI64 constant propagation (used by x86-64 fixed-reg copies).
                mk_inst(
                    1,
                    SelectedInstructionKind::CopyI64,
                    keys.copy_i64,
                    copy_row,
                    &[VirtualRegisterId(1), VirtualRegisterId(2)],
                ),
            ];
            let mut vregs = vec![
                mk_vreg(
                    0,
                    VirtualRegisterOrigin::EntryParameter {
                        parameter_index: 0,
                        source_value: ValueId::new(1).unwrap(),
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
                        instruction: SelectedInstructionId(1),
                        operand: 1,
                    },
                ),
                mk_vreg(
                    3,
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(3),
                        source_value: ValueId::new(2).unwrap(),
                    },
                ),
            ];
            let obligation = ObligationId::new(1).unwrap();
            let accepted_fact = AcceptedObligationFactIdentity::from_bytes([7u8; 32]);
            let (kind, key, row) = if is_rem {
                (
                    SelectedInstructionKind::ExactRemainderU64 {
                        obligation,
                        accepted_fact,
                    },
                    keys.remainder_u64,
                    rem_row,
                )
            } else {
                (
                    SelectedInstructionKind::ExactDivideU64 {
                        obligation,
                        accepted_fact,
                    },
                    keys.divide_u64,
                    div_row,
                )
            };
            if is_x86 {
                vregs.push(mk_vreg(
                    4,
                    VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(2),
                        operand: 0,
                    },
                ));
                if !is_rem {
                    insts.push(mk_inst(
                        2,
                        SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Unsigned(0),
                        },
                        keys.materialize_i64,
                        mat_row,
                        &[VirtualRegisterId(4)],
                    ));
                }
                insts.push(mk_inst(
                    3,
                    kind,
                    key,
                    row,
                    &[
                        VirtualRegisterId(0),
                        VirtualRegisterId(2),
                        VirtualRegisterId(3),
                        VirtualRegisterId(4),
                    ],
                ));
            } else {
                insts.push(mk_inst(
                    3,
                    kind,
                    key,
                    row,
                    &[
                        VirtualRegisterId(0),
                        VirtualRegisterId(2),
                        VirtualRegisterId(3),
                    ],
                ));
            }
            SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: Default::default(),
                    structural: None,
                    local_storage_slots: Vec::new(),
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    boundary_settlements: Vec::new(),
                    memory_accesses: Vec::new(),
                    virtual_registers: vregs,
                    structural_block_parameters: Vec::new(),
                }),
                entry_block: SelectedBlockId(0),
                blocks: SelectedBlocks::from(vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: insts,
                    terminator: SelectedTerminator::Return {
                        instruction: mk_inst(
                            4,
                            SelectedInstructionKind::ReturnScalar,
                            keys.return_i64,
                            ret_row,
                            &[VirtualRegisterId(3)],
                        ),
                        psi_return_edge: EdgeId::new(1).unwrap(),
                    },
                }]),
            }
        };

        if !is_x86 {
            for divisor in [3, 6, 7, 12] {
                let mut predicate = build_fn(true, divisor);
                let result = VirtualRegisterId(4);
                predicate.virtual_registers.push(mk_vreg(
                    4,
                    VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(6),
                        operand: 0,
                    },
                ));
                predicate.blocks[0].instructions.extend([
                    mk_inst(
                        5,
                        SelectedInstructionKind::CompareI64Zero,
                        keys.compare_i64_zero,
                        env.constraint(keys.compare_i64_zero).unwrap(),
                        &[VirtualRegisterId(3)],
                    ),
                    mk_inst(
                        6,
                        SelectedInstructionKind::MaterializeBooleanEqual,
                        keys.materialize_boolean,
                        env.constraint(keys.materialize_boolean).unwrap(),
                        &[result],
                    ),
                ]);
                // The return still reads the remainder. Replacing its value with
                // the inverse product would silently change the return value.
                let mut shared = predicate.clone();
                assert!(super::strength_reduce::strength_reduce_constant_multiplies(
                    &mut shared,
                    &env,
                    &keys,
                    gpr_class,
                ));
                assert!(shared.blocks[0].instructions.iter().any(
                    |instruction| instruction.kind == SelectedInstructionKind::MultiplyHighU64
                ));
                assert_eq!(
                    shared.blocks[0].instructions.last().unwrap().kind,
                    SelectedInstructionKind::MaterializeBooleanEqual
                );

                selected_instructions::terminator_instruction_mut(
                    &mut predicate.blocks[0].terminator,
                )
                .operands[0]
                    .virtual_register = result;
                let mut unequal = predicate.clone();
                let negated = VirtualRegisterId(5);
                unequal.virtual_registers.push(mk_vreg(
                    5,
                    VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(8),
                        operand: 0,
                    },
                ));
                unequal.blocks[0].instructions.extend([
                    mk_inst(
                        7,
                        SelectedInstructionKind::CompareI64Zero,
                        keys.compare_i64_zero,
                        env.constraint(keys.compare_i64_zero).unwrap(),
                        &[result],
                    ),
                    mk_inst(
                        8,
                        SelectedInstructionKind::MaterializeBooleanEqual,
                        keys.materialize_boolean,
                        env.constraint(keys.materialize_boolean).unwrap(),
                        &[negated],
                    ),
                ]);
                selected_instructions::terminator_instruction_mut(
                    &mut unequal.blocks[0].terminator,
                )
                .operands[0]
                    .virtual_register = negated;
                assert!(super::strength_reduce::strength_reduce_constant_multiplies(
                    &mut unequal,
                    &env,
                    &keys,
                    gpr_class
                ));
                let unequal_ops = &unequal.blocks[0].instructions;
                let [.., limit, cmp, cset] = unequal_ops.as_slice() else {
                    unreachable!()
                };
                assert_eq!(cmp.kind, SelectedInstructionKind::CompareI64);
                assert_eq!(
                    cmp.operands[0].virtual_register,
                    limit.operands[0].virtual_register
                );
                assert_eq!(
                    cset.kind,
                    SelectedInstructionKind::MaterializeBooleanU64LessThan
                );
                assert_eq!(
                    unequal_ops
                        .iter()
                        .filter(|op| matches!(
                            op.kind,
                            SelectedInstructionKind::CompareI64
                                | SelectedInstructionKind::CompareI64Zero
                        ))
                        .count(),
                    1
                );
                assert!(super::strength_reduce::strength_reduce_constant_multiplies(
                    &mut predicate,
                    &env,
                    &keys,
                    gpr_class
                ));
                let ops: Vec<_> = predicate.blocks[0]
                    .instructions
                    .iter()
                    .skip(2)
                    .map(|i| i.kind)
                    .collect();
                let [
                    SelectedInstructionKind::MaterializeI64 { .. },
                    SelectedInstructionKind::WrappingMultiplyI64,
                    tail @ ..,
                ] = ops.as_slice()
                else {
                    panic!("{ops:?}")
                };
                let tail = if divisor % 2 == 0 {
                    assert_eq!(
                        tail[0],
                        SelectedInstructionKind::RotateRightI64Immediate {
                            shift: divisor.trailing_zeros() as u8
                        }
                    );
                    &tail[1..]
                } else {
                    tail
                };
                assert!(
                    matches!(
                        tail,
                        [
                            SelectedInstructionKind::MaterializeI64 { .. },
                            SelectedInstructionKind::CompareI64,
                            SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
                        ]
                    ),
                    "{ops:?}"
                );
            }
        }

        let mut div1024 = build_fn(false, 1024);
        assert!(
            super::strength_reduce::strength_reduce_constant_multiplies(
                &mut div1024,
                &env,
                &keys,
                gpr_class
            ),
            "{target:?}: u64 / 1024 must reduce to ShiftRightU64Immediate(10)"
        );
        assert_eq!(
            div1024.blocks[0].instructions.last().unwrap().kind,
            SelectedInstructionKind::ShiftRightU64Immediate { shift: 10 }
        );

        let mut div1 = build_fn(false, 1);
        assert!(super::strength_reduce::strength_reduce_constant_multiplies(
            &mut div1, &env, &keys, gpr_class
        ));
        assert_eq!(
            div1.blocks[0].instructions.last().unwrap().kind,
            SelectedInstructionKind::CopyI64
        );

        let mut rem1024 = build_fn(true, 1024);
        assert!(
            super::strength_reduce::strength_reduce_constant_multiplies(
                &mut rem1024,
                &env,
                &keys,
                gpr_class
            ),
            "{target:?}: u64 % 1024 must reduce to BitwiseAndI64Mask(10)"
        );
        assert_eq!(
            rem1024.blocks[0].instructions.last().unwrap().kind,
            SelectedInstructionKind::BitwiseAndI64Mask { width: 10 }
        );

        let mut rem1 = build_fn(true, 1);
        assert!(super::strength_reduce::strength_reduce_constant_multiplies(
            &mut rem1, &env, &keys, gpr_class
        ));
        assert_eq!(
            rem1.blocks[0].instructions.last().unwrap().kind,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(0)
            }
        );

        let mut rem2p32 = build_fn(true, 1u64 << 32);
        assert!(super::strength_reduce::strength_reduce_constant_multiplies(
            &mut rem2p32,
            &env,
            &keys,
            gpr_class
        ));
        assert_eq!(
            rem2p32.blocks[0].instructions.last().unwrap().kind,
            if is_x86 {
                SelectedInstructionKind::ZeroExtendU32
            } else {
                SelectedInstructionKind::BitwiseAndI64Mask { width: 32 }
            }
        );

        let mut rem2p33 = build_fn(true, 1u64 << 33);
        let reduced_2p33 = super::strength_reduce::strength_reduce_constant_multiplies(
            &mut rem2p33,
            &env,
            &keys,
            gpr_class,
        );
        assert!(
            reduced_2p33,
            "{target:?}: u64 % 2^33 must reduce to mask/and without hardware divide"
        );
        assert_eq!(
            rem2p33.blocks[0].instructions.last().unwrap().kind,
            if is_x86 {
                SelectedInstructionKind::BitwiseAndI64
            } else {
                SelectedInstructionKind::BitwiseAndI64Mask { width: 33 }
            }
        );
        if is_x86 {
            assert!(rem2p33.blocks[0].instructions.iter().any(|inst| {
                inst.kind
                    == SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned((1u128 << 33) - 1),
                    }
            }));
        }
        selected_instructions::verify_selected_function_invariants(&rem2p33).unwrap();

        let mut div10 = build_fn(false, 10);
        assert!(
            super::strength_reduce::strength_reduce_constant_multiplies(
                &mut div10, &env, &keys, gpr_class
            ),
            "{target:?}: non-power-of-two u64 / 10 must reduce via MultiplyHighU64"
        );
        assert!(
            div10.blocks[0]
                .instructions
                .iter()
                .any(|inst| matches!(inst.kind, SelectedInstructionKind::MultiplyHighU64)),
            "{target:?}: u64 / 10 must emit MultiplyHighU64"
        );
        assert!(
            !div10.blocks[0]
                .instructions
                .iter()
                .any(|inst| matches!(inst.kind, SelectedInstructionKind::ExactDivideU64 { .. })),
            "{target:?}: u64 / 10 must remove ExactDivideU64"
        );

        let mut rem10 = build_fn(true, 10);
        assert!(
            super::strength_reduce::strength_reduce_constant_multiplies(
                &mut rem10, &env, &keys, gpr_class
            ),
            "{target:?}: non-power-of-two u64 % 10 must reduce via MultiplyHighU64"
        );
        assert!(
            rem10.blocks[0]
                .instructions
                .iter()
                .any(|inst| matches!(inst.kind, SelectedInstructionKind::MultiplyHighU64)),
            "{target:?}: u64 % 10 must emit MultiplyHighU64"
        );
        assert_eq!(
            rem10.blocks[0].instructions.last().unwrap().kind,
            SelectedInstructionKind::WrappingSubtractI64,
            "{target:?}: u64 % 10 must end with WrappingSubtractI64"
        );

        let mut div7 = build_fn(false, 7);
        assert!(
            super::strength_reduce::strength_reduce_constant_multiplies(
                &mut div7, &env, &keys, gpr_class
            ),
            "{target:?}: add-indicator u64 / 7 must reduce via MultiplyHighU64"
        );
        assert!(
            div7.blocks[0]
                .instructions
                .iter()
                .any(|inst| matches!(inst.kind, SelectedInstructionKind::WrappingAddI64)),
            "{target:?}: add-indicator u64 / 7 must emit WrappingAddI64"
        );

        let mut div0 = build_fn(false, 0);
        assert!(
            !super::strength_reduce::strength_reduce_constant_multiplies(
                &mut div0, &env, &keys, gpr_class
            ),
            "{target:?}: u64 / 0 must stay untouched"
        );

        let build_signed_fn = |is_rem: bool, divisor: i64| -> SelectedFunction {
            let mut f = build_fn(is_rem, divisor as u64);
            let last = f.blocks[0].instructions.last_mut().unwrap();
            let (obligation, accepted_fact) = if let SelectedInstructionKind::ExactDivideU64 {
                obligation,
                accepted_fact,
            }
            | SelectedInstructionKind::ExactRemainderU64 {
                obligation,
                accepted_fact,
            } = last.kind
            {
                (obligation, accepted_fact)
            } else {
                unreachable!()
            };
            last.kind = if is_rem {
                SelectedInstructionKind::ExactRemainderI64 {
                    obligation,
                    accepted_fact,
                }
            } else {
                SelectedInstructionKind::ExactDivideI64 {
                    obligation,
                    accepted_fact,
                }
            };
            f
        };

        let mut sdiv8 = build_signed_fn(false, 8);
        assert!(
            super::strength_reduce::strength_reduce_constant_multiplies(
                &mut sdiv8, &env, &keys, gpr_class
            ),
            "{target:?}: signed i64 / 8 must reduce to shift-bias"
        );
        assert_eq!(
            sdiv8.blocks[0].instructions.last().unwrap().kind,
            SelectedInstructionKind::ShiftRightI64Immediate { shift: 3 }
        );

        let mut sdiv10 = build_signed_fn(false, 10);
        assert!(
            super::strength_reduce::strength_reduce_constant_multiplies(
                &mut sdiv10,
                &env,
                &keys,
                gpr_class
            ),
            "{target:?}: signed i64 / 10 must reduce via MultiplyHighI64"
        );
        assert!(
            sdiv10.blocks[0]
                .instructions
                .iter()
                .any(|inst| matches!(inst.kind, SelectedInstructionKind::MultiplyHighI64)),
            "{target:?}: signed i64 / 10 must emit MultiplyHighI64"
        );

        let mut srem10 = build_signed_fn(true, 10);
        assert!(
            super::strength_reduce::strength_reduce_constant_multiplies(
                &mut srem10,
                &env,
                &keys,
                gpr_class
            ),
            "{target:?}: signed i64 % 10 must reduce via MultiplyHighI64"
        );
        assert_eq!(
            srem10.blocks[0].instructions.last().unwrap().kind,
            SelectedInstructionKind::WrappingSubtractI64
        );

        // Multi-instruction div/rem expansion must settle work once (only on the
        // final instruction) so AArch64 shifted-ALU fusion never produces
        // duplicate WorkSettlement sites (`WorkProvenanceMismatch`).
        let work_op = semantic_vocabulary::OperationId::new(16).unwrap();
        let attach_work = |f: &mut SelectedFunction| {
            let last = f.blocks[0].instructions.last_mut().unwrap();
            last.provenance = SelectedInstructionProvenance::from_data(
                selected_instructions::SelectedInstructionProvenanceData {
                    operations: vec![work_op],
                    work: vec![operation_evidence::provenance::WorkSettlement {
                        site: operation_evidence::provenance::PsiProvenance::Operation(work_op),
                        units: 1,
                    }],
                    ..Default::default()
                },
            );
        };
        for mut f in [build_signed_fn(true, 1024), build_fn(true, 10)] {
            attach_work(&mut f);
            assert!(super::strength_reduce::strength_reduce_constant_multiplies(
                &mut f, &env, &keys, gpr_class
            ));
            super::strength_reduce::fuse_shifted_alu_and_adds(&mut f, &env, &keys, gpr_class);
            let total_work: usize = f.blocks[0]
                .instructions
                .iter()
                .map(|inst| inst.provenance.work.len())
                .sum();
            assert_eq!(
                total_work, 1,
                "{target:?}: div/rem expansion must keep exactly one work settlement"
            );
            assert!(
                f.blocks[0]
                    .instructions
                    .iter()
                    .all(|inst| inst.provenance.work_settles_only_claimed_sites()),
                "{target:?}: every expanded/fused instruction must satisfy work_settles_only_claimed_sites"
            );
        }
    }
}

#[test]
fn fuse_shifted_alu_and_adds_across_targets() {
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedBlocks, SelectedFunction,
        SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
        SelectedInstructionKind, SelectedInstructionProvenance, SelectedTerminator, ShiftDirection,
        ShiftedAluOp, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ScalarType, ValueId,
    };

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let is_aarch64 = target == NativeTarget::macos_arm64();
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let shift_row = env.constraint(keys.extend_integer_word).unwrap();
        let gpr_class = shift_row.operands[0].class;
        let add_row = env.constraint(keys.add_i64).unwrap();
        let ret_row = env.constraint(keys.return_i64).unwrap();

        let mk_vreg = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
            id: VirtualRegisterId(id),
            class: gpr_class,
            scalar_type: u64_ty,
            origin,
            definition_site: None,
            entry_fixed_view: None,
        };
        let mk_inst = |id: u32,
                       kind: SelectedInstructionKind,
                       key: register_model::RegisterConstraintKey,
                       row: &register_model::RegisterInstructionConstraint,
                       regs: &[VirtualRegisterId]| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: (super::make_operands(row, regs)).into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        };

        let build_pair = |sh_kind: SelectedInstructionKind,
                          alu_kind: SelectedInstructionKind,
                          alu_key: register_model::RegisterConstraintKey,
                          shift_on_lhs: bool,
                          extra_use: bool|
         -> SelectedFunction {
            let alu_row = env.constraint(alu_key).unwrap();
            let (op0, op1) = if shift_on_lhs {
                (VirtualRegisterId(2), VirtualRegisterId(1))
            } else {
                (VirtualRegisterId(1), VirtualRegisterId(2))
            };
            let mut insts = vec![
                mk_inst(
                    0,
                    sh_kind,
                    keys.extend_integer_word,
                    shift_row,
                    &[VirtualRegisterId(0), VirtualRegisterId(2)],
                ),
                mk_inst(
                    1,
                    alu_kind,
                    alu_key,
                    alu_row,
                    &[op0, op1, VirtualRegisterId(3)],
                ),
            ];
            if extra_use {
                insts.push(mk_inst(
                    2,
                    SelectedInstructionKind::WrappingAddI64,
                    keys.add_i64,
                    add_row,
                    &[
                        VirtualRegisterId(3),
                        VirtualRegisterId(2),
                        VirtualRegisterId(3),
                    ],
                ));
            }
            SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: Default::default(),
                    structural: None,
                    local_storage_slots: Vec::new(),
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    boundary_settlements: Vec::new(),
                    memory_accesses: Vec::new(),
                    virtual_registers: vec![
                        mk_vreg(
                            0,
                            VirtualRegisterOrigin::EntryParameter {
                                parameter_index: 0,
                                source_value: ValueId::new(1).unwrap(),
                            },
                        ),
                        mk_vreg(
                            1,
                            VirtualRegisterOrigin::EntryParameter {
                                parameter_index: 1,
                                source_value: ValueId::new(2).unwrap(),
                            },
                        ),
                        mk_vreg(
                            2,
                            VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(0),
                                operand: 1,
                            },
                        ),
                        mk_vreg(
                            3,
                            VirtualRegisterOrigin::InstructionResult {
                                instruction: SelectedInstructionId(1),
                                source_value: ValueId::new(3).unwrap(),
                            },
                        ),
                    ],
                    structural_block_parameters: Vec::new(),
                }),
                entry_block: SelectedBlockId(0),
                blocks: SelectedBlocks::from(vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: insts,
                    terminator: SelectedTerminator::Return {
                        instruction: mk_inst(
                            4,
                            SelectedInstructionKind::ReturnScalar,
                            keys.return_i64,
                            ret_row,
                            &[VirtualRegisterId(3)],
                        ),
                        psi_return_edge: EdgeId::new(1).unwrap(),
                    },
                }]),
            }
        };

        // lsl #3 + add -> AddShiftedLeftI64(3) on both targets.
        let mut add3 = build_pair(
            SelectedInstructionKind::ShiftLeftI64Immediate { shift: 3 },
            SelectedInstructionKind::WrappingAddI64,
            keys.add_i64,
            false,
            false,
        );
        assert!(super::strength_reduce::fuse_shifted_alu_and_adds(
            &mut add3, &env, &keys, gpr_class
        ));
        assert_eq!(add3.blocks[0].instructions.len(), 1);
        assert_eq!(
            add3.blocks[0].instructions[0].kind,
            SelectedInstructionKind::AddShiftedLeftI64 { shift: 3 }
        );

        for (producer, direction) in [
            (
                SelectedInstructionKind::ShiftRightU64Immediate { shift: 63 },
                ShiftDirection::RightUnsigned,
            ),
            (
                SelectedInstructionKind::ShiftRightI64Immediate { shift: 63 },
                ShiftDirection::RightSigned,
            ),
        ] {
            for shifted_lhs in [false, true] {
                let mut pair = build_pair(
                    producer,
                    SelectedInstructionKind::WrappingAddI64,
                    keys.add_i64,
                    shifted_lhs,
                    false,
                );
                assert_eq!(
                    super::strength_reduce::fuse_shifted_alu_and_adds(
                        &mut pair, &env, &keys, gpr_class
                    ),
                    is_aarch64
                );
                if is_aarch64 {
                    assert_eq!(pair.blocks[0].instructions.len(), 1);
                    assert_eq!(
                        pair.blocks[0].instructions[0].kind,
                        SelectedInstructionKind::ShiftedAluI64 {
                            op: ShiftedAluOp::Add,
                            shift_kind: direction,
                            shift: 63
                        }
                    );
                }
            }
        }

        // lsl #4 + ExactAddI64 -> AddShiftedLeftI64(4) on AArch64 only (exceeds x86-64 lea scale 8).
        let mut add4 = build_pair(
            SelectedInstructionKind::ShiftLeftI64Immediate { shift: 4 },
            SelectedInstructionKind::ExactAddI64 {
                obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
                accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes(
                    [9u8; 32],
                ),
            },
            keys.add_i64,
            true,
            false,
        );
        let fused_add4 =
            super::strength_reduce::fuse_shifted_alu_and_adds(&mut add4, &env, &keys, gpr_class);
        assert_eq!(fused_add4, is_aarch64);
        if is_aarch64 {
            assert_eq!(add4.blocks[0].instructions.len(), 1);
            assert_eq!(
                add4.blocks[0].instructions[0].kind,
                SelectedInstructionKind::AddShiftedLeftI64 { shift: 4 }
            );
        }

        // lsl #8 + orr -> ShiftedAluI64(BitwiseOr, Left, 8) on AArch64 only.
        let mut or8 = build_pair(
            SelectedInstructionKind::ShiftLeftI64Immediate { shift: 8 },
            SelectedInstructionKind::BitwiseOrI64,
            keys.add_i64,
            true,
            false,
        );
        let fused_or8 =
            super::strength_reduce::fuse_shifted_alu_and_adds(&mut or8, &env, &keys, gpr_class);
        assert_eq!(fused_or8, is_aarch64);
        if is_aarch64 {
            assert_eq!(or8.blocks[0].instructions.len(), 1);
            assert_eq!(
                or8.blocks[0].instructions[0].kind,
                SelectedInstructionKind::ShiftedAluI64 {
                    op: ShiftedAluOp::BitwiseOr,
                    shift_kind: ShiftDirection::Left,
                    shift: 8,
                }
            );
        }

        // Non-commutative subtract: RHS lsr #7 fuses on AArch64, LHS must not fuse.
        let mut sub_rhs = build_pair(
            SelectedInstructionKind::ShiftRightU64Immediate { shift: 7 },
            SelectedInstructionKind::WrappingSubtractI64,
            keys.add_i64,
            false,
            false,
        );
        assert_eq!(
            super::strength_reduce::fuse_shifted_alu_and_adds(&mut sub_rhs, &env, &keys, gpr_class),
            is_aarch64
        );
        let mut sub_lhs = build_pair(
            SelectedInstructionKind::ShiftRightU64Immediate { shift: 7 },
            SelectedInstructionKind::WrappingSubtractI64,
            keys.add_i64,
            true,
            false,
        );
        assert!(
            !super::strength_reduce::fuse_shifted_alu_and_adds(
                &mut sub_lhs,
                &env,
                &keys,
                gpr_class
            ),
            "{target:?}: non-commutative subtract must not fuse LHS shift"
        );

        for (shift, shifted_lhs, multi_use) in [
            (0, false, false),
            (31, false, false),
            (32, false, false),
            (63, false, false),
            (64, false, false),
            (7, true, false),
            (7, false, true),
        ] {
            let mut pair = build_pair(
                SelectedInstructionKind::ShiftRightI64Immediate { shift },
                SelectedInstructionKind::WrappingAddI64,
                keys.add_i64,
                shifted_lhs,
                multi_use,
            );
            let inputs = if shifted_lhs {
                [VirtualRegisterId(2), VirtualRegisterId(1)]
            } else {
                [VirtualRegisterId(1), VirtualRegisterId(2)]
            };
            let compare = mk_inst(
                1,
                SelectedInstructionKind::CompareI64,
                keys.compare_i64,
                env.constraint(keys.compare_i64).unwrap(),
                &inputs,
            );
            let flags = compare.implicit_defs;
            pair.blocks[0].instructions[1] = compare;
            let fused = super::strength_reduce::fuse_shifted_alu_and_adds(
                &mut pair, &env, &keys, gpr_class,
            );
            assert_eq!(
                fused,
                is_aarch64 && shift < 64 && !shifted_lhs && !multi_use
            );
            if fused {
                let [cmp] = pair.blocks[0].instructions.as_slice() else {
                    panic!("expected only a compare")
                };
                assert_eq!(
                    cmp.kind,
                    SelectedInstructionKind::CompareShiftedI64 {
                        shift_kind: ShiftDirection::RightSigned,
                        shift
                    }
                );
                assert_eq!(cmp.operands[0].virtual_register, VirtualRegisterId(1));
                assert_eq!(cmp.operands[1].virtual_register, VirtualRegisterId(0));
                assert_eq!(cmp.implicit_defs, flags);
            }
        }

        if is_aarch64 {
            for (reader, expect_tst) in [
                (SelectedInstructionKind::MaterializeBooleanEqual, true),
                (
                    SelectedInstructionKind::MaterializeBooleanU64LessThan,
                    false,
                ),
            ] {
                let mut pair = build_pair(
                    SelectedInstructionKind::ShiftLeftI64Immediate { shift: 31 },
                    SelectedInstructionKind::BitwiseAndI64,
                    keys.add_i64,
                    false,
                    false,
                );
                let block = &mut pair.blocks[0];
                block.instructions.push(mk_inst(
                    2,
                    SelectedInstructionKind::CompareI64Zero,
                    keys.compare_i64_zero,
                    env.constraint(keys.compare_i64_zero).unwrap(),
                    &[VirtualRegisterId(3)],
                ));
                block.instructions.push(mk_inst(
                    3,
                    reader,
                    keys.materialize_boolean,
                    env.constraint(keys.materialize_boolean).unwrap(),
                    &[VirtualRegisterId(1)],
                ));
                if let SelectedTerminator::Return { instruction, .. } = &mut block.terminator {
                    instruction.operands[0].virtual_register = VirtualRegisterId(1);
                }
                for immediate in [
                    semantic_vocabulary::IntegerValue::Signed(0),
                    semantic_vocabulary::IntegerValue::Unsigned(0),
                    semantic_vocabulary::IntegerValue::Unsigned(1),
                ] {
                    let mut modified = pair.clone();
                    modified.blocks[0].instructions[2] = mk_inst(
                        2,
                        SelectedInstructionKind::CompareI64Immediate { immediate },
                        keys.compare_i64_immediate,
                        env.constraint(keys.compare_i64_immediate).unwrap(),
                        &[VirtualRegisterId(3)],
                    );
                    super::strength_reduce::fuse_shifted_alu_and_adds(
                        &mut modified,
                        &env,
                        &keys,
                        gpr_class,
                    );
                    assert_eq!(
                        modified.blocks[0].instructions.iter().any(|i| matches!(
                            i.kind,
                            SelectedInstructionKind::TestShiftedI64 { .. }
                        )),
                        expect_tst && immediate != semantic_vocabulary::IntegerValue::Unsigned(1)
                    );
                }
                let mut cross_block = pair.clone();
                let predecessor = &mut cross_block.blocks[0];
                let reader = predecessor.instructions.pop().unwrap();
                let return_term = std::mem::replace(
                    &mut predecessor.terminator,
                    SelectedTerminator::Jump {
                        instruction: mk_inst(
                            5,
                            SelectedInstructionKind::Jump,
                            keys.jump,
                            env.constraint(keys.jump).unwrap(),
                            &[],
                        ),
                        successor: selected_instructions::SelectedSuccessor {
                            role: selected_instructions::SelectedSuccessorRole::Semantic,
                            psi_edge: Some(EdgeId::new(2).unwrap()),
                            block: SelectedBlockId(1),
                            source_target: BlockId::new(2).unwrap(),
                            bindings: vec![],
                            structural_bindings: vec![],
                            structural_case: None,
                            work: vec![],
                        },
                    },
                );
                cross_block.blocks.push(SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: vec![reader],
                    terminator: return_term,
                });
                assert!(super::strength_reduce::fuse_shifted_alu_and_adds(
                    &mut cross_block,
                    &env,
                    &keys,
                    gpr_class
                ));
                assert_eq!(
                    cross_block.blocks[0]
                        .instructions
                        .iter()
                        .any(|i| matches!(i.kind, SelectedInstructionKind::TestShiftedI64 { .. })),
                    expect_tst
                );
                assert!(super::strength_reduce::fuse_shifted_alu_and_adds(
                    &mut pair, &env, &keys, gpr_class
                ));
                let insts = &pair.blocks[0].instructions;
                assert_eq!(
                    insts.iter().any(|i| i.kind
                        == SelectedInstructionKind::TestShiftedI64 {
                            shift_kind: ShiftDirection::Left,
                            shift: 31
                        }),
                    expect_tst
                );
                assert_eq!(insts.len(), if expect_tst { 2 } else { 3 });
            }
        }

        if is_aarch64 {
            use SelectedInstructionKind as K;
            let ext = |id, kind, from, to| {
                mk_inst(
                    id,
                    kind,
                    keys.extend_integer_word,
                    shift_row,
                    &[VirtualRegisterId(from), VirtualRegisterId(to)],
                )
            };
            let compare_row = env.constraint(keys.compare_i64).unwrap();
            for (producer, dir, norm) in [
                (
                    K::ShiftLeftI64Immediate { shift: 31 },
                    ShiftDirection::Left,
                    K::ZeroExtendU32,
                ),
                (
                    K::ShiftRightU64Immediate { shift: 31 },
                    ShiftDirection::RightUnsigned,
                    K::ZeroExtendU32,
                ),
                (
                    K::ShiftRightI64Immediate { shift: 31 },
                    ShiftDirection::RightSigned,
                    K::SignExtendI32,
                ),
            ] {
                for (alu, op) in [
                    (K::WrappingAddI64, ShiftedAluOp::Add),
                    (K::WrappingSubtractI64, ShiftedAluOp::Subtract),
                    (K::BitwiseAndI64, ShiftedAluOp::BitwiseAnd),
                    (K::BitwiseOrI64, ShiftedAluOp::BitwiseOr),
                    (K::BitwiseXorI64, ShiftedAluOp::BitwiseXor),
                ] {
                    let mut pair = build_pair(producer, alu, keys.add_i64, false, false);
                    for id in 4..=8 {
                        std::sync::Arc::make_mut(&mut pair.contracts)
                            .virtual_registers
                            .push(mk_vreg(
                                id,
                                VirtualRegisterOrigin::InstructionScratch {
                                    instruction: SelectedInstructionId(id),
                                    operand: 1,
                                },
                            ));
                    }
                    let block = &mut pair.blocks[0];
                    block.instructions = vec![
                        ext(10, norm, 1, 4),
                        ext(11, norm, 0, 5),
                        ext(12, producer, 5, 2),
                        ext(13, norm, 2, 6),
                        mk_inst(
                            14,
                            alu,
                            keys.add_i64,
                            add_row,
                            &[
                                VirtualRegisterId(4),
                                VirtualRegisterId(6),
                                VirtualRegisterId(3),
                            ],
                        ),
                        ext(15, K::ZeroExtendU32, 3, 7),
                    ];
                    if let SelectedTerminator::Return { instruction, .. } = &mut block.terminator {
                        instruction.operands[0].virtual_register = VirtualRegisterId(7);
                    }
                    if op == ShiftedAluOp::Subtract {
                        for negative in 0..3 {
                            let mut checked = pair.clone();
                            let b = &mut checked.blocks[0];
                            match negative {
                                0 => b.instructions.insert(5, ext(18, K::CopyI64, 6, 8)),
                                1 => {
                                    b.instructions[4].operands[0].virtual_register =
                                        VirtualRegisterId(6);
                                    b.instructions[4].operands[1].virtual_register =
                                        VirtualRegisterId(4);
                                }
                                _ if dir != ShiftDirection::Left => {
                                    b.instructions[1].kind = K::CopyI64
                                }
                                _ => continue,
                            }
                            super::strength_reduce::fuse_shifted_alu_and_adds(
                                &mut checked,
                                &env,
                                &keys,
                                gpr_class,
                            );
                            assert!(
                                !checked.blocks[0]
                                    .instructions
                                    .iter()
                                    .any(|i| matches!(i.kind, K::ShiftedAluI32 { .. }))
                            );
                        }
                    }
                    let mut cmp = pair.clone();
                    let mut test = pair.clone();
                    assert!(super::strength_reduce::fuse_shifted_alu_and_adds(
                        &mut pair, &env, &keys, gpr_class
                    ));
                    let insts = &pair.blocks[0].instructions;
                    assert_eq!(insts.len(), 3);
                    assert_eq!(
                        insts[2].kind,
                        K::ShiftedAluI32 {
                            op,
                            shift_kind: dir,
                            shift: 31
                        }
                    );
                    assert_eq!(
                        insts[2]
                            .operands
                            .iter()
                            .map(|op| op.virtual_register.0)
                            .collect::<Vec<_>>(),
                        [4, 5, 7]
                    );
                    if op == ShiftedAluOp::BitwiseAnd {
                        let b = &mut test.blocks[0];
                        b.instructions.push(mk_inst(
                            16,
                            K::CompareI64Zero,
                            keys.compare_i64_zero,
                            env.constraint(keys.compare_i64_zero).unwrap(),
                            &[VirtualRegisterId(7)],
                        ));
                        b.instructions.push(mk_inst(
                            17,
                            K::MaterializeBooleanEqual,
                            keys.materialize_boolean,
                            env.constraint(keys.materialize_boolean).unwrap(),
                            &[VirtualRegisterId(8)],
                        ));
                        if let SelectedTerminator::Return { instruction, .. } = &mut b.terminator {
                            instruction.operands[0].virtual_register = VirtualRegisterId(8);
                        }
                        assert!(super::strength_reduce::fuse_shifted_alu_and_adds(
                            &mut test, &env, &keys, gpr_class
                        ));
                        assert_eq!(
                            test.blocks[0].instructions[2].kind,
                            K::TestShiftedI32 {
                                shift_kind: dir,
                                shift: 31
                            }
                        );
                    }
                    if op == ShiftedAluOp::Subtract {
                        let b = &mut cmp.blocks[0];
                        b.instructions.truncate(4);
                        b.instructions.push(mk_inst(
                            14,
                            K::CompareI64,
                            keys.compare_i64,
                            compare_row,
                            &[VirtualRegisterId(4), VirtualRegisterId(6)],
                        ));
                        b.instructions.push(mk_inst(
                            15,
                            K::MaterializeBooleanEqual,
                            keys.materialize_boolean,
                            env.constraint(keys.materialize_boolean).unwrap(),
                            &[VirtualRegisterId(7)],
                        ));
                        for (replacement, reader, fuses) in [
                            (producer, K::MaterializeBooleanEqual, true),
                            (
                                K::ShiftLeftI64Immediate { shift: 32 },
                                K::MaterializeBooleanEqual,
                                false,
                            ),
                            (
                                producer,
                                K::MaterializeBooleanI64LessThan,
                                norm == K::SignExtendI32,
                            ),
                        ] {
                            let mut checked = cmp.clone();
                            checked.blocks[0].instructions[2].kind = replacement;
                            checked.blocks[0].instructions[5].kind = reader;
                            super::strength_reduce::fuse_shifted_alu_and_adds(
                                &mut checked,
                                &env,
                                &keys,
                                gpr_class,
                            );
                            assert_eq!(
                                checked.blocks[0]
                                    .instructions
                                    .iter()
                                    .any(|i| matches!(i.kind, K::CompareShiftedI32 { .. })),
                                fuses
                            );
                        }
                    }
                }
            }
        }

        // Multi-use shift stays unfused.
        let mut multi_use = build_pair(
            SelectedInstructionKind::ShiftLeftI64Immediate { shift: 3 },
            SelectedInstructionKind::WrappingAddI64,
            keys.add_i64,
            false,
            true,
        );
        assert!(
            !super::strength_reduce::fuse_shifted_alu_and_adds(
                &mut multi_use,
                &env,
                &keys,
                gpr_class
            ),
            "{target:?}: multi-use shift must not fuse"
        );

        // ShiftRightU64Immediate + BitwiseAndI64Mask / ZeroExtendU8 -> ExtractBitsU64 on AArch64 only.
        let build_extract = |shift_kind: SelectedInstructionKind,
                             mask_kind: SelectedInstructionKind,
                             extra_use: bool| {
            let mut insts = vec![
                mk_inst(
                    0,
                    shift_kind,
                    keys.extend_integer_word,
                    shift_row,
                    &[VirtualRegisterId(0), VirtualRegisterId(2)],
                ),
                mk_inst(
                    1,
                    mask_kind,
                    keys.extend_integer_word,
                    shift_row,
                    &[VirtualRegisterId(2), VirtualRegisterId(3)],
                ),
            ];
            if extra_use {
                insts.push(mk_inst(
                    2,
                    SelectedInstructionKind::WrappingAddI64,
                    keys.add_i64,
                    add_row,
                    &[
                        VirtualRegisterId(3),
                        VirtualRegisterId(2),
                        VirtualRegisterId(3),
                    ],
                ));
            }
            SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: Default::default(),
                    structural: None,
                    local_storage_slots: Vec::new(),
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    boundary_settlements: Vec::new(),
                    memory_accesses: Vec::new(),
                    virtual_registers: vec![
                        mk_vreg(
                            0,
                            VirtualRegisterOrigin::EntryParameter {
                                parameter_index: 0,
                                source_value: ValueId::new(1).unwrap(),
                            },
                        ),
                        mk_vreg(
                            1,
                            VirtualRegisterOrigin::EntryParameter {
                                parameter_index: 1,
                                source_value: ValueId::new(2).unwrap(),
                            },
                        ),
                        mk_vreg(
                            2,
                            VirtualRegisterOrigin::InstructionScratch {
                                instruction: SelectedInstructionId(0),
                                operand: 1,
                            },
                        ),
                        mk_vreg(
                            3,
                            VirtualRegisterOrigin::InstructionResult {
                                instruction: SelectedInstructionId(1),
                                source_value: ValueId::new(3).unwrap(),
                            },
                        ),
                    ],
                    structural_block_parameters: Vec::new(),
                }),
                entry_block: SelectedBlockId(0),
                blocks: SelectedBlocks::from(vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: insts,
                    terminator: SelectedTerminator::Return {
                        instruction: mk_inst(
                            4,
                            SelectedInstructionKind::ReturnScalar,
                            keys.return_i64,
                            ret_row,
                            &[VirtualRegisterId(3)],
                        ),
                        psi_return_edge: EdgeId::new(1).unwrap(),
                    },
                }]),
            }
        };

        let mut ubfx_mask = build_extract(
            SelectedInstructionKind::ShiftRightU64Immediate { shift: 10 },
            SelectedInstructionKind::BitwiseAndI64Mask { width: 10 },
            false,
        );
        assert_eq!(
            super::strength_reduce::fuse_shifted_alu_and_adds(
                &mut ubfx_mask,
                &env,
                &keys,
                gpr_class
            ),
            is_aarch64
        );
        if is_aarch64 {
            assert_eq!(ubfx_mask.blocks[0].instructions.len(), 1);
            assert_eq!(
                ubfx_mask.blocks[0].instructions[0].kind,
                SelectedInstructionKind::ExtractBitsU64 {
                    shift: 10,
                    width: 10,
                }
            );
        }

        let mut ubfx_zext8 = build_extract(
            SelectedInstructionKind::ShiftRightU64Immediate { shift: 8 },
            SelectedInstructionKind::ZeroExtendU8,
            false,
        );
        assert_eq!(
            super::strength_reduce::fuse_shifted_alu_and_adds(
                &mut ubfx_zext8,
                &env,
                &keys,
                gpr_class
            ),
            is_aarch64
        );
        if is_aarch64 {
            assert_eq!(
                ubfx_zext8.blocks[0].instructions[0].kind,
                SelectedInstructionKind::ExtractBitsU64 { shift: 8, width: 8 }
            );
        }

        // Negative: shift + width > 64 or multi-use shift must not fuse.
        let mut ubfx_overflow = build_extract(
            SelectedInstructionKind::ShiftRightU64Immediate { shift: 60 },
            SelectedInstructionKind::ZeroExtendU8,
            false,
        );
        assert!(!super::strength_reduce::fuse_shifted_alu_and_adds(
            &mut ubfx_overflow,
            &env,
            &keys,
            gpr_class
        ));
        let mut ubfx_multi = build_extract(
            SelectedInstructionKind::ShiftRightU64Immediate { shift: 2 },
            SelectedInstructionKind::BitwiseAndI64Mask { width: 2 },
            true,
        );
        assert!(!super::strength_reduce::fuse_shifted_alu_and_adds(
            &mut ubfx_multi,
            &env,
            &keys,
            gpr_class
        ));

        for (shift, width, extra_use, legal_field) in [
            (12, 8, false, true),
            (48, 16, false, true),
            (63, 1, false, true),
            (49, 16, false, false),
            (12, 8, true, false),
        ] {
            let mut function = build_extract(
                SelectedInstructionKind::ShiftRightI64Immediate { shift },
                SelectedInstructionKind::BitwiseAndI64Mask { width },
                extra_use,
            );
            let changed = super::strength_reduce::fuse_shifted_alu_and_adds(
                &mut function,
                &env,
                &keys,
                gpr_class,
            );
            assert_eq!(changed, is_aarch64 && legal_field);
            if changed {
                let instructions = &function.blocks[0].instructions;
                assert_eq!(instructions.len(), 1);
                assert_eq!(
                    instructions[0].kind,
                    SelectedInstructionKind::ExtractBitsU64 { shift, width }
                );
                assert_eq!(
                    instructions[0].operands[0].virtual_register,
                    VirtualRegisterId(0)
                );
                assert_eq!(
                    instructions[0].operands[1].virtual_register,
                    VirtualRegisterId(3)
                );
            }
        }
    }
}

#[test]
fn logical_immediates_fold_across_aarch64_and_x86_64() {
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedBlocks, SelectedFunction,
        SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
        SelectedInstructionKind, SelectedInstructionProvenance, SelectedTerminator,
        VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, IntegerValue, MachineId, ScalarType, ValueId,
    };

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let is_aarch64 = target == NativeTarget::macos_arm64();
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let mat_row = env.constraint(keys.materialize_i64).unwrap();
        let sub_row = env.constraint(keys.subtract_i64).unwrap();
        let ret_row = env.constraint(keys.return_i64).unwrap();
        let gpr_class = mat_row.operands[0].class;

        let mk_vreg = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
            id: VirtualRegisterId(id),
            class: gpr_class,
            scalar_type: u64_ty,
            origin,
            definition_site: None,
            entry_fixed_view: None,
        };
        let mk_inst = |id: u32,
                       kind: SelectedInstructionKind,
                       key: register_model::RegisterConstraintKey,
                       row: &register_model::RegisterInstructionConstraint,
                       regs: &[VirtualRegisterId]| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: (super::make_operands(row, regs)).into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        };

        let run_case = |op: SelectedInstructionKind, mask: u64| -> SelectedInstructionKind {
            let mut func = SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: Default::default(),
                    structural: None,
                    local_storage_slots: Vec::new(),
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    boundary_settlements: Vec::new(),
                    memory_accesses: Vec::new(),
                    virtual_registers: vec![
                        mk_vreg(
                            0,
                            VirtualRegisterOrigin::EntryParameter {
                                parameter_index: 0,
                                source_value: ValueId::new(1).unwrap(),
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
                            VirtualRegisterOrigin::InstructionResult {
                                instruction: SelectedInstructionId(1),
                                source_value: ValueId::new(2).unwrap(),
                            },
                        ),
                    ],
                    structural_block_parameters: Vec::new(),
                }),
                entry_block: SelectedBlockId(0),
                blocks: SelectedBlocks::from(vec![SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![
                        mk_inst(
                            0,
                            SelectedInstructionKind::MaterializeI64 {
                                value: IntegerValue::Unsigned(u128::from(mask)),
                            },
                            keys.materialize_i64,
                            mat_row,
                            &[VirtualRegisterId(1)],
                        ),
                        mk_inst(
                            1,
                            op,
                            keys.subtract_i64,
                            sub_row,
                            &[
                                VirtualRegisterId(0),
                                VirtualRegisterId(1),
                                VirtualRegisterId(2),
                            ],
                        ),
                    ],
                    terminator: SelectedTerminator::Return {
                        instruction: mk_inst(
                            2,
                            SelectedInstructionKind::ReturnScalar,
                            keys.return_i64,
                            ret_row,
                            &[VirtualRegisterId(2)],
                        ),
                        psi_return_edge: EdgeId::new(1).unwrap(),
                    },
                }]),
            };
            super::cleanup::fold_scalar_immediates(&mut func, &env, &keys, |_| false);
            func.blocks[0].instructions.last().unwrap().kind
        };

        // 0x3c and 1 are valid logical immediates on both AArch64 and x86-64.
        assert_eq!(
            run_case(SelectedInstructionKind::BitwiseOrI64, 1),
            SelectedInstructionKind::BitwiseOrI64Immediate { mask: 1 }
        );
        assert_eq!(
            run_case(SelectedInstructionKind::BitwiseXorI64, 0x3c),
            SelectedInstructionKind::BitwiseXorI64Immediate { mask: 0x3c }
        );
        assert_eq!(
            run_case(SelectedInstructionKind::BitwiseAndI64, 0x3c),
            SelectedInstructionKind::BitwiseAndI64Immediate { mask: 0x3c }
        );

        // 0x8000_0000_0000_0000 fits AArch64 bitmask immediates, not x86-64 sign-extended i32.
        assert_eq!(
            run_case(
                SelectedInstructionKind::BitwiseXorI64,
                0x8000_0000_0000_0000
            ),
            if is_aarch64 {
                SelectedInstructionKind::BitwiseXorI64Immediate {
                    mask: 0x8000_0000_0000_0000,
                }
            } else {
                SelectedInstructionKind::BitwiseXorI64
            }
        );

        // 0xa5 fits x86-64 imm8, not AArch64 bitmask immediates.
        assert_eq!(
            run_case(SelectedInstructionKind::BitwiseXorI64, 0xa5),
            if is_aarch64 {
                SelectedInstructionKind::BitwiseXorI64
            } else {
                SelectedInstructionKind::BitwiseXorI64Immediate { mask: 0xa5 }
            }
        );
    }
}

#[test]
fn fold_packed_128_indexed_across_targets() {
    use register_model::{RegisterConstraintKey, RegisterOperandAccess};

    let u64_ty =
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 type"));
    let u128_ty =
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).expect("u128 type"));
    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   key: RegisterConstraintKey,
                   row: &register_model::RegisterInstructionConstraint,
                   vregs: &[VirtualRegisterId]| {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: (super::make_operands(row, vregs)).into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        }
    };

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let env = register_environment::baseline_target_register_environment(target)
            .expect("register environment");
        let keys = env.selected_keys();
        let is_aarch64 = target == NativeTarget::macos_arm64();
        let gpr_class = env.constraint(keys.add_i64).unwrap().operands[0].class;
        let load128_key = keys.packed_load_128.expect("packed_load_128");
        let store128_key = keys.packed_store_128.expect("packed_store_128");
        let load128_row = env.constraint(load128_key).unwrap();
        let store128_row = env.constraint(store128_key).unwrap();
        let vec_class = load128_row.operands[1].class;
        let add_row = env.constraint(keys.add_i64).unwrap();
        let shift_row = env.constraint(keys.extend_integer_word).unwrap();
        let copy_row = env.constraint(keys.copy_i64).unwrap();
        let ret_row = env.constraint(keys.return_unit).unwrap();

        let make_func = |insts: Vec<SelectedInstruction>, num_gpr: u32| SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                boundary_settlements: Vec::new(),
                memory_accesses: Vec::new(),
                virtual_registers: (0..num_gpr)
                    .map(|id| VirtualRegister {
                        id: VirtualRegisterId(id),
                        class: gpr_class,
                        scalar_type: u64_ty,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            parameter_index: id as usize,
                            source_value: ValueId::new(u64::from(id) + 1).unwrap(),
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    })
                    .chain(std::iter::once(VirtualRegister {
                        id: VirtualRegisterId(10),
                        class: vec_class,
                        scalar_type: u128_ty,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(2),
                            operand: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    }))
                    .collect(),
                structural_block_parameters: Vec::new(),
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: insts,
                terminator: SelectedTerminator::Return {
                    instruction: mk_inst(
                        99,
                        SelectedInstructionKind::ReturnUnit,
                        keys.return_unit,
                        ret_row,
                        &[],
                    ),
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]),
        };

        // 1. Shift-by-4 + CopyI64 alias -> AArch64 folds scale=16; x86-64 falls back to scale=1.
        let mut func = if is_aarch64 {
            make_func(
                vec![
                    mk_inst(
                        0,
                        SelectedInstructionKind::AddShiftedLeftI64 { shift: 4 },
                        keys.add_i64,
                        add_row,
                        &[
                            VirtualRegisterId(0),
                            VirtualRegisterId(1),
                            VirtualRegisterId(2),
                        ],
                    ),
                    mk_inst(
                        1,
                        SelectedInstructionKind::CopyI64,
                        keys.copy_i64,
                        copy_row,
                        &[VirtualRegisterId(2), VirtualRegisterId(3)],
                    ),
                    mk_inst(
                        2,
                        SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                        load128_key,
                        load128_row,
                        &[VirtualRegisterId(3), VirtualRegisterId(10)],
                    ),
                    mk_inst(
                        3,
                        SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                        store128_key,
                        store128_row,
                        &[VirtualRegisterId(2), VirtualRegisterId(10)],
                    ),
                ],
                4,
            )
        } else {
            make_func(
                vec![
                    mk_inst(
                        0,
                        SelectedInstructionKind::ShiftLeftI64Immediate { shift: 4 },
                        keys.extend_integer_word,
                        shift_row,
                        &[VirtualRegisterId(1), VirtualRegisterId(2)],
                    ),
                    mk_inst(
                        1,
                        SelectedInstructionKind::WrappingAddI64,
                        keys.add_i64,
                        add_row,
                        &[
                            VirtualRegisterId(0),
                            VirtualRegisterId(2),
                            VirtualRegisterId(3),
                        ],
                    ),
                    mk_inst(
                        2,
                        SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                        load128_key,
                        load128_row,
                        &[VirtualRegisterId(3), VirtualRegisterId(10)],
                    ),
                    mk_inst(
                        3,
                        SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                        store128_key,
                        store128_row,
                        &[VirtualRegisterId(3), VirtualRegisterId(10)],
                    ),
                ],
                4,
            )
        };
        assert!(super::address_mode_fold::fold_load_store_addressing_modes(
            &mut func,
            &env,
            &keys,
            gpr_class,
            |_| false,
        ));
        let expected_scale = if is_aarch64 { 16 } else { 1 };
        let load_inst = &func.blocks[0].instructions[2];
        let store_inst = &func.blocks[0].instructions[3];
        assert_eq!(
            load_inst.kind,
            SelectedInstructionKind::PackedLoad128Indexed {
                byte_offset: 0,
                scale: expected_scale,
            }
        );
        assert_eq!(load_inst.operands[0].virtual_register, VirtualRegisterId(0));
        assert_eq!(load_inst.operands[2].access, RegisterOperandAccess::Def);
        assert_eq!(
            store_inst.kind,
            SelectedInstructionKind::PackedStore128Indexed {
                byte_offset: 0,
                scale: expected_scale,
            }
        );

        // 2. Non-zero byte_offset + scale=8: x86-64 folds [base + idx*8 + 16]; AArch64 rejects.
        let mut func_disp = make_func(
            vec![
                mk_inst(
                    0,
                    SelectedInstructionKind::ShiftLeftI64Immediate { shift: 3 },
                    keys.extend_integer_word,
                    shift_row,
                    &[VirtualRegisterId(1), VirtualRegisterId(2)],
                ),
                mk_inst(
                    1,
                    SelectedInstructionKind::WrappingAddI64,
                    keys.add_i64,
                    add_row,
                    &[
                        VirtualRegisterId(0),
                        VirtualRegisterId(2),
                        VirtualRegisterId(3),
                    ],
                ),
                mk_inst(
                    2,
                    SelectedInstructionKind::PackedLoad128 { byte_offset: 16 },
                    load128_key,
                    load128_row,
                    &[VirtualRegisterId(3), VirtualRegisterId(10)],
                ),
            ],
            4,
        );
        super::address_mode_fold::fold_load_store_addressing_modes(
            &mut func_disp,
            &env,
            &keys,
            gpr_class,
            |_| false,
        );
        let disp_load = &func_disp.blocks[0].instructions[2];
        if is_aarch64 {
            assert_eq!(
                disp_load.kind,
                SelectedInstructionKind::PackedLoad128 { byte_offset: 16 }
            );
        } else {
            assert_eq!(
                disp_load.kind,
                SelectedInstructionKind::PackedLoad128Indexed {
                    byte_offset: 16,
                    scale: 8,
                }
            );
        }
    }
}

#[test]
fn pairs_aarch64_adjacent_loads_and_stores_and_respects_hazards_and_target() {
    use semantic_vocabulary::{IntegerSign, IntegerType, OperationId, PlaceId, ScalarType};

    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let u128_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());
    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   constraint: RegisterConstraintKey,
                   row: &RegisterInstructionConstraint,
                   vregs: &[VirtualRegisterId]| {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint,
            operands: (super::make_operands(row, vregs)).into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        }
    };
    let entry_vreg =
        |id: u32, class: RegisterClassId, scalar_type: ScalarType, idx: usize| VirtualRegister {
            id: VirtualRegisterId(id),
            class,
            scalar_type,
            origin: VirtualRegisterOrigin::EntryParameter {
                parameter_index: idx,
                source_value: ValueId::new(u64::from(id) + 1).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        };
    let scratch_vreg =
        |id: u32, class: RegisterClassId, scalar_type: ScalarType, inst: u32, operand: u16| {
            VirtualRegister {
                id: VirtualRegisterId(id),
                class,
                scalar_type,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(inst),
                    operand,
                },
                definition_site: None,
                entry_fixed_view: None,
            }
        };

    // Positive AArch64 case:
    // - Descending Load64(base, 16) + Load64(base, 8) -> Load64Pair(base, 8) with [base, dst_8, dst_16]
    // - Store64(out, 8, v1) + pure WrappingSubtractI64(v2 = dst_16 - dst_8) + Store64(out, 16, v2)
    //   -> WrappingSubtractI64 followed by Store64Pair(out, 8) with [out, v1, v2]
    // - Interleaved 32-byte copy from external `src` into non-escaping `Local` slot `local_slot`:
    //   PackedLoad128(src, 0); PackedStore128(local_ptr, 0); PackedLoad128(src, 16); PackedStore128(local_ptr, 16)
    //   -> PackedLoad128Pair(src, 0) + PackedStore128Pair(local_ptr, 0)
    // Negative cases:
    // - Intervening aliasing external Store blocks Load64 pairing
    // - Non-AArch64 target (linux_x64) is a complete no-op
    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let gpr_class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
        let vec_class = env
            .constraint(keys.packed_load_128.unwrap())
            .unwrap()
            .operands[1]
            .class;
        let load64_key = keys.load64.unwrap();
        let load64_row = env.constraint(load64_key).unwrap();
        let store_key = keys.store.unwrap();
        let store_row = env.constraint(store_key).unwrap();
        let sub_row = env.constraint(keys.subtract_i64).unwrap();
        let frame_key = keys.frame_address.unwrap();
        let frame_row = env.constraint(frame_key).unwrap();
        let load128_key = keys.packed_load_128.unwrap();
        let load128_row = env.constraint(load128_key).unwrap();
        let store128_key = keys.packed_store_128.unwrap();
        let store128_row = env.constraint(store128_key).unwrap();
        let ret_row = env.constraint(keys.return_unit).unwrap();

        let local_slot = LocalStorageSlotId::Structural {
            operation: OperationId::new(1).unwrap(),
            place: PlaceId::new(1).unwrap(),
        };
        let local_frame = FrameStorageSlotId::Local(local_slot);

        let mut func = SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                local_storage_slots: vec![SelectedLocalStorageSlot {
                    id: local_slot,
                    byte_size: 32,
                    alignment: 16,
                    reason: selected_instructions::StackSlotReason::for_test_slot(local_slot),
                }],
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                boundary_settlements: Vec::new(),
                memory_accesses: Vec::new(),
                virtual_registers: vec![
                    entry_vreg(0, gpr_class, u64_ty, 0),        // 0: base_in
                    entry_vreg(1, gpr_class, u64_ty, 1),        // 1: out_ext
                    entry_vreg(2, gpr_class, u64_ty, 2),        // 2: src_vec
                    entry_vreg(3, gpr_class, u64_ty, 3),        // 3: alias_ptr
                    scratch_vreg(4, gpr_class, u64_ty, 0, 1),   // 4: dst_16
                    scratch_vreg(5, gpr_class, u64_ty, 1, 1),   // 5: dst_8
                    scratch_vreg(6, gpr_class, u64_ty, 3, 2),   // 6: diff = dst_16 - dst_8
                    scratch_vreg(7, gpr_class, u64_ty, 5, 0),   // 7: local_slot_ptr
                    scratch_vreg(8, vec_class, u128_ty, 6, 1),  // 8: q0
                    scratch_vreg(9, vec_class, u128_ty, 8, 1),  // 9: q1
                    scratch_vreg(10, gpr_class, u64_ty, 10, 1), // 10: blocked_a
                    scratch_vreg(11, gpr_class, u64_ty, 12, 1), // 11: blocked_b
                ],
                structural_block_parameters: Vec::new(),
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    // Descending Load64 pair on base_in
                    mk_inst(
                        0,
                        SelectedInstructionKind::Load64 { byte_offset: 16 },
                        load64_key,
                        load64_row,
                        &[VirtualRegisterId(0), VirtualRegisterId(4)],
                    ),
                    mk_inst(
                        1,
                        SelectedInstructionKind::Load64 { byte_offset: 8 },
                        load64_key,
                        load64_row,
                        &[VirtualRegisterId(0), VirtualRegisterId(5)],
                    ),
                    // Pure-ALU-separated Store64 pair on out_ext
                    mk_inst(
                        2,
                        SelectedInstructionKind::Store {
                            byte_offset: 8,
                            byte_size: 8,
                        },
                        store_key,
                        store_row,
                        &[VirtualRegisterId(1), VirtualRegisterId(5)],
                    ),
                    mk_inst(
                        3,
                        SelectedInstructionKind::WrappingSubtractI64,
                        keys.subtract_i64,
                        sub_row,
                        &[
                            VirtualRegisterId(4),
                            VirtualRegisterId(5),
                            VirtualRegisterId(6),
                        ],
                    ),
                    mk_inst(
                        4,
                        SelectedInstructionKind::Store {
                            byte_offset: 16,
                            byte_size: 8,
                        },
                        store_key,
                        store_row,
                        &[VirtualRegisterId(1), VirtualRegisterId(6)],
                    ),
                    // Disjoint 32-byte copy: src_vec -> non-escaping Local slot
                    mk_inst(
                        5,
                        SelectedInstructionKind::FrameAddress {
                            slot: local_frame,
                            byte_offset: 0,
                        },
                        frame_key,
                        frame_row,
                        &[VirtualRegisterId(7)],
                    ),
                    mk_inst(
                        6,
                        SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                        load128_key,
                        load128_row,
                        &[VirtualRegisterId(2), VirtualRegisterId(8)],
                    ),
                    mk_inst(
                        7,
                        SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                        store128_key,
                        store128_row,
                        &[VirtualRegisterId(7), VirtualRegisterId(8)],
                    ),
                    mk_inst(
                        8,
                        SelectedInstructionKind::PackedLoad128 { byte_offset: 16 },
                        load128_key,
                        load128_row,
                        &[VirtualRegisterId(2), VirtualRegisterId(9)],
                    ),
                    mk_inst(
                        9,
                        SelectedInstructionKind::PackedStore128 { byte_offset: 16 },
                        store128_key,
                        store128_row,
                        &[VirtualRegisterId(7), VirtualRegisterId(9)],
                    ),
                    // Negative: aliasing external store between two Load64s must block pairing
                    mk_inst(
                        10,
                        SelectedInstructionKind::Load64 { byte_offset: 24 },
                        load64_key,
                        load64_row,
                        &[VirtualRegisterId(0), VirtualRegisterId(10)],
                    ),
                    mk_inst(
                        11,
                        SelectedInstructionKind::Store {
                            byte_offset: 0,
                            byte_size: 8,
                        },
                        store_key,
                        store_row,
                        &[VirtualRegisterId(3), VirtualRegisterId(10)],
                    ),
                    mk_inst(
                        12,
                        SelectedInstructionKind::Load64 { byte_offset: 32 },
                        load64_key,
                        load64_row,
                        &[VirtualRegisterId(0), VirtualRegisterId(11)],
                    ),
                ],
                terminator: SelectedTerminator::Return {
                    instruction: mk_inst(
                        13,
                        SelectedInstructionKind::ReturnUnit,
                        keys.return_unit,
                        ret_row,
                        &[],
                    ),
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]),
        };

        let changed = super::pair_memory::pair_aarch64_loads_and_stores(&mut func, &env, &keys);
        if target.architecture == target::Architecture::Aarch64 {
            assert!(changed);
            let insts = &func.blocks[0].instructions;
            // 1. Descending Load64(16) + Load64(8) -> Load64Pair(8) with [base_in, dst_8(5), dst_16(4)]
            assert_eq!(
                insts[0].kind,
                SelectedInstructionKind::Load64Pair { byte_offset: 8 }
            );
            assert_eq!(
                insts[0]
                    .operands
                    .iter()
                    .map(|o| o.virtual_register)
                    .collect::<Vec<_>>(),
                vec![
                    VirtualRegisterId(0),
                    VirtualRegisterId(5),
                    VirtualRegisterId(4)
                ]
            );
            // 2. Pure sub stays before Store64Pair(out_ext, 8) with [out_ext, dst_8(5), diff(6)]
            assert_eq!(insts[1].kind, SelectedInstructionKind::WrappingSubtractI64);
            assert_eq!(
                insts[2].kind,
                SelectedInstructionKind::Store64Pair { byte_offset: 8 }
            );
            assert_eq!(
                insts[2]
                    .operands
                    .iter()
                    .map(|o| o.virtual_register)
                    .collect::<Vec<_>>(),
                vec![
                    VirtualRegisterId(1),
                    VirtualRegisterId(5),
                    VirtualRegisterId(6)
                ]
            );
            // 3. Disjoint 32-byte copy collapsed to FrameAddress + PackedLoad128Pair + PackedStore128Pair
            assert!(matches!(
                insts[3].kind,
                SelectedInstructionKind::FrameAddress { .. }
            ));
            assert_eq!(
                insts[4].kind,
                SelectedInstructionKind::PackedLoad128Pair { byte_offset: 0 }
            );
            assert_eq!(
                insts[5].kind,
                SelectedInstructionKind::PackedStore128Pair {
                    byte_offset: 0,
                    streaming: false
                }
            );
            // 4. Aliasing external store prevented pairing of Load64(24) and Load64(32)
            assert_eq!(
                insts[6].kind,
                SelectedInstructionKind::Load64 { byte_offset: 24 }
            );
            assert_eq!(
                insts[7].kind,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8
                }
            );
            assert_eq!(
                insts[8].kind,
                SelectedInstructionKind::Load64 { byte_offset: 32 }
            );
            // All surviving virtual register origins remain valid after compaction.
            prune_dead_metadata(&mut func);
            renumber_function(&mut func);
            selected_instructions::invariants::verify_selected_function_invariants(&func)
                .expect("paired function must satisfy all selected-function invariants");
        } else {
            assert!(!changed);
        }
    }
}

#[test]
fn aarch64_pairs_consecutive_128bit_loads_stores_and_frame_transfers_with_hazard_guards() {
    use selected_instructions::{
        FrameStorageSlotId, LocalStorageSlotId, SelectedBlockOrigin, SelectedBlocks,
    };
    use semantic_vocabulary::{OperationId, PlaceId};

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let ld_key = keys.packed_load_128.unwrap();
    let st_key = keys.packed_store_128.unwrap();
    let fld_key = keys.packed_load_128_frame.unwrap();
    let fst_key = keys.packed_store_128_frame.unwrap();
    let ld_row = env.constraint(ld_key).unwrap();
    let st_row = env.constraint(st_key).unwrap();
    let fld_row = env.constraint(fld_key).unwrap();
    let fst_row = env.constraint(fst_key).unwrap();
    let ret_row = env.constraint(keys.return_unit).unwrap();
    let gpr_class = ld_row.operands[0].class;
    let vec_class = ld_row.operands[1].class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let vec_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());

    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   key: register_model::RegisterConstraintKey,
                   row: &register_model::RegisterInstructionConstraint,
                   ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: (super::make_operands(row, ops)).into(),
        implicit_uses: (row.implicit_uses.as_slice()).into(),
        implicit_defs: (row.implicit_defs.as_slice()).into(),
        clobbers: (row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let mk_vreg = |id: u32, class, scalar_type| VirtualRegister {
        id: VirtualRegisterId(id),
        class,
        scalar_type,
        origin: VirtualRegisterOrigin::EntryParameter {
            source_value: ValueId::new(u64::from(id) + 1).unwrap(),
            parameter_index: id as usize,
        },
        definition_site: None,
        entry_fixed_view: None,
    };

    let slot = FrameStorageSlotId::Local(LocalStorageSlotId::Structural {
        operation: OperationId::new(1).unwrap(),
        place: PlaceId::new(1).unwrap(),
    });

    // Positive:
    // 0, 1: reverse consecutive loads [base, #32] -> v1, [base, #16] -> v2 => ldp v2, v1, [base, #16]
    // 2, 3: consecutive same-source stores [base, #0] <- v1, [base, #16] <- v1 => stp v1, v1, [base, #0]
    // 4, 5: consecutive frame stores [slot, #0] <- v1, [slot, #16] <- v2 => frame stp v1, v2, [slot, #0]
    // 6, 7: non-consecutive loads [base, #64] -> v3, [base, #96] -> v4 => NOT paired
    // 8, 9: consecutive frame loads [slot, #0] -> v3, [slot, #16] -> v4 => frame ldp v3, v4, [slot, #0]
    let mut func = SelectedFunction {
        contracts: std::sync::Arc::new(SelectedFunctionContracts {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            structural: None,
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            boundary_settlements: Vec::new(),
            memory_accesses: Vec::new(),
            virtual_registers: vec![
                mk_vreg(0, gpr_class, u64_ty),
                mk_vreg(1, vec_class, vec_ty),
                mk_vreg(2, vec_class, vec_ty),
                mk_vreg(3, vec_class, vec_ty),
                mk_vreg(4, vec_class, vec_ty),
                mk_vreg(5, gpr_class, u64_ty),
                mk_vreg(6, gpr_class, u64_ty),
            ],
            structural_block_parameters: Vec::new(),
        }),
        entry_block: SelectedBlockId(0),
        blocks: SelectedBlocks::from(vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![
                mk_inst(
                    0,
                    SelectedInstructionKind::PackedLoad128 { byte_offset: 32 },
                    ld_key,
                    ld_row,
                    &[VirtualRegisterId(0), VirtualRegisterId(1)],
                ),
                mk_inst(
                    1,
                    SelectedInstructionKind::PackedLoad128 { byte_offset: 16 },
                    ld_key,
                    ld_row,
                    &[VirtualRegisterId(0), VirtualRegisterId(2)],
                ),
                mk_inst(
                    2,
                    SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                    st_key,
                    st_row,
                    &[VirtualRegisterId(0), VirtualRegisterId(1)],
                ),
                mk_inst(
                    3,
                    SelectedInstructionKind::PackedStore128 { byte_offset: 16 },
                    st_key,
                    st_row,
                    &[VirtualRegisterId(0), VirtualRegisterId(1)],
                ),
                mk_inst(
                    4,
                    SelectedInstructionKind::PackedStore128Frame {
                        slot,
                        byte_offset: 0,
                    },
                    fst_key,
                    fst_row,
                    &[VirtualRegisterId(1), VirtualRegisterId(5)],
                ),
                mk_inst(
                    5,
                    SelectedInstructionKind::PackedStore128Frame {
                        slot,
                        byte_offset: 16,
                    },
                    fst_key,
                    fst_row,
                    &[VirtualRegisterId(2), VirtualRegisterId(6)],
                ),
                mk_inst(
                    6,
                    SelectedInstructionKind::PackedLoad128 { byte_offset: 64 },
                    ld_key,
                    ld_row,
                    &[VirtualRegisterId(0), VirtualRegisterId(3)],
                ),
                mk_inst(
                    7,
                    SelectedInstructionKind::PackedLoad128 { byte_offset: 96 },
                    ld_key,
                    ld_row,
                    &[VirtualRegisterId(0), VirtualRegisterId(4)],
                ),
                mk_inst(
                    8,
                    SelectedInstructionKind::PackedLoad128Frame {
                        slot,
                        byte_offset: 0,
                    },
                    fld_key,
                    fld_row,
                    &[VirtualRegisterId(3), VirtualRegisterId(5)],
                ),
                mk_inst(
                    9,
                    SelectedInstructionKind::PackedLoad128Frame {
                        slot,
                        byte_offset: 16,
                    },
                    fld_key,
                    fld_row,
                    &[VirtualRegisterId(4), VirtualRegisterId(6)],
                ),
            ],
            terminator: SelectedTerminator::Return {
                instruction: mk_inst(
                    10,
                    SelectedInstructionKind::ReturnUnit,
                    keys.return_unit,
                    ret_row,
                    &[],
                ),
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        }]),
    };

    super::pair_memory::pair_aarch64_loads_and_stores(&mut func, &env, &keys);
    let mem_remap = super::cleanup::pair_aarch64_packed_128_frame_transfers(&mut func, &env, &keys);
    let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert_eq!(
        kinds,
        vec![
            SelectedInstructionKind::PackedLoad128Pair { byte_offset: 16 },
            SelectedInstructionKind::PackedStore128Pair {
                byte_offset: 0,
                streaming: false
            },
            SelectedInstructionKind::PackedStore128FramePair {
                slot,
                byte_offset: 0,
            },
            SelectedInstructionKind::PackedLoad128 { byte_offset: 64 },
            SelectedInstructionKind::PackedLoad128 { byte_offset: 96 },
            SelectedInstructionKind::PackedLoad128FramePair {
                slot,
                byte_offset: 0,
            },
        ]
    );
    // Reversed load offsets [base, #32]->v1 then [base, #16]->v2 must map v2 to low lane (op1) and v1 to high lane (op2).
    assert_eq!(
        func.blocks[0].instructions[0].operands[1].virtual_register,
        VirtualRegisterId(2)
    );
    assert_eq!(
        func.blocks[0].instructions[0].operands[2].virtual_register,
        VirtualRegisterId(1)
    );
    // Same-source store pair keeps both vector operands as v1.
    assert_eq!(
        func.blocks[0].instructions[1].operands[1].virtual_register,
        VirtualRegisterId(1)
    );
    assert_eq!(
        func.blocks[0].instructions[1].operands[2].virtual_register,
        VirtualRegisterId(1)
    );
    assert_eq!(mem_remap.len(), 2);
}

#[test]
fn aarch64_pairs_adjacent_streaming_128_stores_into_stnp_q() {
    use selected_instructions::{
        SelectedBlock, SelectedBlockOrigin, SelectedBlocks, SelectedTerminator,
    };

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let stream_key = keys.packed_store_128_streaming.expect("streaming key");
    let stream_row = env.constraint(stream_key).unwrap();
    let gpr = stream_row.operands[0].class;
    let vec_class = stream_row.operands[1].class;
    let ret_row = env.constraint(keys.return_unit).unwrap();
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let u128_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());
    let mk_vreg = |id: u32, scalar_type: ScalarType, class: register_model::RegisterClassId| {
        VirtualRegister {
            id: VirtualRegisterId(id),
            scalar_type,
            class,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(u64::from(id) + 1).unwrap(),
                parameter_index: id as usize,
            },
            definition_site: None,
            entry_fixed_view: None,
        }
    };
    let mk_stream = |id: u32, byte_offset: u32, val: VirtualRegisterId| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind: SelectedInstructionKind::PackedStore128Streaming { byte_offset },
        constraint: stream_key,
        operands: (stream_row
            .operands
            .iter()
            .zip([VirtualRegisterId(0), val])
            .map(|(constraint, virtual_register)| SelectedOperand {
                operand: constraint.operand,
                virtual_register,
                access: constraint.access,
                class: constraint.class,
                fixed_view: constraint.fixed_view,
                tied_to: constraint.tied_to,
                early_clobber: constraint.early_clobber,
            })
            .collect::<Vec<_>>())
        .into(),
        implicit_uses: (stream_row.implicit_uses.as_slice()).into(),
        implicit_defs: (stream_row.implicit_defs.as_slice()).into(),
        clobbers: (stream_row.clobbers.as_slice()).into(),
        provenance: Default::default(),
    };
    let mut func = SelectedFunction {
        contracts: std::sync::Arc::new(SelectedFunctionContracts {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            structural: None,
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            boundary_settlements: Vec::new(),
            memory_accesses: Vec::new(),
            virtual_registers: vec![
                mk_vreg(0, u64_ty, gpr),
                mk_vreg(1, u128_ty, vec_class),
                mk_vreg(2, u128_ty, vec_class),
            ],
            structural_block_parameters: Vec::new(),
        }),
        entry_block: SelectedBlockId(0),
        blocks: SelectedBlocks::from(vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![
                mk_stream(0, 16, VirtualRegisterId(2)),
                mk_stream(1, 0, VirtualRegisterId(1)),
                // Unpaired 16-byte streaming store at offset 64 stays streaming-single.
                mk_stream(2, 64, VirtualRegisterId(1)),
            ],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: keys.return_unit,
                    operands: Vec::new().into(),
                    implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
                    implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
                    clobbers: (ret_row.clobbers.as_slice()).into(),
                    provenance: Default::default(),
                },
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        }]),
    };

    assert!(!func.blocks[0].instructions[0].clobbers.is_empty());
    assert!(super::pair_memory::pair_aarch64_loads_and_stores(
        &mut func, &env, &keys
    ));
    let kinds: Vec<_> = func.blocks[0]
        .instructions
        .iter()
        .map(|inst| inst.kind)
        .collect();
    assert_eq!(
        kinds,
        vec![
            SelectedInstructionKind::PackedStore128Pair {
                byte_offset: 0,
                streaming: true,
            },
            SelectedInstructionKind::PackedStore128Streaming { byte_offset: 64 },
        ]
    );
    // Low offset (0 -> v1) becomes operand 1, high offset (16 -> v2) becomes operand 2,
    // and pairing clears the q30/q31 scratch clobbers.
    assert_eq!(
        func.blocks[0].instructions[0].operands[1].virtual_register,
        VirtualRegisterId(1)
    );
    assert_eq!(
        func.blocks[0].instructions[0].operands[2].virtual_register,
        VirtualRegisterId(2)
    );
    assert!(func.blocks[0].instructions[0].clobbers.is_empty());
    assert!(!func.blocks[0].instructions[1].clobbers.is_empty());
}

#[test]
fn x86_64_if_convert_hoists_flag_clobbering_arm_before_compare_plus_materialize_boolean() {
    use selected_instructions::{
        SelectedBlock, SelectedBlockOrigin, SelectedBlocks, SelectedSuccessor,
        SelectedSuccessorRole, SelectedTerminator, SelectedValueBinding, SelectedValueTransport,
    };

    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let gpr = env.constraint(keys.copy_i64).unwrap().operands[0].class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let cmp_row = env.constraint(keys.compare_i64).unwrap();
    let mat_bool_row = env.constraint(keys.materialize_boolean).unwrap();
    let sub_row = env.constraint(keys.subtract_i64).unwrap();
    let br_row = env.constraint(keys.conditional_branch).unwrap();
    let jmp_row = env.constraint(keys.jump).unwrap();
    let ret_row = env.constraint(keys.return_i64).unwrap();

    let mk_vreg = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
        id: VirtualRegisterId(id),
        scalar_type: u64_ty,
        class: gpr,
        origin,
        definition_site: None,
        entry_fixed_view: None,
    };
    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   key: register_model::RegisterConstraintKey,
                   row: &register_model::RegisterInstructionConstraint,
                   ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: (row
            .operands
            .iter()
            .zip(ops)
            .map(|(c, &v)| SelectedOperand {
                operand: c.operand,
                virtual_register: v,
                access: c.access,
                class: c.class,
                fixed_view: c.fixed_view,
                tied_to: c.tied_to,
                early_clobber: c.early_clobber,
            })
            .collect::<Vec<_>>())
        .into(),
        implicit_uses: (row.implicit_uses.as_slice()).into(),
        implicit_defs: (row.implicit_defs.as_slice()).into(),
        clobbers: (row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let build_func = |arm_uses_bool: bool| {
        let arm_rhs = if arm_uses_bool {
            VirtualRegisterId(2)
        } else {
            VirtualRegisterId(1)
        };
        let b0 = SelectedBlockId(0);
        let b_then = SelectedBlockId(1);
        let b_join = SelectedBlockId(2);
        let src0 = BlockId::new(1).unwrap();
        let src_then = BlockId::new(2).unwrap();
        let src_join = BlockId::new(3).unwrap();
        let binding_for = |arg: VirtualRegisterId| {
            vec![SelectedValueBinding {
                semantic: ValueBinding {
                    argument: ValueId::new(1).unwrap(),
                    parameter: ValueId::new(2).unwrap(),
                    scalar_type: u64_ty,
                },
                transport: SelectedValueTransport::Registers {
                    argument: arg,
                    parameter: VirtualRegisterId(4),
                },
            }]
        };
        SelectedFunction {
            entry_block: b0,
            contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                boundary_settlements: Vec::new(),
                memory_accesses: Vec::new(),
                virtual_registers: vec![
                    mk_vreg(
                        0,
                        VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(10).unwrap(),
                            parameter_index: 0,
                        },
                    ),
                    mk_vreg(
                        1,
                        VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(11).unwrap(),
                            parameter_index: 1,
                        },
                    ),
                    mk_vreg(
                        2,
                        VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(1),
                            source_value: ValueId::new(12).unwrap(),
                        },
                    ),
                    mk_vreg(
                        3,
                        VirtualRegisterOrigin::InstructionResult {
                            instruction: SelectedInstructionId(3),
                            source_value: ValueId::new(13).unwrap(),
                        },
                    ),
                    mk_vreg(
                        4,
                        VirtualRegisterOrigin::BlockParameter {
                            block: b_join,
                            source_value: ValueId::new(2).unwrap(),
                            parameter_index: 0,
                        },
                    ),
                ],
                structural_block_parameters: Vec::new(),
            }),
            blocks: SelectedBlocks::from(vec![
                SelectedBlock {
                    id: b0,
                    origin: SelectedBlockOrigin::Source(src0),
                    instructions: vec![
                        mk_inst(
                            0,
                            SelectedInstructionKind::CompareI64,
                            keys.compare_i64,
                            cmp_row,
                            &[VirtualRegisterId(1), VirtualRegisterId(0)],
                        ),
                        mk_inst(
                            1,
                            SelectedInstructionKind::MaterializeBooleanU64LessOrEqual,
                            keys.materialize_boolean,
                            mat_bool_row,
                            &[VirtualRegisterId(2)],
                        ),
                    ],
                    terminator: SelectedTerminator::ConditionalBranchU64LessOrEqual {
                        instruction: mk_inst(
                            2,
                            SelectedInstructionKind::ConditionalBranchU64LessOrEqual,
                            keys.conditional_branch,
                            br_row,
                            &[],
                        ),
                        when_less_or_equal: SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(EdgeId::new(1).unwrap()),
                            block: b_then,
                            source_target: src_then,
                            bindings: Vec::new(),
                            structural_bindings: Vec::new(),
                            structural_case: None,
                            work: Vec::new(),
                        },
                        when_greater: SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(EdgeId::new(2).unwrap()),
                            block: b_join,
                            source_target: src_join,
                            bindings: binding_for(VirtualRegisterId(0)),
                            structural_bindings: Vec::new(),
                            structural_case: None,
                            work: Vec::new(),
                        },
                    },
                },
                SelectedBlock {
                    id: b_then,
                    origin: SelectedBlockOrigin::Source(src_then),
                    instructions: vec![mk_inst(
                        3,
                        SelectedInstructionKind::WrappingSubtractI64,
                        keys.subtract_i64,
                        sub_row,
                        &[VirtualRegisterId(0), arm_rhs, VirtualRegisterId(3)],
                    )],
                    terminator: SelectedTerminator::Jump {
                        instruction: mk_inst(
                            4,
                            SelectedInstructionKind::Jump,
                            keys.jump,
                            jmp_row,
                            &[],
                        ),
                        successor: SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(EdgeId::new(3).unwrap()),
                            block: b_join,
                            source_target: src_join,
                            bindings: binding_for(VirtualRegisterId(3)),
                            structural_bindings: Vec::new(),
                            structural_case: None,
                            work: Vec::new(),
                        },
                    },
                },
                SelectedBlock {
                    id: b_join,
                    origin: SelectedBlockOrigin::Source(src_join),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: mk_inst(
                            5,
                            SelectedInstructionKind::ReturnScalar,
                            keys.return_i64,
                            ret_row,
                            &[VirtualRegisterId(4)],
                        ),
                        psi_return_edge: EdgeId::new(4).unwrap(),
                    },
                },
            ]),
        }
    };

    // Positive: arm (`low_s -% rng_s`, which clobbers RFLAGS on x86-64) does NOT read `v2`,
    // so `if_convert_diamonds` hoists it BEFORE `[CompareI64, MaterializeBoolean]` and emits `SelectI64`.
    let mut pos = build_func(false);
    assert!(super::if_convert::if_convert_diamonds(
        &mut pos, &env, &keys, gpr
    ));
    let kinds: Vec<_> = pos.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert_eq!(
        kinds,
        vec![
            SelectedInstructionKind::WrappingSubtractI64,
            SelectedInstructionKind::CompareI64,
            SelectedInstructionKind::MaterializeBooleanU64LessOrEqual,
            SelectedInstructionKind::SelectI64 {
                condition: selected_instructions::SelectI64Condition::U64LessOrEqual,
            },
        ]
    );

    // Negative: arm reads `v2` (defined by `MaterializeBoolean` after `CompareI64`),
    // so it CANNOT be hoisted before `CompareI64` and must not if-convert.
    let mut neg = build_func(true);
    assert!(!super::if_convert::if_convert_diamonds(
        &mut neg, &env, &keys, gpr
    ));
}

#[test]
fn edge_register_completeness_and_deep_local_escape_chain_guards() {
    use selected_instructions::{
        SelectedAddressBase, SelectedStructuralBinding, SelectedStructuralTransport,
        SelectedSuccessor,
    };
    use semantic_vocabulary::{OperationId, PlaceId};

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .expect("aarch64 env");
    let keys = env.selected_keys();
    let gpr = env.constraint(keys.copy_i64).unwrap().operands[0].class;
    let copy_row = env.constraint(keys.copy_i64).unwrap();
    let mat_row = env.constraint(keys.materialize_i64).unwrap();
    let ao_key = keys.address_offset.unwrap();
    let ao_row = env.constraint(ao_key).unwrap();
    let load64_key = keys.load64.unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let store_key = keys.store.unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let frame_key = keys.frame_address.unwrap();
    let frame_row = env.constraint(frame_key).unwrap();
    let cmp_imm_row = env.constraint(keys.compare_i64_immediate).unwrap();
    let mat_bool_row = env.constraint(keys.materialize_boolean).unwrap();
    let select_key = keys.select_i64.unwrap();
    let select_row = env.constraint(select_key).unwrap();
    let jmp_row = env.constraint(keys.jump).unwrap();
    let ret_row = env.constraint(keys.return_unit).unwrap();

    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   constraint: RegisterConstraintKey,
                   row: &RegisterInstructionConstraint,
                   regs: &[VirtualRegisterId]| {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint,
            operands: (cleanup::make_operands(row, regs)).into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        }
    };
    let mk_entry = |id: u32| VirtualRegister {
        id: VirtualRegisterId(id),
        class: gpr,
        scalar_type: i64_ty(),
        origin: VirtualRegisterOrigin::EntryParameter {
            source_value: ValueId::new(u64::from(id) + 1).unwrap(),
            parameter_index: id as usize,
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let mk_tmp = |id: u32, def_inst: u32| VirtualRegister {
        id: VirtualRegisterId(id),
        class: gpr,
        scalar_type: i64_ty(),
        origin: VirtualRegisterOrigin::InstructionResult {
            instruction: SelectedInstructionId(def_inst),
            source_value: ValueId::new(u64::from(id) + 1).unwrap(),
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let slot = LocalStorageSlotId::Structural {
        operation: OperationId::new(1).unwrap(),
        place: PlaceId::new(1).unwrap(),
    };
    let structural_binding_for = |reg: VirtualRegisterId| SelectedStructuralBinding {
        semantic: operation_operands::values::AbstractStructuralBinding {
            parameter: PlaceId::new(2).unwrap(),
            argument: terminal_psi::StructuralArgument::whole(
                PlaceId::new(1).unwrap(),
                terminal_psi::StructuralAccess::SharedBorrow,
            ),
        },
        transport: SelectedStructuralTransport::Address {
            base: SelectedAddressBase::Register(reg),
            byte_offset: 0,
            byte_count: 8,
            destination: slot,
        },
        source_indices: Vec::new(),
    };

    let mk_fn = |machine_id: u64,
                 entry_block: SelectedBlockId,
                 local_storage_slots: Vec<SelectedLocalStorageSlot>,
                 virtual_registers: Vec<VirtualRegister>,
                 blocks: Vec<SelectedBlock>| SelectedFunction {
        entry_block,
        contracts: std::sync::Arc::new(selected_instructions::SelectedFunctionContracts {
            machine: MachineId::new(machine_id).unwrap(),
            attachment: None,
            provenance: Default::default(),
            structural: None,
            local_storage_slots,
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            boundary_settlements: Vec::new(),
            memory_accesses: Vec::new(),
            virtual_registers,
            structural_block_parameters: Vec::new(),
        }),
        blocks: SelectedBlocks::from(blocks),
    };

    // 1. `address_cse` (both AArch64 page-split and same-block CSE) must treat
    //    `EdgeRegister::Structural` uses as escaping / nonlocal.
    let build_address_cse_fn = |attach_structural_edge: bool| {
        let b0 = SelectedBlockId(0);
        let b1 = SelectedBlockId(1);
        let src0 = BlockId::new(1).unwrap();
        let src1 = BlockId::new(2).unwrap();
        let structural_bindings = if attach_structural_edge {
            vec![
                structural_binding_for(VirtualRegisterId(1)),
                structural_binding_for(VirtualRegisterId(4)),
            ]
        } else {
            Vec::new()
        };
        mk_fn(
            1,
            b0,
            vec![SelectedLocalStorageSlot {
                id: slot,
                byte_size: 8,
                alignment: 8,
                reason: selected_instructions::StackSlotReason::for_test_slot(slot),
            }],
            vec![
                mk_entry(0),
                mk_tmp(1, 0),
                mk_tmp(2, 1),
                mk_tmp(3, 2),
                mk_tmp(4, 3),
            ],
            vec![
                SelectedBlock {
                    id: b0,
                    origin: SelectedBlockOrigin::Source(src0),
                    instructions: vec![
                        mk_inst(
                            0,
                            SelectedInstructionKind::AddressOffset {
                                byte_offset: 0x18008,
                            },
                            ao_key,
                            ao_row,
                            &[VirtualRegisterId(0), VirtualRegisterId(1)],
                        ),
                        mk_inst(
                            1,
                            SelectedInstructionKind::Load64 { byte_offset: 0 },
                            load64_key,
                            load64_row,
                            &[VirtualRegisterId(1), VirtualRegisterId(2)],
                        ),
                        mk_inst(
                            2,
                            SelectedInstructionKind::MaterializeI64 {
                                value: IntegerValue::Unsigned(7),
                            },
                            keys.materialize_i64,
                            mat_row,
                            &[VirtualRegisterId(3)],
                        ),
                        mk_inst(
                            3,
                            SelectedInstructionKind::MaterializeI64 {
                                value: IntegerValue::Unsigned(7),
                            },
                            keys.materialize_i64,
                            mat_row,
                            &[VirtualRegisterId(4)],
                        ),
                        mk_inst(
                            4,
                            SelectedInstructionKind::Store {
                                byte_offset: 0,
                                byte_size: 8,
                            },
                            store_key,
                            store_row,
                            &[VirtualRegisterId(0), VirtualRegisterId(4)],
                        ),
                    ],
                    terminator: SelectedTerminator::Jump {
                        instruction: mk_inst(
                            5,
                            SelectedInstructionKind::Jump,
                            keys.jump,
                            jmp_row,
                            &[],
                        ),
                        successor: SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(EdgeId::new(1).unwrap()),
                            block: b1,
                            source_target: src1,
                            bindings: Vec::new(),
                            structural_bindings,
                            structural_case: None,
                            work: Vec::new(),
                        },
                    },
                },
                SelectedBlock {
                    id: b1,
                    origin: SelectedBlockOrigin::Source(src1),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: mk_inst(
                            6,
                            SelectedInstructionKind::ReturnUnit,
                            keys.return_unit,
                            ret_row,
                            &[],
                        ),
                        psi_return_edge: EdgeId::new(2).unwrap(),
                    },
                },
            ],
        )
    };
    let mut cse_pos = build_address_cse_fn(false);
    assert!(super::address_cse::split_aarch64_large_address_offsets(
        &mut cse_pos,
        &env
    ));
    assert!(super::address_cse::cse_same_block_address_offsets_and_immediates(&mut cse_pos));
    let mut cse_neg = build_address_cse_fn(true);
    assert!(!super::address_cse::split_aarch64_large_address_offsets(
        &mut cse_neg,
        &env
    ));
    assert!(!super::address_cse::cse_same_block_address_offsets_and_immediates(&mut cse_neg));

    // 2. `pair_memory` must propagate local-slot pointer escapes past 4 copy hops.
    let build_deep_escape_fn = |escape_leaf: bool| {
        let b0 = SelectedBlockId(0);
        let src0 = BlockId::new(1).unwrap();
        let mut insts = vec![
            mk_inst(
                0,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                frame_key,
                frame_row,
                &[VirtualRegisterId(2)], // p0
            ),
            mk_inst(
                1,
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                copy_row,
                &[VirtualRegisterId(2), VirtualRegisterId(3)], // p1
            ),
            mk_inst(
                2,
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                copy_row,
                &[VirtualRegisterId(3), VirtualRegisterId(4)], // p2
            ),
            mk_inst(
                3,
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                copy_row,
                &[VirtualRegisterId(4), VirtualRegisterId(5)], // p3
            ),
            mk_inst(
                4,
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                copy_row,
                &[VirtualRegisterId(5), VirtualRegisterId(6)], // p4
            ),
            mk_inst(
                5,
                SelectedInstructionKind::CopyI64,
                keys.copy_i64,
                copy_row,
                &[VirtualRegisterId(6), VirtualRegisterId(7)], // p5 (5th hop!)
            ),
        ];
        if escape_leaf {
            insts.push(mk_inst(
                6,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[VirtualRegisterId(0), VirtualRegisterId(7)], // escapes p5 into [ext_ptr]
            ));
        }
        insts.extend([
            mk_inst(
                7,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                load64_key,
                load64_row,
                &[VirtualRegisterId(2), VirtualRegisterId(8)],
            ),
            mk_inst(
                8,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[VirtualRegisterId(1), VirtualRegisterId(8)], // unknown store that may alias slot
            ),
            mk_inst(
                9,
                SelectedInstructionKind::Load64 { byte_offset: 8 },
                load64_key,
                load64_row,
                &[VirtualRegisterId(2), VirtualRegisterId(9)],
            ),
            mk_inst(
                10,
                SelectedInstructionKind::Store {
                    byte_offset: 8,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[VirtualRegisterId(0), VirtualRegisterId(9)],
            ),
        ]);
        mk_fn(
            2,
            b0,
            vec![SelectedLocalStorageSlot {
                id: slot,
                byte_size: 16,
                alignment: 8,
                reason: selected_instructions::StackSlotReason::for_test_slot(slot),
            }],
            vec![
                mk_entry(0),
                mk_entry(1),
                mk_tmp(2, 0),
                mk_tmp(3, 1),
                mk_tmp(4, 2),
                mk_tmp(5, 3),
                mk_tmp(6, 4),
                mk_tmp(7, 5),
                mk_tmp(8, 7),
                mk_tmp(9, 9),
            ],
            vec![SelectedBlock {
                id: b0,
                origin: SelectedBlockOrigin::Source(src0),
                instructions: insts,
                terminator: SelectedTerminator::Return {
                    instruction: mk_inst(
                        11,
                        SelectedInstructionKind::ReturnUnit,
                        keys.return_unit,
                        ret_row,
                        &[],
                    ),
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }],
        )
    };
    let mut pair_pos = build_deep_escape_fn(false);
    assert!(
        super::pair_memory::pair_aarch64_loads_and_stores(&mut pair_pos, &env, &keys),
        "non-escaping 5-hop local slot should still pair across unrelated external store"
    );
    let mut pair_neg = build_deep_escape_fn(true);
    assert!(
        !super::pair_memory::pair_aarch64_loads_and_stores(&mut pair_neg, &env, &keys),
        "5-hop copy chain escape must mark local slot escaped and block pairing across external store"
    );

    // 3. `ccmp` must count `EdgeRegister::Structural` uses of intermediate booleans so it never
    //    eliminates a compare/materialize whose result is passed on a structural edge.
    let build_ccmp_fn = |use_intermediate_on_structural_edge: bool| {
        let b0 = SelectedBlockId(0);
        let b1 = SelectedBlockId(1);
        let src0 = BlockId::new(1).unwrap();
        let src1 = BlockId::new(2).unwrap();
        let structural_bindings = if use_intermediate_on_structural_edge {
            vec![structural_binding_for(VirtualRegisterId(2))]
        } else {
            Vec::new()
        };
        mk_fn(
            3,
            b0,
            vec![SelectedLocalStorageSlot {
                id: slot,
                byte_size: 8,
                alignment: 8,
                reason: selected_instructions::StackSlotReason::for_test_slot(slot),
            }],
            vec![mk_entry(0), mk_tmp(1, 0), mk_tmp(2, 2), mk_tmp(3, 4)],
            vec![
                SelectedBlock {
                    id: b0,
                    origin: SelectedBlockOrigin::Source(src0),
                    instructions: vec![
                        mk_inst(
                            0,
                            SelectedInstructionKind::MaterializeI64 {
                                value: IntegerValue::Unsigned(1),
                            },
                            keys.materialize_i64,
                            mat_row,
                            &[VirtualRegisterId(1)],
                        ),
                        mk_inst(
                            1,
                            SelectedInstructionKind::CompareI64Immediate {
                                immediate: IntegerValue::Unsigned(10),
                            },
                            keys.compare_i64_immediate,
                            cmp_imm_row,
                            &[VirtualRegisterId(0)],
                        ),
                        mk_inst(
                            2,
                            SelectedInstructionKind::MaterializeBooleanEqual,
                            keys.materialize_boolean,
                            mat_bool_row,
                            &[VirtualRegisterId(2)],
                        ),
                        mk_inst(
                            3,
                            SelectedInstructionKind::CompareI64Immediate {
                                immediate: IntegerValue::Unsigned(13),
                            },
                            keys.compare_i64_immediate,
                            cmp_imm_row,
                            &[VirtualRegisterId(0)],
                        ),
                        mk_inst(
                            4,
                            SelectedInstructionKind::SelectI64 {
                                condition: selected_instructions::SelectI64Condition::Equal,
                            },
                            select_key,
                            select_row,
                            &[
                                VirtualRegisterId(1),
                                VirtualRegisterId(2),
                                VirtualRegisterId(3),
                            ],
                        ),
                    ],
                    terminator: SelectedTerminator::Jump {
                        instruction: mk_inst(
                            6,
                            SelectedInstructionKind::Jump,
                            keys.jump,
                            jmp_row,
                            &[],
                        ),
                        successor: SelectedSuccessor {
                            role: SelectedSuccessorRole::Semantic,
                            psi_edge: Some(EdgeId::new(1).unwrap()),
                            block: b1,
                            source_target: src1,
                            bindings: Vec::new(),
                            structural_bindings,
                            structural_case: None,
                            work: Vec::new(),
                        },
                    },
                },
                SelectedBlock {
                    id: b1,
                    origin: SelectedBlockOrigin::Source(src1),
                    instructions: Vec::new(),
                    terminator: SelectedTerminator::Return {
                        instruction: mk_inst(
                            7,
                            SelectedInstructionKind::ReturnUnit,
                            keys.return_unit,
                            ret_row,
                            &[],
                        ),
                        psi_return_edge: EdgeId::new(2).unwrap(),
                    },
                },
            ],
        )
    };
    let mut ccmp_pos = build_ccmp_fn(false);
    assert!(
        super::ccmp::fold_select_chains_to_ccmp(&mut ccmp_pos, &env, &keys),
        "single-use 2-condition OR chain should collapse to ccmp"
    );
    let mut ccmp_neg = build_ccmp_fn(true);
    assert!(
        !super::ccmp::fold_select_chains_to_ccmp(&mut ccmp_neg, &env, &keys),
        "intermediate boolean referenced by EdgeRegister::Structural must block ccmp collapse"
    );
}

#[test]
fn if_convert_collapses_nested_sign_select_chain_and_reuses_zero_compare_flags() {
    use operation_operands::values::ValueBinding;
    use selected_instructions::{
        SelectI64Condition, SelectedBlocks, SelectedSuccessor, SelectedSuccessorRole,
        SelectedValueBinding, SelectedValueTransport,
    };

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let select_key = keys.select_i64.expect("aarch64 select_i64");
    let cmp_imm_key = keys.compare_i64_immediate;
    let gpr_class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
    let mat_row = env.constraint(keys.materialize_i64).unwrap();
    let cmp0_row = env.constraint(keys.compare_i64_zero).unwrap();
    let cmp_imm_row = env.constraint(cmp_imm_key).unwrap();
    let sel_row = env.constraint(select_key).unwrap();
    let br_row = env.constraint(keys.conditional_branch).unwrap();
    let jmp_row = env.constraint(keys.jump).unwrap();
    let ret_row = env.constraint(keys.return_i64).unwrap();
    let i64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());

    let mk_vreg = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
        id: VirtualRegisterId(id),
        class: gpr_class,
        scalar_type: i64_ty,
        origin,
        definition_site: None,
        entry_fixed_view: None,
    };
    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   key: register_model::RegisterConstraintKey,
                   row: &RegisterInstructionConstraint,
                   ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: (ops
            .iter()
            .enumerate()
            .map(|(idx, &reg)| op_from(row, idx, reg))
            .collect::<Vec<_>>())
        .into(),
        implicit_uses: (row.implicit_uses.as_slice()).into(),
        implicit_defs: (row.implicit_defs.as_slice()).into(),
        clobbers: (row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let mk_binding = |arg: u32, param: u32| SelectedValueBinding {
        semantic: ValueBinding {
            argument: ValueId::new(u64::from(arg) + 1).unwrap(),
            parameter: ValueId::new(u64::from(param) + 1).unwrap(),
            scalar_type: i64_ty,
        },
        transport: SelectedValueTransport::Registers {
            argument: VirtualRegisterId(arg),
            parameter: VirtualRegisterId(param),
        },
    };
    let succ =
        |blk: u32, src: u64, edge: u64, bindings: Vec<SelectedValueBinding>| SelectedSuccessor {
            block: SelectedBlockId(blk),
            role: SelectedSuccessorRole::Semantic,
            source_target: BlockId::new(src).unwrap(),
            psi_edge: Some(EdgeId::new(edge).unwrap()),
            structural_case: None,
            bindings,
            structural_bindings: Vec::new(),
            work: Vec::new(),
        };

    let mut func = base_function(
        Vec::new(),
        vec![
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
                    instruction: SelectedInstructionId(2),
                    operand: 0,
                },
            ),
            mk_vreg(
                2,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(4),
                    operand: 0,
                },
            ),
            mk_vreg(
                3,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(5),
                    operand: 0,
                },
            ),
            mk_vreg(
                4,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(7),
                    operand: 2,
                },
            ),
            mk_vreg(
                5,
                VirtualRegisterOrigin::BlockParameter {
                    block: SelectedBlockId(3),
                    source_value: ValueId::new(6).unwrap(),
                    parameter_index: 0,
                },
            ),
        ],
        Vec::new(),
        SelectedInstructionId(9),
        keys.return_i64,
    );
    func.blocks = SelectedBlocks::from(vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![mk_inst(
                1,
                SelectedInstructionKind::CompareI64Immediate {
                    immediate: IntegerValue::Signed(1),
                },
                cmp_imm_key,
                cmp_imm_row,
                &[VirtualRegisterId(0)],
            )],
            terminator: SelectedTerminator::ConditionalBranchI64GreaterOrEqual {
                instruction: mk_inst(
                    10,
                    SelectedInstructionKind::ConditionalBranchI64GreaterOrEqual,
                    keys.conditional_branch,
                    br_row,
                    &[],
                ),
                when_not_less: succ(1, 2, 1, Vec::new()),
                when_less: succ(2, 3, 2, Vec::new()),
            },
        },
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![mk_inst(
                2,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Signed(1),
                },
                keys.materialize_i64,
                mat_row,
                &[VirtualRegisterId(1)],
            )],
            terminator: SelectedTerminator::Jump {
                instruction: mk_inst(3, SelectedInstructionKind::Jump, keys.jump, jmp_row, &[]),
                successor: succ(3, 4, 3, vec![mk_binding(1, 5)]),
            },
        },
        SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: vec![
                mk_inst(
                    4,
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(u128::from(u64::MAX)),
                    },
                    keys.materialize_i64,
                    mat_row,
                    &[VirtualRegisterId(2)],
                ),
                mk_inst(
                    5,
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Signed(0),
                    },
                    keys.materialize_i64,
                    mat_row,
                    &[VirtualRegisterId(3)],
                ),
                mk_inst(
                    6,
                    SelectedInstructionKind::CompareI64Zero,
                    keys.compare_i64_zero,
                    cmp0_row,
                    &[VirtualRegisterId(0)],
                ),
                mk_inst(
                    7,
                    SelectedInstructionKind::SelectI64 {
                        condition: SelectI64Condition::I64LessThan,
                    },
                    select_key,
                    sel_row,
                    &[
                        VirtualRegisterId(2),
                        VirtualRegisterId(3),
                        VirtualRegisterId(4),
                    ],
                ),
            ],
            terminator: SelectedTerminator::Jump {
                instruction: mk_inst(8, SelectedInstructionKind::Jump, keys.jump, jmp_row, &[]),
                successor: succ(3, 4, 4, vec![mk_binding(4, 5)]),
            },
        },
        SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
            instructions: Vec::new(),
            terminator: SelectedTerminator::Return {
                instruction: mk_inst(
                    9,
                    SelectedInstructionKind::ReturnScalar,
                    keys.return_i64,
                    ret_row,
                    &[VirtualRegisterId(5)],
                ),
                psi_return_edge: EdgeId::new(5).unwrap(),
            },
        },
    ]);

    assert!(
        super::if_convert::if_convert_diamonds(&mut func, &env, &keys, gpr_class),
        "outer sign(d) diamond with 4-inst csel else arm and -1 immediate should if-convert"
    );
    crate::selected_rewrites::cfg_cleanup::merge_single_predecessor_blocks(&mut func);
    assert_eq!(
        func.blocks.len(),
        1,
        "should collapse to single branchless block"
    );

    assert!(
        super::if_convert::fold_select_flag_reuse(&mut func, &env, &keys),
        "cmp v0, #1 followed by SelectI64(I64GreaterOrEqual) should reuse live cmp v0, #0 as I64GreaterThan"
    );
    let cmp_imm_count = func.blocks[0]
        .instructions
        .iter()
        .filter(|inst| {
            matches!(
                inst.kind,
                SelectedInstructionKind::CompareI64Immediate { .. }
            )
        })
        .count();
    assert_eq!(cmp_imm_count, 0, "redundant cmp v0, #1 should be elided");
    let has_gt_select = func.blocks[0].instructions.iter().any(|inst| {
        matches!(
            inst.kind,
            SelectedInstructionKind::SelectI64 {
                condition: SelectI64Condition::I64GreaterThan
            }
        )
    });
    assert!(
        has_gt_select,
        "outer select should be rewritten to I64GreaterThan"
    );
}

#[test]
fn unroll_tiny_constant_loops_unrolls_small_counted_loop_and_skips_large() {
    use operation_operands::values::ValueBinding;
    use selected_instructions::{
        SelectedBlocks, SelectedSuccessor, SelectedSuccessorRole, SelectedValueBinding,
        SelectedValueTransport,
    };

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let cmp_imm_key = keys.compare_i64_immediate;
    let gpr_class = env.constraint(keys.copy_i64).unwrap().operands[0].class;
    let mat_row = env.constraint(keys.materialize_i64).unwrap();
    let cmp_imm_row = env.constraint(cmp_imm_key).unwrap();
    let add_row = env.constraint(keys.add_i64).unwrap();
    let br_row = env.constraint(keys.conditional_branch).unwrap();
    let jmp_row = env.constraint(keys.jump).unwrap();
    let ret_row = env.constraint(keys.return_i64).unwrap();
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let mk_vreg = |id: u32, origin: VirtualRegisterOrigin| VirtualRegister {
        id: VirtualRegisterId(id),
        class: gpr_class,
        scalar_type: u64_ty,
        origin,
        definition_site: None,
        entry_fixed_view: None,
    };
    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   key: register_model::RegisterConstraintKey,
                   row: &RegisterInstructionConstraint,
                   ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: (ops
            .iter()
            .enumerate()
            .map(|(idx, &reg)| op_from(row, idx, reg))
            .collect::<Vec<_>>())
        .into(),
        implicit_uses: (row.implicit_uses.as_slice()).into(),
        implicit_defs: (row.implicit_defs.as_slice()).into(),
        clobbers: (row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let mk_binding = |arg: u32, param: u32| SelectedValueBinding {
        semantic: ValueBinding {
            argument: ValueId::new(u64::from(arg) + 1).unwrap(),
            parameter: ValueId::new(u64::from(param) + 1).unwrap(),
            scalar_type: u64_ty,
        },
        transport: SelectedValueTransport::Registers {
            argument: VirtualRegisterId(arg),
            parameter: VirtualRegisterId(param),
        },
    };
    let succ =
        |blk: u32, src: u64, edge: u64, bindings: Vec<SelectedValueBinding>| SelectedSuccessor {
            block: SelectedBlockId(blk),
            role: SelectedSuccessorRole::Semantic,
            source_target: BlockId::new(src).unwrap(),
            psi_edge: Some(EdgeId::new(edge).unwrap()),
            structural_case: None,
            bindings,
            structural_bindings: Vec::new(),
            work: Vec::new(),
        };

    let build_loop_fn = |limit: u64| -> SelectedFunction {
        let mut func = base_function(
            Vec::new(),
            vec![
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
                        instruction: SelectedInstructionId(1),
                        operand: 0,
                    },
                ),
                mk_vreg(
                    2,
                    VirtualRegisterOrigin::BlockParameter {
                        block: SelectedBlockId(1),
                        source_value: ValueId::new(3).unwrap(),
                        parameter_index: 0,
                    },
                ),
                mk_vreg(
                    3,
                    VirtualRegisterOrigin::BlockParameter {
                        block: SelectedBlockId(1),
                        source_value: ValueId::new(4).unwrap(),
                        parameter_index: 1,
                    },
                ),
                mk_vreg(
                    4,
                    VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(5),
                        operand: 2,
                    },
                ),
                mk_vreg(
                    5,
                    VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(6),
                        operand: 2,
                    },
                ),
                mk_vreg(
                    6,
                    VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(9),
                        operand: 0,
                    },
                ),
            ],
            Vec::new(),
            SelectedInstructionId(8),
            keys.return_i64,
        );
        func.blocks = SelectedBlocks::from(vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    mk_inst(
                        1,
                        SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Unsigned(0),
                        },
                        keys.materialize_i64,
                        mat_row,
                        &[VirtualRegisterId(1)],
                    ),
                    mk_inst(
                        9,
                        SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Unsigned(1),
                        },
                        keys.materialize_i64,
                        mat_row,
                        &[VirtualRegisterId(6)],
                    ),
                ],
                terminator: SelectedTerminator::Jump {
                    instruction: mk_inst(2, SelectedInstructionKind::Jump, keys.jump, jmp_row, &[]),
                    successor: succ(1, 2, 1, vec![mk_binding(1, 2), mk_binding(0, 3)]),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: vec![mk_inst(
                    3,
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(u128::from(limit)),
                    },
                    cmp_imm_key,
                    cmp_imm_row,
                    &[VirtualRegisterId(2)],
                )],
                terminator: SelectedTerminator::ConditionalBranchU64LessThan {
                    instruction: mk_inst(
                        4,
                        SelectedInstructionKind::ConditionalBranchU64LessThan,
                        keys.conditional_branch,
                        br_row,
                        &[],
                    ),
                    when_less: succ(2, 3, 2, Vec::new()),
                    when_not_less: succ(3, 4, 3, Vec::new()),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                instructions: vec![
                    mk_inst(
                        5,
                        SelectedInstructionKind::WrappingAddI64,
                        keys.add_i64,
                        add_row,
                        &[
                            VirtualRegisterId(3),
                            VirtualRegisterId(2),
                            VirtualRegisterId(4),
                        ],
                    ),
                    mk_inst(
                        6,
                        SelectedInstructionKind::WrappingAddI64,
                        keys.add_i64,
                        add_row,
                        &[
                            VirtualRegisterId(2),
                            VirtualRegisterId(6),
                            VirtualRegisterId(5),
                        ],
                    ),
                ],
                terminator: SelectedTerminator::Jump {
                    instruction: mk_inst(7, SelectedInstructionKind::Jump, keys.jump, jmp_row, &[]),
                    successor: succ(1, 2, 4, vec![mk_binding(5, 2), mk_binding(4, 3)]),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(3),
                origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: mk_inst(
                        8,
                        SelectedInstructionKind::ReturnScalar,
                        keys.return_i64,
                        ret_row,
                        &[VirtualRegisterId(3)],
                    ),
                    psi_return_edge: EdgeId::new(5).unwrap(),
                },
            },
        ]);
        func
    };

    let mut small = build_loop_fn(4);
    assert!(
        super::loop_unroll::unroll_tiny_constant_loops(&mut small, &env, &keys, gpr_class),
        "4-iteration counted loop should fully unroll"
    );
    assert_eq!(
        small.blocks.len(),
        2,
        "unrolled 4-iteration loop should collapse to preheader + straight-line body/exit"
    );
    let add_count: usize = small
        .blocks
        .iter()
        .flat_map(|block| block.instructions.iter())
        .filter(|inst| inst.kind == SelectedInstructionKind::WrappingAddI64)
        .count();
    assert_eq!(
        add_count, 8,
        "4-iteration loop should emit 4 accumulator adds + 4 iv adds before DCE"
    );

    let mut large = build_loop_fn(9);
    assert!(
        !super::loop_unroll::unroll_tiny_constant_loops(&mut large, &env, &keys, gpr_class),
        "9-iteration loop exceeds MAX_UNROLL_TRIP_COUNT=8 and must not unroll"
    );
    assert_eq!(large.blocks.len(), 4);
}

#[test]
fn address_cse_deduplicates_identical_byte_literals_by_content_and_preserves_alignment_and_owner() {
    use operation_evidence::provenance::PsiProvenance;
    use selected_instructions::SelectedImageAddressReference;
    use semantic_vocabulary::{MachineId, OperationId, PlaceId};
    use target_vocabulary::{NativeByteLiteral, NativeFunctionPublication, NativePublicationFacts};

    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = environment.selected_keys();
    let image_address_key = keys.byte_literal_image_address.unwrap();
    let add_key = keys.add_i64;
    let return_key = keys.return_i64;

    let image_address_row = environment.constraint(image_address_key).unwrap();
    let add_row = environment.constraint(add_key).unwrap();
    let return_row = environment.constraint(return_key).unwrap();
    let gpr_class = image_address_row.operands[0].class;

    let make_operand = |row: &register_model::RegisterInstructionConstraint,
                        operand_index: usize,
                        register: VirtualRegisterId| SelectedOperand {
        operand: row.operands[operand_index].operand,
        virtual_register: register,
        access: row.operands[operand_index].access,
        class: row.operands[operand_index].class,
        fixed_view: row.operands[operand_index].fixed_view,
        tied_to: row.operands[operand_index].tied_to,
        early_clobber: row.operands[operand_index].early_clobber,
    };

    let machine_id = MachineId::new(1).unwrap();
    let op_first = OperationId::new(20).unwrap();
    let op_second = OperationId::new(21).unwrap();
    let place_first = PlaceId::new(10).unwrap();
    let place_second = PlaceId::new(11).unwrap();

    let build_function = || {
        let addr_first = VirtualRegisterId(0);
        let addr_second = VirtualRegisterId(1);
        let sum_reg = VirtualRegisterId(2);
        let mut prov_first = SelectedInstructionProvenance::default();
        prov_first.operations.push(op_first);
        let mut prov_second = SelectedInstructionProvenance::default();
        prov_second.operations.push(op_second);

        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                structural_block_parameters: Vec::new(),
                machine: machine_id,
                attachment: None,
                provenance: TerminalPsiProvenance::default(),
                structural: None,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![
                    VirtualRegister {
                        id: addr_first,
                        class: gpr_class,
                        scalar_type: i64_ty(),
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(0),
                            operand: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: addr_second,
                        class: gpr_class,
                        scalar_type: i64_ty(),
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(1),
                            operand: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: sum_reg,
                        class: gpr_class,
                        scalar_type: i64_ty(),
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
            blocks: SelectedBlocks::from(vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(0),
                        kind: SelectedInstructionKind::ImageAddress {
                            reference: SelectedImageAddressReference::ByteLiteral {
                                operation: op_first,
                                place: place_first,
                            },
                        },
                        constraint: image_address_key,
                        operands: vec![make_operand(image_address_row, 0, addr_first)].into(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: prov_first,
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::ImageAddress {
                            reference: SelectedImageAddressReference::ByteLiteral {
                                operation: op_second,
                                place: place_second,
                            },
                        },
                        constraint: image_address_key,
                        operands: vec![make_operand(image_address_row, 0, addr_second)].into(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: prov_second,
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::WrappingAddI64,
                        constraint: add_key,
                        operands: vec![
                            make_operand(add_row, 0, addr_first),
                            make_operand(add_row, 1, addr_second),
                            make_operand(add_row, 2, sum_reg),
                        ]
                        .into(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::ReturnScalar,
                        constraint: return_key,
                        operands: vec![make_operand(return_row, 0, sum_reg)].into(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]),
        }
    };

    let build_publication = |second_bytes: [u8; 16], first_align: u8, second_align: u8| {
        NativePublicationFacts::seal(
            vec![NativeFunctionPublication {
                machine: machine_id,
                operation_count: 2,
                sites: vec![
                    (PsiProvenance::Operation(op_first), 0),
                    (PsiProvenance::Operation(op_second), 1),
                ],
                byte_literals: vec![
                    NativeByteLiteral {
                        operation: op_first,
                        place: place_first,
                        alignment: first_align,
                        bytes: Arc::from(vec![29u8; 16]),
                    },
                    NativeByteLiteral {
                        operation: op_second,
                        place: place_second,
                        alignment: second_align,
                        bytes: Arc::from(second_bytes.to_vec()),
                    },
                ],
                call_targets: Vec::new(),
            }],
            Default::default(),
        )
        .unwrap()
    };

    // Positive: identical bytes and equal alignment CSE cleanly, keeping owner `op_first` last.
    let same_publication = build_publication([29u8; 16], 2, 2);
    let mut same_function = build_function();
    assert!(
        super::address_cse::cse_same_block_address_offsets_and_immediates_with_publication(
            &mut same_function,
            Some(&same_publication),
        ),
        "identical byte literals with matching alignment must CSE"
    );
    let remaining_image_addresses: Vec<&SelectedInstruction> = same_function.blocks[0]
        .instructions
        .iter()
        .filter(|instruction| {
            matches!(
                instruction.kind,
                SelectedInstructionKind::ImageAddress { .. }
            )
        })
        .collect();
    assert_eq!(remaining_image_addresses.len(), 1);
    assert_eq!(
        remaining_image_addresses[0]
            .provenance
            .operations
            .last()
            .copied(),
        Some(op_first),
        "surviving ImageAddress must preserve its own owner operation at the tail"
    );

    // Negative 1: different alignments fail closed (do not weaken alignment).
    let misaligned_publication = build_publication([29u8; 16], 1, 4);
    let mut misaligned_function = build_function();
    assert!(
        !super::address_cse::cse_same_block_address_offsets_and_immediates_with_publication(
            &mut misaligned_function,
            Some(&misaligned_publication),
        ),
        "byte literals with differing alignments must fail closed"
    );

    // Negative 2: different byte contents fail closed.
    let different_publication = build_publication([43u8; 16], 2, 2);
    let mut different_function = build_function();
    assert!(
        !super::address_cse::cse_same_block_address_offsets_and_immediates_with_publication(
            &mut different_function,
            Some(&different_publication),
        ),
        "byte literals with distinct contents must not CSE"
    );
}

#[test]
fn fuse_packed_reg_ops_fuses_aarch64_mla_mls_with_scratch_clobbers_and_multi_def_shared_splat() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = environment.selected_keys();
    let packed_keys = PackedRegKeys::from_keys(&keys, &environment).unwrap();
    let mul16_key = keys.packed_mul_i16x8_reg.unwrap();
    let add16_key = packed_keys.add_reg;
    let sub16_key = packed_keys.sub_reg;
    let copy128_key = packed_keys.copy_128_reg.unwrap();
    let return_key = keys.return_unit;

    let mul16_row = environment.constraint(mul16_key).unwrap();
    let add16_row = environment.constraint(add16_key).unwrap();
    let sub16_row = environment.constraint(sub16_key).unwrap();
    let copy128_row = environment.constraint(copy128_key).unwrap();
    let vec_class = mul16_row.operands[0].class;

    let make_operand = |row: &register_model::RegisterInstructionConstraint,
                        operand_index: usize,
                        register: VirtualRegisterId| SelectedOperand {
        operand: row.operands[operand_index].operand,
        virtual_register: register,
        access: row.operands[operand_index].access,
        class: row.operands[operand_index].class,
        fixed_view: row.operands[operand_index].fixed_view,
        tied_to: row.operands[operand_index].tied_to,
        early_clobber: row.operands[operand_index].early_clobber,
    };

    let build_mla_mls_function = |redefine_splat_midway: bool, pin_q28_view: bool| {
        let input_reg = VirtualRegisterId(0);
        let shared_splat = VirtualRegisterId(1);
        let acc_reg = VirtualRegisterId(2);
        let prod_add = VirtualRegisterId(3);
        let mla_out = VirtualRegisterId(4);
        let prod_sub = VirtualRegisterId(5);
        let mls_out = VirtualRegisterId(6);
        let pinned_reg = VirtualRegisterId(7);

        let mut instructions = vec![SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::PackedMulI16x8Reg,
            constraint: mul16_key,
            operands: vec![
                make_operand(mul16_row, 0, input_reg),
                make_operand(mul16_row, 1, shared_splat),
                make_operand(mul16_row, 2, prod_add),
            ]
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: (mul16_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        }];
        if redefine_splat_midway {
            instructions.push(SelectedInstruction {
                id: SelectedInstructionId(10),
                kind: SelectedInstructionKind::PackedCopy128Reg,
                constraint: copy128_key,
                operands: vec![
                    make_operand(copy128_row, 0, input_reg),
                    make_operand(copy128_row, 1, shared_splat),
                ]
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            });
        }
        instructions.push(SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::PackedAddI16x8Reg,
            constraint: add16_key,
            operands: vec![
                make_operand(add16_row, 0, acc_reg),
                make_operand(add16_row, 1, prod_add),
                make_operand(add16_row, 2, mla_out),
            ]
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: (add16_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        });
        instructions.push(SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::PackedMulI16x8Reg,
            constraint: mul16_key,
            operands: vec![
                make_operand(mul16_row, 0, input_reg),
                make_operand(mul16_row, 1, shared_splat),
                make_operand(mul16_row, 2, prod_sub),
            ]
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: (mul16_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        });
        if redefine_splat_midway {
            instructions.push(SelectedInstruction {
                id: SelectedInstructionId(11),
                kind: SelectedInstructionKind::PackedCopy128Reg,
                constraint: copy128_key,
                operands: vec![
                    make_operand(copy128_row, 0, acc_reg),
                    make_operand(copy128_row, 1, shared_splat),
                ]
                .into(),
                implicit_uses: Default::default(),
                implicit_defs: Default::default(),
                clobbers: Default::default(),
                provenance: SelectedInstructionProvenance::default(),
            });
        }
        instructions.push(SelectedInstruction {
            id: SelectedInstructionId(3),
            kind: SelectedInstructionKind::PackedSubI16x8Reg,
            constraint: sub16_key,
            operands: vec![
                make_operand(sub16_row, 0, mla_out),
                make_operand(sub16_row, 1, prod_sub),
                make_operand(sub16_row, 2, mls_out),
            ]
            .into(),
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: (sub16_row.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        });

        let mut virtual_registers: Vec<VirtualRegister> = (0u32..7)
            .map(|reg_index| VirtualRegister {
                id: VirtualRegisterId(reg_index),
                class: vec_class,
                scalar_type: ScalarType::Integer(
                    semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Unsigned,
                        128,
                    )
                    .unwrap(),
                ),
                origin: VirtualRegisterOrigin::EntryParameter {
                    parameter_index: reg_index as usize,
                    source_value: ValueId::new(u64::from(reg_index) + 1).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            })
            .collect();
        if pin_q28_view {
            let q28_view = environment.physical().model().view_named("q28").unwrap().id;
            virtual_registers.push(VirtualRegister {
                id: pinned_reg,
                class: vec_class,
                scalar_type: ScalarType::Integer(
                    semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Unsigned,
                        128,
                    )
                    .unwrap(),
                ),
                origin: VirtualRegisterOrigin::EntryParameter {
                    parameter_index: 7,
                    source_value: ValueId::new(8).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: Some(q28_view),
            });
        }

        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                structural_block_parameters: Vec::new(),
                machine: semantic_vocabulary::MachineId::new(1).unwrap(),
                attachment: None,
                provenance: TerminalPsiProvenance::default(),
                structural: None,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers,
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions,
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(4),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: return_key,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]),
        }
    };

    // Positive: fuses both mla.8h and mls.8h even with multi-def shared_splat and q28..q31 scratch clobbers.
    let mut fused_function = build_mla_mls_function(false, false);
    assert!(super::cleanup::fuse_packed_reg_ops(
        &mut fused_function,
        &environment,
        &packed_keys,
        |register| register == VirtualRegisterId(1),
    ));
    let kinds: Vec<SelectedInstructionKind> = fused_function.blocks[0]
        .instructions
        .iter()
        .map(|instruction| instruction.kind)
        .collect();
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedMulAddI16x8Reg),
        "expected PackedMulAddI16x8Reg (mla.8h), got {kinds:?}"
    );
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedMulSubI16x8Reg),
        "expected PackedMulSubI16x8Reg (mls.8h), got {kinds:?}"
    );

    // Negative 1: intervening redefinition of shared_splat must fail closed.
    let mut redefined_function = build_mla_mls_function(true, false);
    assert!(
        !super::cleanup::fuse_packed_reg_ops(
            &mut redefined_function,
            &environment,
            &packed_keys,
            |register| register == VirtualRegisterId(1),
        ),
        "redefining multi-def source between mul and add/sub must refuse fusion"
    );

    // Negative 2: entry_fixed_view pinned to q28 must fail closed on q28..q31 scratch clobber.
    let mut pinned_function = build_mla_mls_function(false, true);
    assert!(
        !super::cleanup::fuse_packed_reg_ops(
            &mut pinned_function,
            &environment,
            &packed_keys,
            |_| false,
        ),
        "fixed view pinned to clobbered scratch register q28 must refuse fusion"
    );
}

#[derive(Clone, Copy)]
enum MulSubI32x4Shape {
    /// `sub.4s(accumulator, mul.4s(input, factor))`: the fusable `mls.4s` form.
    ProductIsSubtrahend,
    /// `sub.4s(mul.4s(input, factor), accumulator)`: `mls` cannot express it.
    ProductIsMinuend,
    /// The product also feeds a second subtraction, so it must stay materialized.
    ProductHasTwoUses,
    /// A factor is redefined between the multiply and the subtraction.
    FactorRedefinedBetween,
}

fn build_mul_sub_i32x4_function(
    environment: &register_environment::ValidatedTargetRegisterEnvironment,
    shape: MulSubI32x4Shape,
) -> SelectedFunction {
    let keys = environment.selected_keys();
    let mul_key = keys.packed_mul_i32x4_reg.unwrap();
    let sub_key = keys.packed_sub_i32x4_reg.unwrap();
    let copy_key = keys.packed_copy_128_reg.unwrap();
    let mul_row = environment.constraint(mul_key).unwrap();
    let sub_row = environment.constraint(sub_key).unwrap();
    let copy_row = environment.constraint(copy_key).unwrap();
    let vector_class = mul_row.operands[0].class;
    let operand = |row: &register_model::RegisterInstructionConstraint,
                   operand_index: usize,
                   register: VirtualRegisterId| SelectedOperand {
        operand: row.operands[operand_index].operand,
        virtual_register: register,
        access: row.operands[operand_index].access,
        class: row.operands[operand_index].class,
        fixed_view: row.operands[operand_index].fixed_view,
        tied_to: row.operands[operand_index].tied_to,
        early_clobber: row.operands[operand_index].early_clobber,
    };
    let instruction = |id: u32,
                       kind: SelectedInstructionKind,
                       constraint: register_model::RegisterConstraintKey,
                       row: &register_model::RegisterInstructionConstraint,
                       registers: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint,
        operands: registers
            .iter()
            .enumerate()
            .map(|(operand_index, &register)| operand(row, operand_index, register))
            .collect::<Vec<_>>()
            .into(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: (row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let input = VirtualRegisterId(0);
    let factor = VirtualRegisterId(1);
    let accumulator = VirtualRegisterId(2);
    let product = VirtualRegisterId(3);
    let difference = VirtualRegisterId(4);
    let second_difference = VirtualRegisterId(5);
    let mut instructions = vec![instruction(
        0,
        SelectedInstructionKind::PackedMulI32x4Reg,
        mul_key,
        mul_row,
        &[input, factor, product],
    )];
    if matches!(shape, MulSubI32x4Shape::FactorRedefinedBetween) {
        instructions.push(instruction(
            10,
            SelectedInstructionKind::PackedCopy128Reg,
            copy_key,
            copy_row,
            &[accumulator, factor],
        ));
    }
    let (minuend, subtrahend) = match shape {
        MulSubI32x4Shape::ProductIsMinuend => (product, accumulator),
        MulSubI32x4Shape::ProductIsSubtrahend
        | MulSubI32x4Shape::ProductHasTwoUses
        | MulSubI32x4Shape::FactorRedefinedBetween => (accumulator, product),
    };
    instructions.push(instruction(
        1,
        SelectedInstructionKind::PackedSubI32x4Reg,
        sub_key,
        sub_row,
        &[minuend, subtrahend, difference],
    ));
    if matches!(shape, MulSubI32x4Shape::ProductHasTwoUses) {
        instructions.push(instruction(
            2,
            SelectedInstructionKind::PackedSubI32x4Reg,
            sub_key,
            sub_row,
            &[input, product, second_difference],
        ));
    }
    let virtual_registers: Vec<VirtualRegister> = (0u32..6)
        .map(|register_index| VirtualRegister {
            id: VirtualRegisterId(register_index),
            class: vector_class,
            scalar_type: ScalarType::Integer(
                semantic_vocabulary::IntegerType::new(
                    semantic_vocabulary::IntegerSign::Unsigned,
                    128,
                )
                .unwrap(),
            ),
            origin: VirtualRegisterOrigin::EntryParameter {
                parameter_index: register_index as usize,
                source_value: ValueId::new(u64::from(register_index) + 1).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        })
        .collect();
    SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: semantic_vocabulary::MachineId::new(1).unwrap(),
            attachment: None,
            provenance: TerminalPsiProvenance::default(),
            structural: None,
            local_storage_slots: Vec::new(),
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers,
        }),
        entry_block: SelectedBlockId(0),
        blocks: SelectedBlocks::from(vec![SelectedBlock {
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
        }]),
    }
}

#[test]
fn fuse_packed_reg_ops_fuses_aarch64_mls_4s_only_for_single_use_subtrahend_products() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let packed_keys = PackedRegKeys::from_keys(&environment.selected_keys(), &environment).unwrap();
    let kinds_after = |shape: MulSubI32x4Shape| {
        let mut function = build_mul_sub_i32x4_function(&environment, shape);
        let changed =
            super::cleanup::fuse_packed_reg_ops(&mut function, &environment, &packed_keys, |_| {
                false
            });
        let kinds: Vec<SelectedInstructionKind> = function.blocks[0]
            .instructions
            .iter()
            .map(|instruction| instruction.kind)
            .collect();
        (changed, kinds, function)
    };

    let (changed, kinds, function) = kinds_after(MulSubI32x4Shape::ProductIsSubtrahend);
    assert!(changed, "mul.4s + sub.4s must fuse: {kinds:?}");
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedMulSubI32x4Reg),
        "expected PackedMulSubI32x4Reg (mls.4s), got {kinds:?}"
    );
    let fused = function.blocks[0]
        .instructions
        .iter()
        .find(|instruction| instruction.kind == SelectedInstructionKind::PackedMulSubI32x4Reg)
        .unwrap();
    let fused_registers: Vec<VirtualRegisterId> = fused
        .operands
        .iter()
        .map(|operand| operand.virtual_register)
        .collect();
    // (lhs, rhs, minuend, destination) = (input, factor, accumulator, difference).
    assert_eq!(
        fused_registers,
        [
            VirtualRegisterId(0),
            VirtualRegisterId(1),
            VirtualRegisterId(2),
            VirtualRegisterId(4)
        ]
    );

    for shape in [
        MulSubI32x4Shape::ProductIsMinuend,
        MulSubI32x4Shape::ProductHasTwoUses,
        MulSubI32x4Shape::FactorRedefinedBetween,
    ] {
        let (_, kinds, _) = kinds_after(shape);
        assert!(
            !kinds.contains(&SelectedInstructionKind::PackedMulSubI32x4Reg),
            "fusion must fail closed, got {kinds:?}"
        );
        assert!(kinds.contains(&SelectedInstructionKind::PackedMulI32x4Reg));
    }

    // x86-64 has no `mls.4s`; the pass leaves the pair untouched there.
    let x86_environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();
    let x86_packed_keys =
        PackedRegKeys::from_keys(&x86_environment.selected_keys(), &x86_environment).unwrap();
    let mut x86_function =
        build_mul_sub_i32x4_function(&x86_environment, MulSubI32x4Shape::ProductIsSubtrahend);
    super::cleanup::fuse_packed_reg_ops(
        &mut x86_function,
        &x86_environment,
        &x86_packed_keys,
        |_| false,
    );
    assert!(
        x86_function.blocks[0]
            .instructions
            .iter()
            .all(|instruction| instruction.kind != SelectedInstructionKind::PackedMulSubI32x4Reg)
    );
}
