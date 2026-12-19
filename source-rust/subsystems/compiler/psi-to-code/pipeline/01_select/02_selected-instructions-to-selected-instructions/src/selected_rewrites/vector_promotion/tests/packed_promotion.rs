// Tests for 128-bit packed vector promotion, multi-hop local slot elimination,
// external load/store coalescing, addressing-mode and memory-ALU folding,
// movemask OR fusion, constant branch folding, and value-range extension elision.

use super::*;

#[test]
fn promotes_chained_packed_ops_across_local_slots_eliminating_stack_temporaries() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let add_key = keys.packed_add_i16x8.unwrap();
    let sra_key = keys.packed_shift_right_i16x8.unwrap();
    let narrow_key = keys.packed_narrow_i16x8_to_u8x4_saturating.unwrap();
    let load64_key = keys.load64.unwrap();
    let load32_key = keys.load32.unwrap();
    let store64_key = keys.store64.unwrap();
    let store_key = keys.store.unwrap();
    let ret_key = keys.return_unit;

    let fa_row = env.constraint(fa_key).unwrap();
    let add_row = env.constraint(add_key).unwrap();
    let sra_row = env.constraint(sra_key).unwrap();
    let narrow_row = env.constraint(narrow_key).unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let load32_row = env.constraint(load32_key).unwrap();
    let store64_row = env.constraint(store64_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();

    let ext_in = VirtualRegisterId(0);
    let ext_out = VirtualRegisterId(1);
    let p_const = VirtualRegisterId(2);
    let g_const = VirtualRegisterId(3);
    let p_in = VirtualRegisterId(4);
    let p_add = VirtualRegisterId(5);
    let p_sra = VirtualRegisterId(6);
    let p_narrow = VirtualRegisterId(7);
    let g_px = VirtualRegisterId(8);
    let g_zero = VirtualRegisterId(9);

    let slot_const = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let slot_in = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 1,
    };
    let slot_add = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 2,
    };
    let slot_sra = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 3,
    };
    let slot_narrow = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 4,
    };

    let gpr = fa_row.operands[0].class;
    let mut vregs = vec![
        VirtualRegister {
            id: ext_in,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: ext_out,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(2).unwrap(),
                parameter_index: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];
    let scratch_insts = [
        (g_const, SelectedInstructionId(0)),
        (g_zero, SelectedInstructionId(1)),
        (p_const, SelectedInstructionId(2)),
        (p_in, SelectedInstructionId(5)),
        (p_add, SelectedInstructionId(7)),
        (p_sra, SelectedInstructionId(9)),
        (p_narrow, SelectedInstructionId(11)),
        (g_px, SelectedInstructionId(13)),
    ];
    for (vid, iid) in scratch_insts {
        vregs.push(VirtualRegister {
            id: vid,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: iid,
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
    }

    let insts = vec![
        // Build [32, 32, 32, 32, 0, 0, 0, 0] in slot_const.
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(0x0020_0020_0020_0020),
            },
            constraint: keys.materialize_i64,
            operands: vec![SelectedOperand {
                operand: 0,
                virtual_register: g_const,
                access: RegisterOperandAccess::Def,
                class: gpr,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(0),
            },
            constraint: keys.materialize_i64,
            operands: vec![SelectedOperand {
                operand: 0,
                virtual_register: g_zero,
                access: RegisterOperandAccess::Def,
                class: gpr,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_const),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, p_const)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(3),
            kind: SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot_const),
                byte_offset: 0,
            },
            constraint: store64_key,
            operands: vec![op_from(store64_row, 0, g_const)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(4),
            kind: SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot_const),
                byte_offset: 8,
            },
            constraint: store64_key,
            operands: vec![op_from(store64_row, 0, g_zero)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        // Load [i16; 4] zero-extended from ext_in into slot_in.
        SelectedInstruction {
            id: SelectedInstructionId(5),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_in),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, p_in)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(6),
            kind: SelectedInstructionKind::PackedLoadI16x4ZeroExtend,
            constraint: keys.packed_load_i16x4_zero_extend.unwrap(),
            operands: vec![
                op_from(load64_row, 0, ext_in),
                SelectedOperand {
                    operand: 1,
                    virtual_register: p_in,
                    access: RegisterOperandAccess::Use,
                    class: gpr,
                    fixed_view: None,
                    tied_to: None,
                    early_clobber: false,
                },
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        // Add slot_in + slot_const -> slot_add.
        SelectedInstruction {
            id: SelectedInstructionId(7),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_add),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, p_add)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(8),
            kind: SelectedInstructionKind::PackedAddI16x8,
            constraint: add_key,
            operands: vec![
                op_from(add_row, 0, p_in),
                op_from(add_row, 1, p_const),
                op_from(add_row, 2, p_add),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        // Shift right arithmetic -> slot_sra.
        SelectedInstruction {
            id: SelectedInstructionId(9),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_sra),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, p_sra)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(10),
            kind: SelectedInstructionKind::PackedShiftRightArithmeticI16x8 { count: 6 },
            constraint: sra_key,
            operands: vec![op_from(sra_row, 0, p_add), op_from(sra_row, 1, p_sra)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        // Narrow to u8x4 -> slot_narrow, then store 4 bytes to ext_out.
        SelectedInstruction {
            id: SelectedInstructionId(11),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_narrow),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, p_narrow)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(12),
            kind: SelectedInstructionKind::PackedNarrowI16x8ToU8x4Saturating,
            constraint: narrow_key,
            operands: vec![
                op_from(narrow_row, 0, p_sra),
                op_from(narrow_row, 1, p_narrow),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(13),
            kind: SelectedInstructionKind::Load32 { byte_offset: 0 },
            constraint: load32_key,
            operands: vec![
                op_from(load32_row, 0, p_narrow),
                op_from(load32_row, 1, g_px),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(14),
            kind: SelectedInstructionKind::Store {
                byte_offset: 4,
                byte_size: 4,
            },
            constraint: store_key,
            operands: vec![op_from(store_row, 0, ext_out), op_from(store_row, 1, g_px)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
    ];

    let slots = vec![slot_const, slot_in, slot_add, slot_sra, slot_narrow]
        .into_iter()
        .map(|id| SelectedLocalStorageSlot {
            id,
            byte_size: 16,
            alignment: 16,
        })
        .collect();
    let mut func = base_function(slots, vregs, insts, SelectedInstructionId(15), ret_key);
    promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

    assert!(
        func.local_storage_slots.is_empty(),
        "all temporary slots should be eliminated, remaining: {:?}",
        func.local_storage_slots
    );
    let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert!(kinds.contains(&SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset: 0 }));
    assert!(kinds.contains(&SelectedInstructionKind::PackedFromGpr64ZeroExtend));
    assert!(kinds.contains(&SelectedInstructionKind::PackedAddI16x8Reg));
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { count: 6 })
    );
    assert!(kinds.contains(&SelectedInstructionKind::PackedNarrowI16x8ToU8x8SaturatingReg));
    assert!(kinds.contains(&SelectedInstructionKind::PackedStore32 { byte_offset: 4 }));
    assert!(!kinds.iter().any(|k| matches!(
        k,
        SelectedInstructionKind::Store64 { .. } | SelectedInstructionKind::Store { .. }
    )));
    // Each vector register the pass creates states its whole 128-bit width;
    // a Stage 07 spill reads that width to choose a 16-byte slot.
    let vector_class = env
        .constraint(keys.packed_add_i16x8_reg.unwrap())
        .unwrap()
        .operands[2]
        .class;
    let promoted: Vec<_> = func
        .virtual_registers
        .iter()
        .filter(|register| register.class == vector_class)
        .collect();
    assert!(!promoted.is_empty());
    assert!(promoted.iter().all(|register| {
        register.scalar_type
            == ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap())
    }));
}

#[test]
fn preserves_local_slot_when_address_escapes_to_return_or_call() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let sra_key = keys.packed_shift_right_i16x8.unwrap();
    let store64_key = keys.store64.unwrap();
    let ret_key = keys.return_i64;

    let fa_row = env.constraint(fa_key).unwrap();
    let sra_row = env.constraint(sra_key).unwrap();
    let store64_row = env.constraint(store64_key).unwrap();
    let ret_row = env.constraint(ret_key).unwrap();

    let slot = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let gpr = fa_row.operands[0].class;
    let g0 = VirtualRegisterId(0);
    let p0 = VirtualRegisterId(1);
    let p1 = VirtualRegisterId(2);

    let vregs = vec![
        VirtualRegister {
            id: g0,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(0),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: p0,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(1),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: p1,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(4),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];

    let mut func = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: TerminalPsiProvenance {
                operations: vec![],
                edges: vec![],
            },
            structural: None,
            local_storage_slots: vec![SelectedLocalStorageSlot {
                id: slot,
                byte_size: 16,
                alignment: 16,
            }],
            outgoing_arguments: vec![],
            calls: vec![],
            normalized_foreign_calls: vec![],
            memory_accesses: vec![],
            boundary_settlements: vec![],
            virtual_registers: vregs,
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![
                SelectedInstruction {
                    id: SelectedInstructionId(0),
                    kind: SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(0),
                    },
                    constraint: keys.materialize_i64,
                    operands: vec![SelectedOperand {
                        operand: 0,
                        virtual_register: g0,
                        access: RegisterOperandAccess::Def,
                        class: gpr,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    }],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: 0,
                    },
                    constraint: fa_key,
                    operands: vec![op_from(fa_row, 0, p0)],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::Store64 {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: 0,
                    },
                    constraint: store64_key,
                    operands: vec![op_from(store64_row, 0, g0)],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::PackedShiftRightArithmeticI16x8 { count: 1 },
                    constraint: sra_key,
                    operands: vec![op_from(sra_row, 0, p0), op_from(sra_row, 1, p0)],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(4),
                    kind: SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: 0,
                    },
                    constraint: fa_key,
                    operands: vec![op_from(fa_row, 0, p1)],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
            ],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(5),
                    kind: SelectedInstructionKind::ReturnScalar,
                    constraint: ret_key,
                    operands: vec![op_from(ret_row, 0, p1)],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        }]
        .into(),
    };

    promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

    assert_eq!(func.local_storage_slots.len(), 1);
    assert!(func.blocks[0].instructions.iter().any(|i| matches!(
        i.kind,
        SelectedInstructionKind::PackedStore128 { byte_offset: 0 }
            | SelectedInstructionKind::PackedStore128Frame { byte_offset: 0, .. }
    )));
}

#[test]
fn coalesces_external_zero_stores_without_carrying_a_vector_across_a_call() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let keys = env.selected_keys();
    let store_key = keys.store.unwrap();
    let ret_key = keys.return_unit;
    let store_row = env.constraint(store_key).unwrap();
    let gpr = store_row.operands[0].class;

    let ext_ptr = VirtualRegisterId(0);
    let g_zero = VirtualRegisterId(1);
    let vregs = vec![
        VirtualRegister {
            id: ext_ptr,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: g_zero,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(0),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];
    let store = |id, byte_offset| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind: SelectedInstructionKind::Store {
            byte_offset,
            byte_size: 8,
        },
        constraint: store_key,
        operands: vec![
            op_from(store_row, 0, ext_ptr),
            op_from(store_row, 1, g_zero),
        ],
        implicit_uses: vec![],
        implicit_defs: vec![],
        clobbers: vec![],
        provenance: SelectedInstructionProvenance::default(),
    };
    let call_target = selected_instructions::SelectedCallTarget::Machine(
        semantic_vocabulary::MachineId::new(7).unwrap(),
    );
    let call = SelectedInstructionKind::CallUnit {
        target: call_target,
    };
    let insts = vec![
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(0),
            },
            constraint: keys.materialize_i64,
            operands: vec![SelectedOperand {
                operand: 0,
                virtual_register: g_zero,
                access: RegisterOperandAccess::Def,
                class: gpr,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        store(1, 0),
        store(2, 8),
        store(3, 16),
        store(4, 24),
        SelectedInstruction {
            id: SelectedInstructionId(5),
            kind: call,
            constraint: env.selected_keys().call_unit[0],
            operands: vec![],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: env
                .constraint(env.selected_keys().call_unit[0])
                .unwrap()
                .clobbers
                .clone(),
            provenance: SelectedInstructionProvenance::default(),
        },
        store(6, 32),
        store(7, 40),
    ];

    let mut func = base_function(vec![], vregs, insts, SelectedInstructionId(8), ret_key);
    promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

    let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert_eq!(
        kinds,
        vec![
            SelectedInstructionKind::PackedMaterializeZero,
            SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
            SelectedInstructionKind::PackedStore128 { byte_offset: 16 },
            call,
            SelectedInstructionKind::PackedMaterializeZero,
            SelectedInstructionKind::PackedStore128 { byte_offset: 32 },
        ]
    );
}

#[test]
fn preserves_boundary_floating_control_slots_around_foreign_calls() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let keys = env.selected_keys();
    let save_key = keys.save_floating_control.unwrap();
    let restore_key = keys.restore_floating_control.unwrap();
    let ret_key = keys.return_unit;
    let boundary_slot = LocalStorageSlotId::Boundary {
        operation: semantic_vocabulary::OperationId::new(9).unwrap(),
    };
    let insts = vec![
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::SaveFloatingControl {
                slot: boundary_slot,
            },
            constraint: save_key,
            operands: vec![],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::RestoreFloatingControl {
                slot: boundary_slot,
            },
            constraint: restore_key,
            operands: vec![],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
    ];
    let mut func = base_function(
        vec![SelectedLocalStorageSlot {
            id: boundary_slot,
            byte_size: 8,
            alignment: 8,
        }],
        vec![],
        insts,
        SelectedInstructionId(2),
        ret_key,
    );
    promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

    assert_eq!(func.local_storage_slots.len(), 1);
    assert_eq!(func.local_storage_slots[0].id, boundary_slot);
    assert_eq!(func.blocks[0].instructions.len(), 2);
}

#[test]
fn eliminates_multi_hop_local_slot_copy_chains_feeding_packed_ops() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let add_key = keys.packed_add_i16x8.unwrap();
    let sra_key = keys.packed_shift_right_i16x8.unwrap();
    let load64_key = keys.load64.unwrap();
    let store_key = keys.store.unwrap();
    let ret_key = keys.return_unit;

    let fa_row = env.constraint(fa_key).unwrap();
    let add_row = env.constraint(add_key).unwrap();
    let sra_row = env.constraint(sra_key).unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();

    let ext_in = VirtualRegisterId(0);
    let ext_out = VirtualRegisterId(1);
    let p1 = VirtualRegisterId(2);
    let p2 = VirtualRegisterId(3);
    let p3 = VirtualRegisterId(4);
    let p_out = VirtualRegisterId(5);
    let g1_lo = VirtualRegisterId(6);
    let g1_hi = VirtualRegisterId(7);
    let g2_lo = VirtualRegisterId(8);
    let g2_hi = VirtualRegisterId(9);
    let g_out_lo = VirtualRegisterId(10);
    let g_out_hi = VirtualRegisterId(11);

    let s1 = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let s2 = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 1,
    };
    let s3 = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 2,
    };
    let s_out = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 3,
    };

    let gpr = fa_row.operands[0].class;
    let mut vregs = vec![
        VirtualRegister {
            id: ext_in,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: ext_out,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(2).unwrap(),
                parameter_index: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];
    for (vid, iid) in [
        (p1, 0),
        (p2, 2),
        (g1_lo, 3),
        (g1_hi, 5),
        (p3, 7),
        (g2_lo, 8),
        (g2_hi, 10),
        (p_out, 12),
        (g_out_lo, 14),
        (g_out_hi, 15),
    ] {
        vregs.push(VirtualRegister {
            id: vid,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(iid),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
    }

    let insts = vec![
        // 0: p1 = &s1
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(s1),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, p1)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        // 1: s1 = add(ext_in, ext_in)
        SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::PackedAddI16x8,
            constraint: add_key,
            operands: vec![
                op_from(add_row, 0, ext_in),
                op_from(add_row, 1, ext_in),
                op_from(add_row, 2, p1),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        // 2..6: s2 = copy(s1)
        SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(s2),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, p2)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(3),
            kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
            constraint: load64_key,
            operands: vec![op_from(load64_row, 0, p1), op_from(load64_row, 1, g1_lo)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(4),
            kind: SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            constraint: store_key,
            operands: vec![op_from(store_row, 0, p2), op_from(store_row, 1, g1_lo)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(5),
            kind: SelectedInstructionKind::Load64 { byte_offset: 8 },
            constraint: load64_key,
            operands: vec![op_from(load64_row, 0, p1), op_from(load64_row, 1, g1_hi)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(6),
            kind: SelectedInstructionKind::Store {
                byte_offset: 8,
                byte_size: 8,
            },
            constraint: store_key,
            operands: vec![op_from(store_row, 0, p2), op_from(store_row, 1, g1_hi)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        // 7..11: s3 = copy(s2)
        SelectedInstruction {
            id: SelectedInstructionId(7),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(s3),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, p3)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(8),
            kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
            constraint: load64_key,
            operands: vec![op_from(load64_row, 0, p2), op_from(load64_row, 1, g2_lo)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(9),
            kind: SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            constraint: store_key,
            operands: vec![op_from(store_row, 0, p3), op_from(store_row, 1, g2_lo)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(10),
            kind: SelectedInstructionKind::Load64 { byte_offset: 8 },
            constraint: load64_key,
            operands: vec![op_from(load64_row, 0, p2), op_from(load64_row, 1, g2_hi)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(11),
            kind: SelectedInstructionKind::Store {
                byte_offset: 8,
                byte_size: 8,
            },
            constraint: store_key,
            operands: vec![op_from(store_row, 0, p3), op_from(store_row, 1, g2_hi)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        // 12..13: s_out = sra(s3, 1)
        SelectedInstruction {
            id: SelectedInstructionId(12),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(s_out),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, p_out)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(13),
            kind: SelectedInstructionKind::PackedShiftRightArithmeticI16x8 { count: 1 },
            constraint: sra_key,
            operands: vec![op_from(sra_row, 0, p3), op_from(sra_row, 1, p_out)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        // 14..17: store s_out to ext_out
        SelectedInstruction {
            id: SelectedInstructionId(14),
            kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
            constraint: load64_key,
            operands: vec![
                op_from(load64_row, 0, p_out),
                op_from(load64_row, 1, g_out_lo),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(15),
            kind: SelectedInstructionKind::Load64 { byte_offset: 8 },
            constraint: load64_key,
            operands: vec![
                op_from(load64_row, 0, p_out),
                op_from(load64_row, 1, g_out_hi),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(16),
            kind: SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            constraint: store_key,
            operands: vec![
                op_from(store_row, 0, ext_out),
                op_from(store_row, 1, g_out_lo),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(17),
            kind: SelectedInstructionKind::Store {
                byte_offset: 8,
                byte_size: 8,
            },
            constraint: store_key,
            operands: vec![
                op_from(store_row, 0, ext_out),
                op_from(store_row, 1, g_out_hi),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
    ];

    let slots = [s1, s2, s3, s_out]
        .into_iter()
        .map(|id| SelectedLocalStorageSlot {
            id,
            byte_size: 16,
            alignment: 16,
        })
        .collect();
    let mut func = base_function(slots, vregs, insts, SelectedInstructionId(18), ret_key);
    promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

    assert!(
        func.local_storage_slots.is_empty(),
        "all multi-hop copy slots should be eliminated, remaining: {:?}",
        func.local_storage_slots
    );
    let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert!(kinds.contains(&SelectedInstructionKind::PackedAddI16x8Reg));
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { count: 1 })
    );
    assert!(kinds.contains(&SelectedInstructionKind::PackedStore128 { byte_offset: 0 }));
    assert!(
        !kinds.iter().any(|k| matches!(
            k,
            SelectedInstructionKind::Load64 { .. } | SelectedInstructionKind::Store { .. }
        )),
        "expected all scalar Load64/Store hops eliminated, got: {kinds:?}"
    );
}

#[test]
fn coalesces_external_zero_stores_across_intervening_local_slot_load() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let store64_key = keys.store64.unwrap();
    let load64_key = keys.load64.unwrap();
    let store_key = keys.store.unwrap();
    let ret_key = keys.return_unit;

    let fa_row = env.constraint(fa_key).unwrap();
    let store64_row = env.constraint(store64_key).unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let gpr = fa_row.operands[0].class;

    let ext_ptr = VirtualRegisterId(0);
    let g_zero = VirtualRegisterId(1);
    let p_local = VirtualRegisterId(2);
    let g_loaded1 = VirtualRegisterId(3);
    let g_loaded2 = VirtualRegisterId(4);
    let slot = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };

    let mut vregs = vec![VirtualRegister {
        id: ext_ptr,
        scalar_type: i64_ty(),
        class: gpr,
        origin: VirtualRegisterOrigin::EntryParameter {
            source_value: ValueId::new(1).unwrap(),
            parameter_index: 0,
        },
        definition_site: None,
        entry_fixed_view: None,
    }];
    for (vid, iid) in [(g_zero, 0), (p_local, 1), (g_loaded1, 4), (g_loaded2, 6)] {
        vregs.push(VirtualRegister {
            id: vid,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(iid),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
    }

    let insts = vec![
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(0),
            },
            constraint: keys.materialize_i64,
            operands: vec![SelectedOperand {
                operand: 0,
                virtual_register: g_zero,
                access: RegisterOperandAccess::Def,
                class: gpr,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, p_local)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            constraint: store64_key,
            operands: vec![op_from(store64_row, 0, g_zero)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(3),
            kind: SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 8,
            },
            constraint: store64_key,
            operands: vec![op_from(store64_row, 0, g_zero)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(4),
            kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
            constraint: load64_key,
            operands: vec![
                op_from(load64_row, 0, p_local),
                op_from(load64_row, 1, g_loaded1),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(5),
            kind: SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            constraint: store_key,
            operands: vec![
                op_from(store_row, 0, ext_ptr),
                op_from(store_row, 1, g_loaded1),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(6),
            kind: SelectedInstructionKind::Load64 { byte_offset: 8 },
            constraint: load64_key,
            operands: vec![
                op_from(load64_row, 0, p_local),
                op_from(load64_row, 1, g_loaded2),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(7),
            kind: SelectedInstructionKind::Store {
                byte_offset: 8,
                byte_size: 8,
            },
            constraint: store_key,
            operands: vec![
                op_from(store_row, 0, ext_ptr),
                op_from(store_row, 1, g_loaded2),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
    ];

    let mut func = base_function(
        vec![SelectedLocalStorageSlot {
            id: slot,
            byte_size: 16,
            alignment: 16,
        }],
        vregs,
        insts,
        SelectedInstructionId(8),
        ret_key,
    );
    promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

    assert!(func.local_storage_slots.is_empty());
    let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert_eq!(
        kinds,
        vec![
            SelectedInstructionKind::PackedMaterializeZero,
            SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
        ]
    );
}

#[test]
fn coalesces_edge_carrying_vector_stores_and_refuses_obligation_carrying_stores() {
    use semantic_vocabulary::{EdgeId, ObligationId};

    let build_case = |target: NativeTarget,
                      with_obligation: bool|
     -> (SelectedFunction, ValidatedTargetRegisterEnvironment) {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let fa_key = keys.frame_address.unwrap();
        let xor_key = keys.packed_bit_xor_u64x2.unwrap();
        let load64_key = keys.load64.unwrap();
        let store_key = keys.store.unwrap();
        let ret_key = keys.return_unit;

        let fa_row = env.constraint(fa_key).unwrap();
        let xor_row = env.constraint(xor_key).unwrap();
        let load64_row = env.constraint(load64_key).unwrap();
        let store_row = env.constraint(store_key).unwrap();
        let gpr = fa_row.operands[0].class;

        let src_a = VirtualRegisterId(0);
        let src_b = VirtualRegisterId(1);
        let dst_ext = VirtualRegisterId(2);
        let p_tmp = VirtualRegisterId(3);
        let g_lo = VirtualRegisterId(4);
        let g_hi = VirtualRegisterId(5);
        let tmp_slot = LocalStorageSlotId::Inlined {
            call_site: 0,
            slot_index: 0,
        };

        let mut vregs = vec![
            VirtualRegister {
                id: src_a,
                scalar_type: i64_ty(),
                class: gpr,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: src_b,
                scalar_type: i64_ty(),
                class: gpr,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(2).unwrap(),
                    parameter_index: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: dst_ext,
                scalar_type: i64_ty(),
                class: gpr,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(3).unwrap(),
                    parameter_index: 2,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ];
        for (vid, iid) in [(p_tmp, 0), (g_lo, 2), (g_hi, 4)] {
            vregs.push(VirtualRegister {
                id: vid,
                scalar_type: i64_ty(),
                class: gpr,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(iid),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            });
        }

        let mut copy_prov = SelectedInstructionProvenance::default();
        copy_prov.edges.push(EdgeId::new(1).unwrap());
        let mut store_prov = copy_prov.clone();
        if with_obligation {
            store_prov.obligations.push(ObligationId::new(1).unwrap());
        }

        let insts = vec![
            SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(tmp_slot),
                    byte_offset: 0,
                },
                constraint: fa_key,
                operands: vec![op_from(fa_row, 0, p_tmp)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::PackedBitXorU64x2,
                constraint: xor_key,
                operands: vec![
                    op_from(xor_row, 0, src_a),
                    op_from(xor_row, 1, src_b),
                    op_from(xor_row, 2, p_tmp),
                ],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
                constraint: load64_key,
                operands: vec![op_from(load64_row, 0, p_tmp), op_from(load64_row, 1, g_lo)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: copy_prov.clone(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(3),
                kind: SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                constraint: store_key,
                operands: vec![op_from(store_row, 0, dst_ext), op_from(store_row, 1, g_lo)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: store_prov.clone(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(4),
                kind: SelectedInstructionKind::Load64 { byte_offset: 8 },
                constraint: load64_key,
                operands: vec![op_from(load64_row, 0, p_tmp), op_from(load64_row, 1, g_hi)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: copy_prov,
            },
            SelectedInstruction {
                id: SelectedInstructionId(5),
                kind: SelectedInstructionKind::Store {
                    byte_offset: 8,
                    byte_size: 8,
                },
                constraint: store_key,
                operands: vec![op_from(store_row, 0, dst_ext), op_from(store_row, 1, g_hi)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: store_prov,
            },
        ];

        let mut func = base_function(
            vec![SelectedLocalStorageSlot {
                id: tmp_slot,
                byte_size: 16,
                alignment: 16,
            }],
            vregs,
            insts,
            SelectedInstructionId(6),
            ret_key,
        );
        promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();
        (func, env)
    };

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let (pos, _) = build_case(target, false);
        let pos_kinds: Vec<_> = pos.blocks[0].instructions.iter().map(|i| i.kind).collect();
        assert!(
            pos_kinds.contains(&SelectedInstructionKind::PackedStore128 { byte_offset: 0 }),
            "expected coalesced PackedStore128 for {target:?}, got {pos_kinds:?}"
        );
        assert!(
            !pos_kinds.iter().any(|k| matches!(
                k,
                SelectedInstructionKind::PackedStore64 { .. }
                    | SelectedInstructionKind::Store { .. }
                    | SelectedInstructionKind::Load64 { .. }
            )),
            "expected split 8-byte stores and local reloads eliminated for {target:?}, got {pos_kinds:?}"
        );
        assert!(
            pos.blocks[0]
                .instructions
                .iter()
                .any(|i| i.provenance.edges.contains(&EdgeId::new(1).unwrap())),
            "expected coalesced store or host instruction to retain EdgeId(1)"
        );

        let (neg, _) = build_case(target, true);
        let neg_kinds: Vec<_> = neg.blocks[0].instructions.iter().map(|i| i.kind).collect();
        assert!(
            !neg_kinds.contains(&SelectedInstructionKind::PackedStore128 { byte_offset: 0 }),
            "obligation-carrying stores must not coalesce for {target:?}, got {neg_kinds:?}"
        );
    }
}

#[test]
fn folds_repeated_indexed_element_addresses_for_adjacent_blocks() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let ao_key = keys.address_offset.unwrap();
    let add_key = keys.add_i64;
    let mul_key = keys.multiply_i64;
    let pack_load_key = keys.packed_load_i16x4_zero_extend.unwrap();
    let pack_store32_key = keys.packed_narrow_i16x8_to_u8x4_saturating.unwrap();
    let ret_key = keys.return_unit;

    let fa_row = env.constraint(fa_key).unwrap();
    let ao_row = env.constraint(ao_key).unwrap();
    let add_row = env.constraint(add_key).unwrap();
    let mul_row = env.constraint(mul_key).unwrap();
    let pack_load_row = env.constraint(pack_load_key).unwrap();
    let pack_store32_row = env.constraint(pack_store32_key).unwrap();

    let ext_base = VirtualRegisterId(0);
    let idx = VirtualRegisterId(1);
    let c1 = VirtualRegisterId(2);
    let idx1 = VirtualRegisterId(3);
    let c64a = VirtualRegisterId(4);
    let off_a = VirtualRegisterId(5);
    let base_a8 = VirtualRegisterId(6);
    let ptr_a = VirtualRegisterId(7);
    let c64b = VirtualRegisterId(8);
    let off_b = VirtualRegisterId(9);
    let base_b8 = VirtualRegisterId(10);
    let ptr_b = VirtualRegisterId(11);
    let p_tmp_a = VirtualRegisterId(12);
    let p_tmp_b = VirtualRegisterId(13);

    let slot_a = LocalStorageSlotId::Structural {
        operation: semantic_vocabulary::OperationId::new(1).unwrap(),
        place: semantic_vocabulary::PlaceId::new(1).unwrap(),
    };
    let slot_b = LocalStorageSlotId::Structural {
        operation: semantic_vocabulary::OperationId::new(2).unwrap(),
        place: semantic_vocabulary::PlaceId::new(2).unwrap(),
    };
    let gpr = fa_row.operands[0].class;
    let mut vregs = vec![
        VirtualRegister {
            id: ext_base,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: idx,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(2).unwrap(),
                parameter_index: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];
    for (vid, iid) in [
        (c1, 0),
        (idx1, 1),
        (c64a, 2),
        (off_a, 3),
        (base_a8, 4),
        (ptr_a, 5),
        (c64b, 6),
        (off_b, 7),
        (base_b8, 8),
        (ptr_b, 9),
        (p_tmp_a, 10),
        (p_tmp_b, 12),
    ] {
        vregs.push(VirtualRegister {
            id: vid,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(iid),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
    }

    let ob = semantic_vocabulary::ObligationId::new(1).unwrap();
    let ob_fact = optimization_core::AcceptedObligationFactIdentity::from_canonical_bytes(b"test");
    let ob_prov = SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            obligations: vec![ob],
            ..Default::default()
        },
    );

    let insts = vec![
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(1),
            },
            constraint: keys.materialize_i64,
            operands: vec![op_from(
                env.constraint(keys.materialize_i64).unwrap(),
                0,
                c1,
            )],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: ob_prov.clone(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::ExactAddI64 {
                obligation: ob,
                accepted_fact: ob_fact,
            },
            constraint: add_key,
            operands: vec![
                op_from(add_row, 0, idx),
                op_from(add_row, 1, c1),
                op_from(add_row, 2, idx1),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: ob_prov.clone(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(64),
            },
            constraint: keys.materialize_i64,
            operands: vec![op_from(
                env.constraint(keys.materialize_i64).unwrap(),
                0,
                c64a,
            )],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: ob_prov.clone(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(3),
            kind: SelectedInstructionKind::WrappingMultiplyI64,
            constraint: mul_key,
            operands: vec![
                op_from(mul_row, 0, idx),
                op_from(mul_row, 1, c64a),
                op_from(mul_row, 2, off_a),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: ob_prov.clone(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(4),
            kind: SelectedInstructionKind::AddressOffset { byte_offset: 8 },
            constraint: ao_key,
            operands: vec![op_from(ao_row, 0, ext_base), op_from(ao_row, 1, base_a8)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(5),
            kind: SelectedInstructionKind::ByteViewAddress,
            constraint: add_key,
            operands: vec![
                op_from(add_row, 0, base_a8),
                op_from(add_row, 1, off_a),
                op_from(add_row, 2, ptr_a),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(6),
            kind: SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(64),
            },
            constraint: keys.materialize_i64,
            operands: vec![op_from(
                env.constraint(keys.materialize_i64).unwrap(),
                0,
                c64b,
            )],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: ob_prov.clone(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(7),
            kind: SelectedInstructionKind::WrappingMultiplyI64,
            constraint: mul_key,
            operands: vec![
                op_from(mul_row, 0, idx1),
                op_from(mul_row, 1, c64b),
                op_from(mul_row, 2, off_b),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: ob_prov,
        },
        SelectedInstruction {
            id: SelectedInstructionId(8),
            kind: SelectedInstructionKind::AddressOffset { byte_offset: 8 },
            constraint: ao_key,
            operands: vec![op_from(ao_row, 0, ext_base), op_from(ao_row, 1, base_b8)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(9),
            kind: SelectedInstructionKind::ByteViewAddress,
            constraint: add_key,
            operands: vec![
                op_from(add_row, 0, base_b8),
                op_from(add_row, 1, off_b),
                op_from(add_row, 2, ptr_b),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(10),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_a),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, p_tmp_a)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(11),
            kind: SelectedInstructionKind::PackedLoadI16x4ZeroExtend,
            constraint: pack_load_key,
            operands: vec![
                op_from(pack_load_row, 0, ptr_a),
                op_from(pack_load_row, 1, p_tmp_a),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(12),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_b),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, p_tmp_b)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(13),
            kind: SelectedInstructionKind::PackedLoadI16x4ZeroExtend,
            constraint: pack_load_key,
            operands: vec![
                op_from(pack_load_row, 0, ptr_b),
                op_from(pack_load_row, 1, p_tmp_b),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(14),
            kind: SelectedInstructionKind::PackedNarrowI16x8ToU8x4Saturating,
            constraint: pack_store32_key,
            operands: vec![
                op_from(pack_store32_row, 0, p_tmp_a),
                op_from(pack_store32_row, 1, ptr_a),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(15),
            kind: SelectedInstructionKind::PackedNarrowI16x8ToU8x4Saturating,
            constraint: pack_store32_key,
            operands: vec![
                op_from(pack_store32_row, 0, p_tmp_b),
                op_from(pack_store32_row, 1, ptr_b),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
    ];

    let mut func = base_function(
        vec![
            SelectedLocalStorageSlot {
                id: slot_a,
                byte_size: 16,
                alignment: 16,
            },
            SelectedLocalStorageSlot {
                id: slot_b,
                byte_size: 16,
                alignment: 16,
            },
        ],
        vregs,
        insts,
        SelectedInstructionId(16),
        ret_key,
    );
    promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

    let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
    let mul_count = kinds
        .iter()
        .filter(|k| {
            matches!(
                k,
                SelectedInstructionKind::WrappingMultiplyI64Immediate { immediate: 64 }
            )
        })
        .count();
    let bva_count = kinds
        .iter()
        .filter(|k| matches!(k, SelectedInstructionKind::ByteViewAddress))
        .count();
    let add_count = kinds
        .iter()
        .filter(|k| matches!(k, SelectedInstructionKind::ExactAddI64 { .. }))
        .count();
    assert_eq!(mul_count, 1, "kinds={kinds:?}");
    assert_eq!(bva_count, 1, "kinds={kinds:?}");
    assert_eq!(add_count, 0, "kinds={kinds:?}");
    assert!(kinds.contains(&SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset: 8 }));
    assert!(kinds.contains(&SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset: 72 }));
}

#[test]
fn folds_paired_external_load64_through_local_slot_to_packed_load128_and_drops_dead_loads() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let ao_key = keys.address_offset.unwrap();
    let add_key = keys.add_i64;
    let mul_key = keys.multiply_i64;
    let load64_key = keys.load64.unwrap();
    let store64_key = keys.store64.unwrap();
    let pack_add_key = keys.packed_add_u8x16.unwrap();
    let ret_key = keys.return_unit;

    let fa_row = env.constraint(fa_key).unwrap();
    let ao_row = env.constraint(ao_key).unwrap();
    let add_row = env.constraint(add_key).unwrap();
    let mul_row = env.constraint(mul_key).unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let store64_row = env.constraint(store64_key).unwrap();
    let pack_add_row = env.constraint(pack_add_key).unwrap();

    let src1 = VirtualRegisterId(0);
    let src2 = VirtualRegisterId(1);
    let dst = VirtualRegisterId(2);
    let idx = VirtualRegisterId(3);
    let c16 = VirtualRegisterId(4);
    let off1 = VirtualRegisterId(5);
    let p1 = VirtualRegisterId(6);
    let p1_8 = VirtualRegisterId(7);
    let lo1 = VirtualRegisterId(8);
    let hi1 = VirtualRegisterId(9);
    let lp1 = VirtualRegisterId(10);
    let off2 = VirtualRegisterId(11);
    let p2 = VirtualRegisterId(12);
    let p2_8 = VirtualRegisterId(13);
    let lo2 = VirtualRegisterId(14);
    let hi2 = VirtualRegisterId(15);
    let lp2 = VirtualRegisterId(16);
    let lp_out = VirtualRegisterId(17);

    let slot1 = LocalStorageSlotId::Structural {
        operation: semantic_vocabulary::OperationId::new(1).unwrap(),
        place: semantic_vocabulary::PlaceId::new(1).unwrap(),
    };
    let slot2 = LocalStorageSlotId::Structural {
        operation: semantic_vocabulary::OperationId::new(2).unwrap(),
        place: semantic_vocabulary::PlaceId::new(2).unwrap(),
    };
    let gpr = fa_row.operands[0].class;
    let mut vregs: Vec<VirtualRegister> = [src1, src2, dst, idx]
        .into_iter()
        .enumerate()
        .map(|(i, id)| VirtualRegister {
            id,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(i as u64 + 1).unwrap(),
                parameter_index: i,
            },
            definition_site: None,
            entry_fixed_view: None,
        })
        .collect();
    for (vid, iid) in [
        (c16, 0),
        (off1, 1),
        (p1, 2),
        (p1_8, 3),
        (lo1, 4),
        (hi1, 5),
        (lp1, 6),
        (off2, 9),
        (p2, 10),
        (p2_8, 11),
        (lo2, 12),
        (hi2, 13),
        (lp2, 14),
        (lp_out, 17),
    ] {
        vregs.push(VirtualRegister {
            id: vid,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(iid),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
    }

    let insts = vec![
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(16),
            },
            constraint: keys.materialize_i64,
            operands: vec![op_from(
                env.constraint(keys.materialize_i64).unwrap(),
                0,
                c16,
            )],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::WrappingMultiplyI64,
            constraint: mul_key,
            operands: vec![
                op_from(mul_row, 0, idx),
                op_from(mul_row, 1, c16),
                op_from(mul_row, 2, off1),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::ByteViewAddress,
            constraint: add_key,
            operands: vec![
                op_from(add_row, 0, src1),
                op_from(add_row, 1, off1),
                op_from(add_row, 2, p1),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(3),
            kind: SelectedInstructionKind::AddressOffset { byte_offset: 8 },
            constraint: ao_key,
            operands: vec![op_from(ao_row, 0, p1), op_from(ao_row, 1, p1_8)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(4),
            kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
            constraint: load64_key,
            operands: vec![op_from(load64_row, 0, p1), op_from(load64_row, 1, lo1)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(5),
            kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
            constraint: load64_key,
            operands: vec![op_from(load64_row, 0, p1_8), op_from(load64_row, 1, hi1)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(6),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot1),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, lp1)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(7),
            kind: SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot1),
                byte_offset: 0,
            },
            constraint: store64_key,
            operands: vec![op_from(store64_row, 0, lo1)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(8),
            kind: SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot1),
                byte_offset: 8,
            },
            constraint: store64_key,
            operands: vec![op_from(store64_row, 0, hi1)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(9),
            kind: SelectedInstructionKind::WrappingMultiplyI64,
            constraint: mul_key,
            operands: vec![
                op_from(mul_row, 0, idx),
                op_from(mul_row, 1, c16),
                op_from(mul_row, 2, off2),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(10),
            kind: SelectedInstructionKind::ByteViewAddress,
            constraint: add_key,
            operands: vec![
                op_from(add_row, 0, src2),
                op_from(add_row, 1, off2),
                op_from(add_row, 2, p2),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(11),
            kind: SelectedInstructionKind::AddressOffset { byte_offset: 8 },
            constraint: ao_key,
            operands: vec![op_from(ao_row, 0, p2), op_from(ao_row, 1, p2_8)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(12),
            kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
            constraint: load64_key,
            operands: vec![op_from(load64_row, 0, p2), op_from(load64_row, 1, lo2)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(13),
            kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
            constraint: load64_key,
            operands: vec![op_from(load64_row, 0, p2_8), op_from(load64_row, 1, hi2)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(14),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot2),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, lp2)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(15),
            kind: SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot2),
                byte_offset: 0,
            },
            constraint: store64_key,
            operands: vec![op_from(store64_row, 0, lo2)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(16),
            kind: SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot2),
                byte_offset: 8,
            },
            constraint: store64_key,
            operands: vec![op_from(store64_row, 0, hi2)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(17),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot1),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, lp_out)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(18),
            kind: SelectedInstructionKind::PackedAddU8x16,
            constraint: pack_add_key,
            operands: vec![
                op_from(pack_add_row, 0, lp1),
                op_from(pack_add_row, 1, lp2),
                op_from(pack_add_row, 2, dst),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
    ];

    let mut func = base_function(
        vec![
            SelectedLocalStorageSlot {
                id: slot1,
                byte_size: 16,
                alignment: 16,
            },
            SelectedLocalStorageSlot {
                id: slot2,
                byte_size: 16,
                alignment: 16,
            },
        ],
        vregs,
        insts,
        SelectedInstructionId(19),
        ret_key,
    );
    promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

    let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
    let load128_count = kinds
        .iter()
        .filter(|k| {
            matches!(
                k,
                SelectedInstructionKind::PackedLoad128Indexed {
                    byte_offset: 0,
                    scale: 1
                }
            )
        })
        .count();
    let scalar_load64_count = kinds
        .iter()
        .filter(|k| matches!(k, SelectedInstructionKind::Load64 { .. }))
        .count();
    let pair_count = kinds
        .iter()
        .filter(|k| matches!(k, SelectedInstructionKind::PackedFromGpr64Pair))
        .count();
    let mul_count = kinds
        .iter()
        .filter(|k| {
            matches!(
                k,
                SelectedInstructionKind::WrappingMultiplyI64Immediate { immediate: 16 }
            )
        })
        .count();
    assert_eq!(load128_count, 2, "kinds={kinds:?}");
    assert_eq!(scalar_load64_count, 0, "kinds={kinds:?}");
    assert_eq!(pair_count, 0, "kinds={kinds:?}");
    assert_eq!(mul_count, 2, "kinds={kinds:?}");
    assert!(kinds.contains(&SelectedInstructionKind::PackedAddU8x16Reg));
    assert!(kinds.contains(&SelectedInstructionKind::PackedStore128 { byte_offset: 0 }));
}

#[test]
fn x86_baseline_addressing_and_mem_alu_fold_preserves_soundness_boundaries() {
    use selected_instructions::{
        MachineSemanticKind, SelectedMemoryAccess, SelectedMemoryAccessOrigin,
    };
    use semantic_vocabulary::{OperationId, PlaceId};

    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let ao_key = keys.address_offset.unwrap();
    let shl_key = keys
        .for_semantic(MachineSemanticKind::ShiftLeftI64Immediate)
        .unwrap();
    let wadd_key = keys
        .for_semantic(MachineSemanticKind::WrappingAddI64)
        .unwrap();
    let load8_key = keys.load8.unwrap();
    let load64_key = keys.load64.unwrap();
    let store_key = keys.store.unwrap();
    let cmp_key = keys.compare_i64;
    let cmp_imm_key = keys.compare_i64_immediate;
    let mbool_lt_key = keys
        .for_semantic(MachineSemanticKind::MaterializeBooleanI64LessThan)
        .unwrap();
    let mbool_ult_key = keys
        .for_semantic(MachineSemanticKind::MaterializeBooleanU64LessThan)
        .unwrap();
    let ret_key = keys.return_unit;

    let fa_row = env.constraint(fa_key).unwrap();
    let ao_row = env.constraint(ao_key).unwrap();
    let shl_row = env.constraint(shl_key).unwrap();
    let wadd_row = env.constraint(wadd_key).unwrap();
    let load8_row = env.constraint(load8_key).unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let cmp_row = env.constraint(cmp_key).unwrap();
    let cmp_imm_row = env.constraint(cmp_imm_key).unwrap();
    let mbool_lt_row = env.constraint(mbool_lt_key).unwrap();
    let mbool_ult_row = env.constraint(mbool_ult_key).unwrap();
    let gpr = wadd_row.operands[0].class;

    let v_base = VirtualRegisterId(0);
    let v_idx = VirtualRegisterId(1);
    let v_fa = VirtualRegisterId(2);
    let v_frame_val = VirtualRegisterId(3);
    let v_scaled = VirtualRegisterId(4);
    let v_addr_off = VirtualRegisterId(5);
    let v_idx_ptr = VirtualRegisterId(6);
    let v_idx_loaded = VirtualRegisterId(7);
    let v_cmp_val = VirtualRegisterId(8);
    let v_acc = VirtualRegisterId(9);
    let v_add_loaded = VirtualRegisterId(10);
    let v_add_res = VirtualRegisterId(11);
    let v_byte_unsigned = VirtualRegisterId(12);
    let v_bool_ult = VirtualRegisterId(13);
    let v_byte_signed = VirtualRegisterId(14);
    let v_bool_slt = VirtualRegisterId(15);
    let v_hazard_loaded = VirtualRegisterId(16);
    let v_live_add_loaded = VirtualRegisterId(17);
    let v_live_add_res = VirtualRegisterId(18);
    let v_bool_live_slt = VirtualRegisterId(19);

    let slot = LocalStorageSlotId::Boundary {
        operation: OperationId::new(1).unwrap(),
    };
    let make_inst = |id: u32,
                     kind: SelectedInstructionKind,
                     row: &register_model::RegisterInstructionConstraint,
                     vregs: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: row.key,
        operands: vregs
            .iter()
            .enumerate()
            .map(|(i, &vr)| op_from(row, i, vr))
            .collect(),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let mut func = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            structural: None,
            local_storage_slots: vec![SelectedLocalStorageSlot {
                id: slot,
                byte_size: 32,
                alignment: 8,
            }],
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: vec![SelectedMemoryAccess {
                instruction: SelectedInstructionId(8),
                origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(1).unwrap()),
                place: PlaceId::new(1).unwrap(),
                byte_offset: 8,
                byte_count: 8,
                role: SelectedMemoryAccessRole::AddressLocal { slot },
            }],
            boundary_settlements: Vec::new(),
            virtual_registers: (0..20)
                .map(|i| VirtualRegister {
                    id: VirtualRegisterId(i),
                    scalar_type: i64_ty(),
                    class: gpr,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(i),
                        operand: 0,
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
                // FrameAddress + Load64 -> Load64Frame, FrameAddress + Store -> Store64
                make_inst(
                    0,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: 8,
                    },
                    fa_row,
                    &[v_fa],
                ),
                make_inst(
                    1,
                    SelectedInstructionKind::Load64 { byte_offset: 8 },
                    load64_row,
                    &[v_fa, v_frame_val],
                ),
                make_inst(
                    2,
                    SelectedInstructionKind::Store {
                        byte_offset: 16,
                        byte_size: 8,
                    },
                    store_row,
                    &[v_fa, v_frame_val],
                ),
                // ShiftLeft(3) + AddressOffset(12) + WrappingAdd + Load64/Store -> LoadIndexed/StoreIndexed
                make_inst(
                    3,
                    SelectedInstructionKind::ShiftLeftI64Immediate { shift: 3 },
                    shl_row,
                    &[v_idx, v_scaled],
                ),
                make_inst(
                    4,
                    SelectedInstructionKind::AddressOffset { byte_offset: 12 },
                    ao_row,
                    &[v_base, v_addr_off],
                ),
                make_inst(
                    5,
                    SelectedInstructionKind::WrappingAddI64,
                    wadd_row,
                    &[v_addr_off, v_scaled, v_idx_ptr],
                ),
                make_inst(
                    6,
                    SelectedInstructionKind::Load64 { byte_offset: 4 },
                    load64_row,
                    &[v_idx_ptr, v_idx_loaded],
                ),
                make_inst(
                    7,
                    SelectedInstructionKind::Store {
                        byte_offset: 20,
                        byte_size: 8,
                    },
                    store_row,
                    &[v_idx_ptr, v_idx_loaded],
                ),
                // Positive: single-use Load64 + CompareI64 -> CompareMemI64
                make_inst(
                    8,
                    SelectedInstructionKind::Load64 { byte_offset: 8 },
                    load64_row,
                    &[v_base, v_cmp_val],
                ),
                make_inst(
                    9,
                    SelectedInstructionKind::CompareI64,
                    cmp_row,
                    &[v_cmp_val, v_acc],
                ),
                // Positive: single-use Load64 + WrappingAddI64 (dead RFLAGS before next Compare) -> AddMemI64
                make_inst(
                    10,
                    SelectedInstructionKind::Load64 { byte_offset: 24 },
                    load64_row,
                    &[v_base, v_add_loaded],
                ),
                make_inst(
                    11,
                    SelectedInstructionKind::WrappingAddI64,
                    wadd_row,
                    &[v_acc, v_add_loaded, v_add_res],
                ),
                // Positive: Load8 + CompareI64Immediate(200) -> CompareMemI64Immediate(byte_size: 1) before u64<
                make_inst(
                    12,
                    SelectedInstructionKind::Load8 { byte_offset: 1 },
                    load8_row,
                    &[v_base, v_byte_unsigned],
                ),
                make_inst(
                    13,
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(200),
                    },
                    cmp_imm_row,
                    &[v_byte_unsigned],
                ),
                make_inst(
                    14,
                    SelectedInstructionKind::MaterializeBooleanU64LessThan,
                    mbool_ult_row,
                    &[v_bool_ult],
                ),
                // Negative 1: Load8 + CompareI64Immediate(200) before signed i64< must NOT fold to byte cmp
                make_inst(
                    15,
                    SelectedInstructionKind::Load8 { byte_offset: 2 },
                    load8_row,
                    &[v_base, v_byte_signed],
                ),
                make_inst(
                    16,
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(200),
                    },
                    cmp_imm_row,
                    &[v_byte_signed],
                ),
                make_inst(
                    17,
                    SelectedInstructionKind::MaterializeBooleanI64LessThan,
                    mbool_lt_row,
                    &[v_bool_slt],
                ),
                // Negative 2: Load64 across an intervening Store must NOT fold into CompareI64
                make_inst(
                    18,
                    SelectedInstructionKind::Load64 { byte_offset: 32 },
                    load64_row,
                    &[v_base, v_hazard_loaded],
                ),
                make_inst(
                    19,
                    SelectedInstructionKind::Store {
                        byte_offset: 0,
                        byte_size: 8,
                    },
                    store_row,
                    &[v_base, v_acc],
                ),
                make_inst(
                    20,
                    SelectedInstructionKind::CompareI64,
                    cmp_row,
                    &[v_hazard_loaded, v_acc],
                ),
                // Negative 3: Load64 + WrappingAddI64 while RFLAGS is live must NOT fold to AddMemI64
                make_inst(
                    21,
                    SelectedInstructionKind::Load64 { byte_offset: 40 },
                    load64_row,
                    &[v_base, v_live_add_loaded],
                ),
                make_inst(
                    22,
                    SelectedInstructionKind::WrappingAddI64,
                    wadd_row,
                    &[v_acc, v_live_add_loaded, v_live_add_res],
                ),
                make_inst(
                    23,
                    SelectedInstructionKind::MaterializeBooleanI64LessThan,
                    mbool_lt_row,
                    &[v_bool_live_slt],
                ),
            ],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(24),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: ret_key,
                    operands: vec![],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        }]
        .into(),
    };

    let multi_def =
        crate::selected_rewrites::vector_promotion::slot_analysis::collect_multi_def_vregs(&func);
    assert!(
        crate::selected_rewrites::vector_promotion::address_mode_fold::fold_load_store_addressing_modes_with_policy(
            &mut func,
            &env,
            &keys,
            gpr,
            |v| multi_def.contains(&v),
            true,
        )
    );
    let mut mem_remap = HashMap::new();
    assert!(
        crate::selected_rewrites::vector_promotion::address_mode_fold::fold_x86_scalar_memory_alu_operands(
            &mut func,
            &env,
            &keys,
            |v| multi_def.contains(&v),
            |load_id, consumer_id| {
                mem_remap.insert(load_id, vec![(true, consumer_id)]);
            },
        )
    );
    crate::selected_rewrites::vector_promotion::cleanup::reconcile_memory_accesses_with(
        &mut func,
        |id| mem_remap.get(&id).map(Vec::as_slice),
        |_| false,
    );

    let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert!(kinds.contains(&SelectedInstructionKind::Load64Frame {
        slot: FrameStorageSlotId::Local(slot),
        byte_offset: 16,
    }));
    assert!(kinds.contains(&SelectedInstructionKind::Store64 {
        slot: FrameStorageSlotId::Local(slot),
        byte_offset: 24,
    }));
    assert!(kinds.contains(&SelectedInstructionKind::LoadIndexed {
        byte_offset: 16,
        byte_size: 8,
        scale: 8,
        signed: false,
    }));
    assert!(kinds.contains(&SelectedInstructionKind::StoreIndexed {
        byte_offset: 32,
        byte_size: 8,
        scale: 8,
    }));
    assert!(kinds.contains(&SelectedInstructionKind::CompareMemI64 {
        byte_offset: 8,
        mem_on_left: true,
    }));
    assert!(kinds.contains(&SelectedInstructionKind::AddMemI64 { byte_offset: 24 }));
    assert!(
        kinds.contains(&SelectedInstructionKind::CompareMemI64Immediate {
            immediate: IntegerValue::Unsigned(200),
            byte_offset: 1,
            byte_size: 1,
        })
    );
    // Negative controls remain unfolded:
    assert!(kinds.contains(&SelectedInstructionKind::Load8 { byte_offset: 2 }));
    assert!(kinds.contains(&SelectedInstructionKind::Load64 { byte_offset: 32 }));
    assert!(kinds.contains(&SelectedInstructionKind::Load64 { byte_offset: 40 }));
    assert!(kinds.contains(&SelectedInstructionKind::CompareI64));
    assert!(kinds.contains(&SelectedInstructionKind::WrappingAddI64));
    // Remapped memory access for instruction 8 -> CompareMemI64 (instruction 9):
    assert_eq!(
        func.memory_accesses[0].instruction,
        SelectedInstructionId(9)
    );
}

#[test]
fn promotes_packed_movemask_and_fuses_single_use_or_chains_while_keeping_multi_use() {
    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let gpr = env.constraint(keys.copy_i64).unwrap().operands[0].class;
        let fa_key = keys.frame_address.unwrap();
        let cmp_key = keys.packed_cmpeq_u8x16.unwrap();
        let mm_key = keys.packed_movemask_u8x16.unwrap();
        let load32_key = keys.load32.unwrap();
        let or_key = keys.subtract_i64;
        let add_key = keys.add_i64;
        let ret_key = keys.return_i64;
        let ret_row = env.constraint(ret_key).unwrap();

        let inst = |id: u32,
                    kind: SelectedInstructionKind,
                    key: register_model::RegisterConstraintKey,
                    vregs: &[u32]| {
            let row = env.constraint(key).unwrap();
            let operands = vregs
                .iter()
                .enumerate()
                .map(|(i, &r)| op_from(row, i, VirtualRegisterId(r)))
                .collect();
            SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint: key,
                operands,
                implicit_uses: row.implicit_uses.clone(),
                implicit_defs: row.implicit_defs.clone(),
                clobbers: row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            }
        };

        let build = |extra_use_of_m1: bool| {
            let slot_eq1 = LocalStorageSlotId::Inlined {
                call_site: 0,
                slot_index: 0,
            };
            let slot_eq2 = LocalStorageSlotId::Inlined {
                call_site: 0,
                slot_index: 1,
            };
            let slot_m1 = LocalStorageSlotId::Inlined {
                call_site: 0,
                slot_index: 2,
            };
            let slot_m2 = LocalStorageSlotId::Inlined {
                call_site: 0,
                slot_index: 3,
            };

            let mut vregs = Vec::new();
            for p_idx in 0..3u32 {
                vregs.push(VirtualRegister {
                    id: VirtualRegisterId(p_idx),
                    scalar_type: i64_ty(),
                    class: gpr,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        parameter_index: p_idx as usize,
                        source_value: ValueId::new(u64::from(p_idx) + 1).unwrap(),
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                });
            }
            for &(vid, iid, op_i) in &[
                (3u32, 0u32, 0u16),
                (4, 1, 0),
                (5, 2, 0),
                (6, 3, 0),
                (7, 6, 2),
                (8, 7, 2),
                (9, 8, 1),
                (10, 9, 1),
                (11, 10, 2),
            ] {
                vregs.push(make_vreg(
                    VirtualRegisterId(vid),
                    gpr,
                    SelectedInstructionId(iid),
                    op_i,
                ));
            }
            let mut insts = vec![
                inst(
                    0,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot_eq1),
                        byte_offset: 0,
                    },
                    fa_key,
                    &[3],
                ),
                inst(
                    1,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot_eq2),
                        byte_offset: 0,
                    },
                    fa_key,
                    &[4],
                ),
                inst(
                    2,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot_m1),
                        byte_offset: 0,
                    },
                    fa_key,
                    &[5],
                ),
                inst(
                    3,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot_m2),
                        byte_offset: 0,
                    },
                    fa_key,
                    &[6],
                ),
                inst(
                    4,
                    SelectedInstructionKind::PackedCmpEqU8x16,
                    cmp_key,
                    &[0, 1, 3],
                ),
                inst(
                    5,
                    SelectedInstructionKind::PackedCmpEqU8x16,
                    cmp_key,
                    &[0, 2, 4],
                ),
                inst(
                    6,
                    SelectedInstructionKind::PackedMovemaskU8x16,
                    mm_key,
                    &[3, 5, 7],
                ),
                inst(
                    7,
                    SelectedInstructionKind::PackedMovemaskU8x16,
                    mm_key,
                    &[4, 6, 8],
                ),
                inst(
                    8,
                    SelectedInstructionKind::Load32 { byte_offset: 0 },
                    load32_key,
                    &[5, 9],
                ),
                inst(
                    9,
                    SelectedInstructionKind::Load32 { byte_offset: 0 },
                    load32_key,
                    &[6, 10],
                ),
                inst(
                    10,
                    SelectedInstructionKind::BitwiseOrI64,
                    or_key,
                    &[9, 10, 11],
                ),
            ];
            let ret_reg = if extra_use_of_m1 {
                vregs.push(make_vreg(
                    VirtualRegisterId(12),
                    gpr,
                    SelectedInstructionId(11),
                    2,
                ));
                insts.push(inst(
                    11,
                    SelectedInstructionKind::WrappingAddI64,
                    add_key,
                    &[11, 9, 12],
                ));
                VirtualRegisterId(12)
            } else {
                VirtualRegisterId(11)
            };

            let mut func = base_function(
                vec![
                    SelectedLocalStorageSlot {
                        id: slot_eq1,
                        byte_size: 16,
                        alignment: 16,
                    },
                    SelectedLocalStorageSlot {
                        id: slot_eq2,
                        byte_size: 16,
                        alignment: 16,
                    },
                    SelectedLocalStorageSlot {
                        id: slot_m1,
                        byte_size: 4,
                        alignment: 4,
                    },
                    SelectedLocalStorageSlot {
                        id: slot_m2,
                        byte_size: 4,
                        alignment: 4,
                    },
                ],
                vregs,
                insts,
                SelectedInstructionId(20),
                ret_key,
            );
            func.blocks[0].terminator = SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(20),
                    kind: SelectedInstructionKind::ReturnScalar,
                    constraint: ret_key,
                    operands: make_test_return_operands(ret_row, ret_reg),
                    implicit_uses: ret_row.implicit_uses.clone(),
                    implicit_defs: ret_row.implicit_defs.clone(),
                    clobbers: ret_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(1).unwrap(),
            };
            validate_selected_program(&env, target, func)
        };

        // Positive: both PackedMovemaskU8x16 promote to register form, reuse the
        // single PackedLoad128 of r0, elide all 4 local slots, and fuse into one
        // PackedBitOrU8x16Reg + one PackedMovemaskU8x16Reg.
        let pos = build(false);
        let pos_kinds: Vec<_> = pos.blocks[0].instructions.iter().map(|i| i.kind).collect();
        let pos_mm = pos_kinds
            .iter()
            .filter(|k| matches!(k, SelectedInstructionKind::PackedMovemaskU8x16Reg))
            .count();
        let pos_or = pos_kinds
            .iter()
            .filter(|k| matches!(k, SelectedInstructionKind::PackedBitOrU8x16Reg))
            .count();
        let pos_loads = pos_kinds
            .iter()
            .filter(|k| matches!(k, SelectedInstructionKind::PackedLoad128 { .. }))
            .count();
        assert_eq!(pos_mm, 1, "expected 1 fused movemask, got {pos_kinds:?}");
        assert_eq!(pos_or, 1, "expected 1 vector OR, got {pos_kinds:?}");
        assert_eq!(
            pos_loads, 3,
            "expected 3 PackedLoad128 (r0 shared + r1 + r2), got {pos_kinds:?}"
        );
        assert!(
            !pos_kinds
                .iter()
                .any(|k| matches!(k, SelectedInstructionKind::PackedMovemaskU8x16)),
            "memory movemask must be promoted: {pos_kinds:?}"
        );

        // Negative twin: when m1 is also used outside the OR, both movemasks stay.
        let neg = build(true);
        let neg_kinds: Vec<_> = neg.blocks[0].instructions.iter().map(|i| i.kind).collect();
        let neg_mm = neg_kinds
            .iter()
            .filter(|k| matches!(k, SelectedInstructionKind::PackedMovemaskU8x16Reg))
            .count();
        assert_eq!(
            neg_mm, 2,
            "multi-use movemask must not fuse away its separate mask: {neg_kinds:?}"
        );
    }
}

#[test]
fn folds_incoming_loads_and_non_foreign_outgoing_slots_while_protecting_incoming_stores_and_foreign_calls()
 {
    for target in [NativeTarget::linux_x64(), NativeTarget::macos_arm64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let fa_key = keys.frame_address.unwrap();
        let ao_key = keys.address_offset.unwrap();
        let load64_key = keys.load64.unwrap();
        let store_key = keys.store.unwrap();
        let ret_key = keys.return_unit;

        let fa_row = env.constraint(fa_key).unwrap();
        let ao_row = env.constraint(ao_key).unwrap();
        let load64_row = env.constraint(load64_key).unwrap();
        let store_row = env.constraint(store_key).unwrap();
        let gpr = fa_row.operands[0].class;

        let v_val = VirtualRegisterId(0);
        let v_in_addr = VirtualRegisterId(1);
        let v_in_loaded = VirtualRegisterId(2);
        let v_out_addr = VirtualRegisterId(3);
        let v_out_off = VirtualRegisterId(4);
        let v_foreign_addr = VirtualRegisterId(5);
        let v_in_store_addr = VirtualRegisterId(6);

        let vreg = |id: VirtualRegisterId, origin: VirtualRegisterOrigin| VirtualRegister {
            id,
            scalar_type: i64_ty(),
            class: gpr,
            origin,
            definition_site: None,
            entry_fixed_view: None,
        };

        let incoming_slot = FrameStorageSlotId::Incoming {
            parameter_index: 8,
            abi_stack_byte_offset: 16,
        };
        let internal_site = semantic_vocabulary::InvocationSite::Operation(
            semantic_vocabulary::OperationId::new(1).unwrap(),
        );
        let foreign_op = semantic_vocabulary::OperationId::new(2).unwrap();
        let foreign_site = semantic_vocabulary::InvocationSite::Operation(foreign_op);

        let internal_out = selected_instructions::OutgoingArgumentSlotId {
            invocation_site: internal_site,
            argument_index: 0,
            role: selected_instructions::OutgoingArgumentSlotRole::Argument,
        };
        let foreign_out = selected_instructions::OutgoingArgumentSlotId {
            invocation_site: foreign_site,
            argument_index: 0,
            role: selected_instructions::OutgoingArgumentSlotRole::Argument,
        };

        let make_inst = |id: u32,
                         kind: SelectedInstructionKind,
                         key: register_model::RegisterConstraintKey,
                         row: &RegisterInstructionConstraint,
                         regs: &[VirtualRegisterId],
                         provenance: SelectedInstructionProvenance| {
            SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint: key,
                operands: regs
                    .iter()
                    .enumerate()
                    .map(|(i, &r)| op_from(row, i, r))
                    .collect(),
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance,
            }
        };

        let foreign_prov = SelectedInstructionProvenance::from_data(
            selected_instructions::SelectedInstructionProvenanceData {
                operations: vec![foreign_op],
                ..Default::default()
            },
        );

        let vregs = vec![
            vreg(
                v_val,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
            ),
            vreg(
                v_in_addr,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(1),
                    operand: 0,
                },
            ),
            vreg(
                v_in_loaded,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(2),
                    operand: 0,
                },
            ),
            vreg(
                v_out_addr,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(3),
                    operand: 0,
                },
            ),
            vreg(
                v_out_off,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(4),
                    operand: 0,
                },
            ),
            vreg(
                v_foreign_addr,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(6),
                    operand: 0,
                },
            ),
            vreg(
                v_in_store_addr,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(8),
                    operand: 0,
                },
            ),
        ];

        let insts = vec![
            // Positive 1: Incoming FrameAddress + Load64 -> Load64Frame(Incoming)
            make_inst(
                1,
                SelectedInstructionKind::FrameAddress {
                    slot: incoming_slot,
                    byte_offset: 0,
                },
                fa_key,
                fa_row,
                &[v_in_addr],
                SelectedInstructionProvenance::default(),
            ),
            make_inst(
                2,
                SelectedInstructionKind::Load64 { byte_offset: 8 },
                load64_key,
                load64_row,
                &[v_in_addr, v_in_loaded],
                SelectedInstructionProvenance::default(),
            ),
            // Positive 2: Non-foreign Outgoing FrameAddress + AddressOffset + Store(8) -> Store64(Outgoing)
            make_inst(
                3,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Outgoing(internal_out),
                    byte_offset: 0,
                },
                fa_key,
                fa_row,
                &[v_out_addr],
                SelectedInstructionProvenance::default(),
            ),
            make_inst(
                4,
                SelectedInstructionKind::AddressOffset { byte_offset: 8 },
                ao_key,
                ao_row,
                &[v_out_addr, v_out_off],
                SelectedInstructionProvenance::default(),
            ),
            make_inst(
                5,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[v_out_off, v_in_loaded],
                SelectedInstructionProvenance::default(),
            ),
            // Negative 1: Foreign-call Outgoing FrameAddress + Store(8) must NOT fold
            make_inst(
                6,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Outgoing(foreign_out),
                    byte_offset: 0,
                },
                fa_key,
                fa_row,
                &[v_foreign_addr],
                foreign_prov.clone(),
            ),
            make_inst(
                7,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[v_foreign_addr, v_val],
                foreign_prov.clone(),
            ),
            // Anchor a NormalizedForeignCall on `foreign_op` so `protected_foreign_ops` guards it.
            SelectedInstruction {
                id: SelectedInstructionId(10),
                kind: SelectedInstructionKind::NormalizedForeignCall {
                    boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                    ordinal: 0,
                },
                constraint: ret_key,
                operands: vec![],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: foreign_prov,
            },
            // Negative 2: Incoming FrameAddress + Store(8) must NEVER fold to Store64(Incoming)
            make_inst(
                8,
                SelectedInstructionKind::FrameAddress {
                    slot: incoming_slot,
                    byte_offset: 0,
                },
                fa_key,
                fa_row,
                &[v_in_store_addr],
                SelectedInstructionProvenance::default(),
            ),
            make_inst(
                9,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                store_key,
                store_row,
                &[v_in_store_addr, v_val],
                SelectedInstructionProvenance::default(),
            ),
        ];

        let mut func = base_function(vec![], vregs, insts, SelectedInstructionId(11), ret_key);
        Arc::make_mut(&mut func.contracts).outgoing_arguments = vec![
            selected_instructions::SelectedOutgoingArgumentSlot {
                id: internal_out,
                byte_size: 16,
                alignment: 8,
                abi_stack_byte_offset: 0,
            },
            selected_instructions::SelectedOutgoingArgumentSlot {
                id: foreign_out,
                byte_size: 16,
                alignment: 8,
                abi_stack_byte_offset: 16,
            },
        ];

        let multi_def =
            crate::selected_rewrites::vector_promotion::slot_analysis::collect_multi_def_vregs(
                &func,
            );
        assert!(
            crate::selected_rewrites::vector_promotion::address_mode_fold::fold_load_store_addressing_modes_with_policy(
                &mut func,
                &env,
                &keys,
                gpr,
                |v| multi_def.contains(&v),
                true,
            ),
            "expected incoming/outgoing folds on {target:?}"
        );

        let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
        assert!(
            kinds.contains(&SelectedInstructionKind::Load64Frame {
                slot: incoming_slot,
                byte_offset: 8,
            }),
            "expected Load64Frame(Incoming) on {target:?}, got {kinds:?}"
        );
        assert!(
            kinds.contains(&SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Outgoing(internal_out),
                byte_offset: 8,
            }),
            "expected Store64(Outgoing(internal_out)) on {target:?}, got {kinds:?}"
        );
        assert!(
            !kinds.iter().any(|k| matches!(
                k,
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Outgoing(out),
                    ..
                } if *out == foreign_out
            )),
            "foreign-call outgoing slot must not fold on {target:?}, got {kinds:?}"
        );
        assert!(
            !kinds.iter().any(|k| matches!(
                k,
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Incoming { .. },
                    ..
                }
            )),
            "incoming slot store must never fold on {target:?}, got {kinds:?}"
        );
    }
}

#[test]
fn arm64_folds_signed_indexed_loads_only_when_all_users_extend_the_loaded_width() {
    use selected_instruction_analyses::machine_effects::machine_semantic_kind;
    use selected_instructions::SelectedInstructionKind as Kind;
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = environment.selected_keys();
    let instruction = |number, kind, registers: &[u32]| {
        let constraint = keys.for_semantic(machine_semantic_kind(kind)).unwrap();
        let row = environment.constraint(constraint).unwrap();
        SelectedInstruction {
            id: SelectedInstructionId(number),
            kind,
            constraint,
            operands: registers
                .iter()
                .enumerate()
                .map(|(index, &register)| op_from(row, index, VirtualRegisterId(register)))
                .collect(),
            implicit_uses: row.implicit_uses.clone(),
            implicit_defs: row.implicit_defs.clone(),
            clobbers: row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        }
    };
    for (load, byte_size, scale, extension) in [
        (Kind::Load8Indexed, 1, 1, Kind::SignExtendI8),
        (Kind::Load16Indexed, 2, 2, Kind::SignExtendI16),
        (Kind::Load32Indexed, 4, 4, Kind::SignExtendI32),
        (
            Kind::LoadIndexed {
                byte_offset: 0,
                byte_size: 4,
                scale: 1,
                signed: false,
            },
            4,
            1,
            Kind::SignExtendI32,
        ),
    ] {
        for second_user in [extension, Kind::CopyI64, Kind::SignExtendI16] {
            let instructions = vec![
                instruction(0, load, &[0, 1, 2]),
                instruction(1, extension, &[2, 3]),
                instruction(2, second_user, &[2, 4]),
            ];
            let class = instructions[0].operands[2].class;
            let mut registers: Vec<_> = (0..2)
                .map(|index| {
                    let mut register =
                        make_vreg(VirtualRegisterId(index), class, SelectedInstructionId(0), 0);
                    register.origin = VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(u64::from(index + 1)).unwrap(),
                        parameter_index: index as usize,
                    };
                    register
                })
                .collect();
            registers.extend([
                make_vreg(VirtualRegisterId(2), class, SelectedInstructionId(0), 2),
                make_vreg(VirtualRegisterId(3), class, SelectedInstructionId(1), 1),
                make_vreg(VirtualRegisterId(4), class, SelectedInstructionId(2), 1),
            ]);
            let mut function = base_function(
                Vec::new(),
                registers,
                instructions,
                SelectedInstructionId(3),
                keys.return_unit,
            );
            let changed = address_mode_fold::fold_load_store_addressing_modes_with_policy(
                &mut function,
                &environment,
                &keys,
                class,
                |_| false,
                true,
            );
            let instructions = &function.blocks[0].instructions;
            assert_eq!(changed, second_user == extension);
            if second_user == extension {
                assert_eq!(
                    instructions[0].kind,
                    Kind::LoadIndexed {
                        byte_offset: 0,
                        byte_size,
                        scale,
                        signed: true
                    }
                );
                assert_eq!(instructions[0].constraint, keys.load_indexed.unwrap());
                assert!(
                    instructions[1..]
                        .iter()
                        .all(|instruction| instruction.kind == Kind::CopyI64)
                );
            } else {
                assert_eq!(instructions[0].kind, load);
                assert_eq!(instructions[1].kind, extension);
                assert_eq!(instructions[2].kind, second_user);
            }
        }
    }
}

#[test]
fn x86_signed_indexed_load_scaled_add_and_redundant_sign_extend_fold() {
    use selected_instructions::MachineSemanticKind;
    use semantic_vocabulary::ObligationId;

    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let shl_row = env
        .constraint(
            keys.for_semantic(MachineSemanticKind::ShiftLeftI64Immediate)
                .unwrap(),
        )
        .unwrap();
    let wadd_row = env.constraint(keys.add_i64).unwrap();
    let ao_row = env.constraint(keys.address_offset.unwrap()).unwrap();
    let load16_row = env.constraint(keys.load16.unwrap()).unwrap();
    let sext16_row = env
        .constraint(
            keys.for_semantic(MachineSemanticKind::SignExtendI16)
                .unwrap(),
        )
        .unwrap();
    let sext32_row = env
        .constraint(
            keys.for_semantic(MachineSemanticKind::SignExtendI32)
                .unwrap(),
        )
        .unwrap();
    let exact_add_row = env.constraint(keys.add_i64_immediate).unwrap();
    let load8_idx_row = env.constraint(keys.load8_indexed.unwrap()).unwrap();
    let gpr = wadd_row.operands[0].class;

    let make_inst = |id: u32,
                     kind: SelectedInstructionKind,
                     row: &register_model::RegisterInstructionConstraint,
                     vregs: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: row.key,
        operands: vregs
            .iter()
            .enumerate()
            .map(|(i, &vr)| op_from(row, i, vr))
            .collect(),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let (
        v_base,
        v_idx,
        v_shl,
        v_ptr,
        v_raw16,
        v_s16,
        v_plus128,
        v_s32,
        v_idx_p1,
        v_b1,
        v_shl2,
        v_lea,
    ) = (
        VirtualRegisterId(0),
        VirtualRegisterId(1),
        VirtualRegisterId(2),
        VirtualRegisterId(3),
        VirtualRegisterId(4),
        VirtualRegisterId(5),
        VirtualRegisterId(6),
        VirtualRegisterId(7),
        VirtualRegisterId(8),
        VirtualRegisterId(9),
        VirtualRegisterId(10),
        VirtualRegisterId(11),
    );

    let mut func = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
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
            virtual_registers: (0..12)
                .map(|i| VirtualRegister {
                    id: VirtualRegisterId(i),
                    scalar_type: i64_ty(),
                    class: gpr,
                    origin: if i < 2 {
                        VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(u64::from(i + 1)).unwrap(),
                            parameter_index: i as usize,
                        }
                    } else {
                        VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(i),
                            operand: 0,
                        }
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                })
                .collect(),
        }),
        entry_block: SelectedBlockId(0),
        blocks:
            vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    // Load16([base + idx*2]) + SignExtendI16 -> LoadIndexed(size=2, scale=2, signed=true) + CopyI64
                    make_inst(
                        0,
                        SelectedInstructionKind::ShiftLeftI64Immediate { shift: 1 },
                        shl_row,
                        &[v_idx, v_shl],
                    ),
                    make_inst(
                        1,
                        SelectedInstructionKind::WrappingAddI64,
                        wadd_row,
                        &[v_base, v_shl, v_ptr],
                    ),
                    make_inst(
                        2,
                        SelectedInstructionKind::Load16 { byte_offset: 0 },
                        load16_row,
                        &[v_ptr, v_raw16],
                    ),
                    make_inst(
                        3,
                        SelectedInstructionKind::SignExtendI16,
                        sext16_row,
                        &[v_raw16, v_s16],
                    ),
                    // AddressOffset(+128) on signed i16 + redundant SignExtendI32 -> CopyI64
                    make_inst(
                        4,
                        SelectedInstructionKind::AddressOffset { byte_offset: 128 },
                        ao_row,
                        &[v_s16, v_plus128],
                    ),
                    make_inst(
                        5,
                        SelectedInstructionKind::SignExtendI32,
                        sext32_row,
                        &[v_plus128, v_s32],
                    ),
                    // ExactAddI64Immediate(idx, 1) + Load8Indexed -> LoadIndexed(disp=1, size=1, scale=1)
                    make_inst(
                        6,
                        SelectedInstructionKind::ExactAddI64Immediate {
                            immediate: IntegerValue::Unsigned(1),
                            obligation: ObligationId::new(1).unwrap(),
                            accepted_fact:
                                optimization_core::AcceptedObligationFactIdentity::from_bytes(
                                    [0u8; 32],
                                ),
                        },
                        exact_add_row,
                        &[v_idx, v_idx_p1],
                    ),
                    make_inst(
                        7,
                        SelectedInstructionKind::Load8Indexed,
                        load8_idx_row,
                        &[v_base, v_idx_p1, v_b1],
                    ),
                    // ShiftLeft(2) + WrappingAddI64 (non-load use) -> AddShiftedLeftI64(2)
                    make_inst(
                        8,
                        SelectedInstructionKind::ShiftLeftI64Immediate { shift: 2 },
                        shl_row,
                        &[v_idx, v_shl2],
                    ),
                    make_inst(
                        9,
                        SelectedInstructionKind::WrappingAddI64,
                        wadd_row,
                        &[v_base, v_shl2, v_lea],
                    ),
                ],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(10),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: Vec::new(),
                        implicit_uses: Vec::new(),
                        implicit_defs: Vec::new(),
                        clobbers: Vec::new(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]
            .into(),
    };

    let multi_def =
        crate::selected_rewrites::vector_promotion::slot_analysis::collect_multi_def_vregs(&func);
    assert!(
        crate::selected_rewrites::vector_promotion::address_mode_fold::fold_load_store_addressing_modes_with_policy(
            &mut func,
            &env,
            &keys,
            gpr,
            |v| multi_def.contains(&v),
            true,
        )
    );
    assert!(
        crate::selected_rewrites::vector_promotion::cleanup::eliminate_redundant_sign_extends(
            &mut func,
            &env,
            &keys,
            |v| multi_def.contains(&v),
        )
    );

    let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert!(
        kinds.contains(&SelectedInstructionKind::LoadIndexed {
            byte_offset: 0,
            byte_size: 2,
            scale: 2,
            signed: true,
        }),
        "expected fused signed 16-bit LoadIndexed, got {kinds:?}"
    );
    assert!(
        kinds.contains(&SelectedInstructionKind::LoadIndexed {
            byte_offset: 1,
            byte_size: 1,
            scale: 1,
            signed: false,
        }),
        "expected ExactAddI64Immediate index offset folded into LoadIndexed(disp=1), got {kinds:?}"
    );
    assert!(
        kinds.contains(&SelectedInstructionKind::AddShiftedLeftI64 { shift: 2 }),
        "expected ShiftLeft(2)+WrappingAddI64 folded to AddShiftedLeftI64(2), got {kinds:?}"
    );
    assert!(
        !kinds.contains(&SelectedInstructionKind::SignExtendI16)
            && !kinds.contains(&SelectedInstructionKind::SignExtendI32),
        "expected both SignExtendI16 and redundant SignExtendI32 rewritten to CopyI64, got {kinds:?}"
    );
}

#[test]
fn fold_constant_branches_prunes_dead_block_and_preserves_op_continuation_work() {
    use selected_instructions::SelectedSuccessor;

    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let mat_row = env.constraint(keys.materialize_i64).unwrap();
    let cmp0_row = env.constraint(keys.compare_i64_zero).unwrap();
    let br_row = env.constraint(keys.conditional_branch).unwrap();
    let gpr = mat_row.operands[0].class;

    let v0 = VirtualRegisterId(0);
    let mut func = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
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
            virtual_registers: vec![VirtualRegister {
                id: v0,
                scalar_type: i64_ty(),
                class: gpr,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(0),
                    operand: 0,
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
                instructions: vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(0),
                        kind: SelectedInstructionKind::MaterializeI64 {
                            value: IntegerValue::Unsigned(0),
                        },
                        constraint: mat_row.key,
                        operands: vec![op_from(mat_row, 0, v0)],
                        implicit_uses: mat_row.implicit_uses.clone(),
                        implicit_defs: mat_row.implicit_defs.clone(),
                        clobbers: mat_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::CompareI64Zero,
                        constraint: cmp0_row.key,
                        operands: vec![op_from(cmp0_row, 0, v0)],
                        implicit_uses: cmp0_row.implicit_uses.clone(),
                        implicit_defs: cmp0_row.implicit_defs.clone(),
                        clobbers: cmp0_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::ConditionalBranchNonZero,
                        constraint: br_row.key,
                        operands: Vec::new(),
                        implicit_uses: br_row.implicit_uses.clone(),
                        implicit_defs: br_row.implicit_defs.clone(),
                        clobbers: br_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    when_nonzero: SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(1).unwrap()),
                        block: SelectedBlockId(2),
                        source_target: BlockId::new(3).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                    when_zero: SelectedSuccessor {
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
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: Vec::new(),
                        implicit_uses: Vec::new(),
                        implicit_defs: Vec::new(),
                        clobbers: Vec::new(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(3).unwrap(),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(4),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: Vec::new(),
                        implicit_uses: Vec::new(),
                        implicit_defs: Vec::new(),
                        clobbers: Vec::new(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(4).unwrap(),
                },
            },
        ]
        .into(),
    };

    let mut func_with_dead_call = func.clone();
    func_with_dead_call.blocks[2]
        .instructions
        .push(SelectedInstruction {
            id: SelectedInstructionId(99),
            kind: SelectedInstructionKind::CallScalar {
                target: selected_instructions::SelectedCallTarget::Machine(
                    MachineId::new(2).unwrap(),
                ),
            },
            constraint: keys.call_scalar[0],
            operands: Vec::new(),
            implicit_uses: Vec::new(),
            implicit_defs: Vec::new(),
            clobbers: Vec::new(),
            provenance: SelectedInstructionProvenance::default(),
        });

    let multi_def =
        crate::selected_rewrites::vector_promotion::slot_analysis::collect_multi_def_vregs(&func);
    assert!(
        crate::selected_rewrites::vector_promotion::cleanup::fold_constant_branches(
            &mut func,
            &env,
            &keys,
            |v| multi_def.contains(&v),
            true,
        )
    );
    assert_eq!(func.blocks.len(), 2, "dead block 2 must be pruned");
    assert!(matches!(
        &func.blocks[0].terminator,
        SelectedTerminator::Jump { successor, .. } if successor.block == SelectedBlockId(1)
    ));
    assert!(
        !func.blocks[0]
            .instructions
            .iter()
            .any(|i| i.kind == SelectedInstructionKind::CompareI64Zero),
        "dead CompareI64Zero must be removed when branch folds to Jump"
    );

    // Under SelectedPackedVectorPromotion (preserve_calls = true), a dead branch
    // whose target contains a call must stay intact so calls_and_entry_unchanged holds.
    assert!(
        !crate::selected_rewrites::vector_promotion::cleanup::fold_constant_branches(
            &mut func_with_dead_call,
            &env,
            &keys,
            |v| multi_def.contains(&v),
            true,
        )
    );
    assert_eq!(
        func_with_dead_call.blocks.len(),
        3,
        "preserve_calls = true must keep dead call block"
    );

    // Under SelectedAcyclicCallInlining (preserve_calls = false), the same dead
    // call branch folds and prunes cleanly.
    assert!(
        crate::selected_rewrites::vector_promotion::cleanup::fold_constant_branches(
            &mut func_with_dead_call,
            &env,
            &keys,
            |v| multi_def.contains(&v),
            false,
        )
    );
    assert_eq!(
        func_with_dead_call.blocks.len(),
        2,
        "preserve_calls = false must prune dead call block"
    );
}

#[test]
fn coalesces_four_32bit_vector_stores_across_extensions_into_packed_store128() {
    use selected_instructions::SelectedCallTarget;

    let build_case = |target: NativeTarget,
                      with_barrier: bool|
     -> (SelectedFunction, ValidatedTargetRegisterEnvironment) {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let fa_key = keys.frame_address.unwrap();
        let xor_key = keys.packed_bit_xor_u64x2.unwrap();
        let load32_key = keys.load32.unwrap();
        let copy_key = keys.copy_i64;
        let ext_key = keys.extend_integer_word;
        let store_key = keys.store.unwrap();
        let call_key = keys.call_scalar[0];
        let ret_key = keys.return_unit;

        let fa_row = env.constraint(fa_key).unwrap();
        let xor_row = env.constraint(xor_key).unwrap();
        let load32_row = env.constraint(load32_key).unwrap();
        let copy_row = env.constraint(copy_key).unwrap();
        let ext_row = env.constraint(ext_key).unwrap();
        let store_row = env.constraint(store_key).unwrap();
        let call_row = env.constraint(call_key).unwrap();
        let gpr = fa_row.operands[0].class;

        let src_a = VirtualRegisterId(0);
        let src_b = VirtualRegisterId(1);
        let dst_ext = VirtualRegisterId(2);
        let p_tmp = VirtualRegisterId(3);
        let tmp_slot = LocalStorageSlotId::Inlined {
            call_site: 0,
            slot_index: 0,
        };

        let mut vregs = vec![
            VirtualRegister {
                id: src_a,
                scalar_type: i64_ty(),
                class: gpr,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: src_b,
                scalar_type: i64_ty(),
                class: gpr,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(2).unwrap(),
                    parameter_index: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: dst_ext,
                scalar_type: i64_ty(),
                class: gpr,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(3).unwrap(),
                    parameter_index: 2,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ];
        // Vregs 4..16: 4 raw Load32, 4 SignExtendI32, 4 ZeroExtendU32, plus 1 call result if barrier.
        let mut scratch_ids = vec![(p_tmp, 0u32)];
        for lane in 0u32..4 {
            scratch_ids.push((VirtualRegisterId(4 + lane), 2 + lane * 4));
            scratch_ids.push((VirtualRegisterId(8 + lane), 3 + lane * 4));
            scratch_ids.push((VirtualRegisterId(12 + lane), 4 + lane * 4));
        }
        if with_barrier {
            scratch_ids.push((VirtualRegisterId(16), 99));
        }
        for (vid, iid) in scratch_ids {
            vregs.push(VirtualRegister {
                id: vid,
                scalar_type: i64_ty(),
                class: gpr,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(iid),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            });
        }

        let mut insts = vec![
            SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(tmp_slot),
                    byte_offset: 0,
                },
                constraint: fa_key,
                operands: vec![op_from(fa_row, 0, p_tmp)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::PackedBitXorU64x2,
                constraint: xor_key,
                operands: vec![
                    op_from(xor_row, 0, src_a),
                    op_from(xor_row, 1, src_b),
                    op_from(xor_row, 2, p_tmp),
                ],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
        ];

        // Emit lane stores out of order (12, 0, 8, 4) with intervening SignExtendI32 + ZeroExtendU32.
        for (step, lane) in [3u32, 0, 2, 1].into_iter().enumerate() {
            let off = lane * 4;
            let raw = VirtualRegisterId(4 + lane);
            let sext = VirtualRegisterId(8 + lane);
            let zext = VirtualRegisterId(12 + lane);
            let base_id = 2 + step as u32 * 4;
            insts.push(SelectedInstruction {
                id: SelectedInstructionId(base_id),
                kind: SelectedInstructionKind::Load32 { byte_offset: off },
                constraint: load32_key,
                operands: vec![op_from(load32_row, 0, p_tmp), op_from(load32_row, 1, raw)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            });
            insts.push(SelectedInstruction {
                id: SelectedInstructionId(base_id + 1),
                kind: SelectedInstructionKind::SignExtendI32,
                constraint: ext_key,
                operands: vec![op_from(ext_row, 0, raw), op_from(ext_row, 1, sext)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            });
            insts.push(SelectedInstruction {
                id: SelectedInstructionId(base_id + 2),
                kind: SelectedInstructionKind::ZeroExtendU32,
                constraint: copy_key,
                operands: vec![op_from(copy_row, 0, sext), op_from(copy_row, 1, zext)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            });
            insts.push(SelectedInstruction {
                id: SelectedInstructionId(base_id + 3),
                kind: SelectedInstructionKind::Store {
                    byte_offset: off,
                    byte_size: 4,
                },
                constraint: store_key,
                operands: vec![op_from(store_row, 0, dst_ext), op_from(store_row, 1, zext)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            });
            if with_barrier && step == 1 {
                insts.push(SelectedInstruction {
                    id: SelectedInstructionId(99),
                    kind: SelectedInstructionKind::CallScalar {
                        target: SelectedCallTarget::Machine(MachineId::new(2).unwrap()),
                    },
                    constraint: call_key,
                    operands: vec![op_from(call_row, 0, VirtualRegisterId(16))],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                });
            }
        }

        let mut func = base_function(
            vec![SelectedLocalStorageSlot {
                id: tmp_slot,
                byte_size: 16,
                alignment: 16,
            }],
            vregs,
            insts,
            SelectedInstructionId(100),
            ret_key,
        );
        promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();
        (func, env)
    };

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let (pos, _) = build_case(target, false);
        let pos_kinds: Vec<_> = pos.blocks[0].instructions.iter().map(|i| i.kind).collect();
        assert!(
            pos_kinds.contains(&SelectedInstructionKind::PackedStore128 { byte_offset: 0 }),
            "expected 4x32 external stores to coalesce into PackedStore128 for {target:?}, got {pos_kinds:?}"
        );
        assert!(
            !pos_kinds.iter().any(|k| matches!(
                k,
                SelectedInstructionKind::PackedStore32 { .. }
                    | SelectedInstructionKind::Store { .. }
                    | SelectedInstructionKind::Load32 { .. }
                    | SelectedInstructionKind::SignExtendI32
                    | SelectedInstructionKind::ZeroExtendU32
            )),
            "expected split 32-bit stores, reloads, and extends eliminated for {target:?}, got {pos_kinds:?}"
        );

        let (neg, _) = build_case(target, true);
        let neg_kinds: Vec<_> = neg.blocks[0].instructions.iter().map(|i| i.kind).collect();
        assert!(
            !neg_kinds.contains(&SelectedInstructionKind::PackedStore128 { byte_offset: 0 }),
            "intervening call barrier must block 4x32 coalescing for {target:?}, got {neg_kinds:?}"
        );
    }
}

#[test]
fn coalesces_eight_16bit_shifted_alu_stores_into_packed_store128() {
    use selected_instructions::{ShiftDirection, ShiftedAluOp};

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let fa_key = keys.frame_address.unwrap();
        let xor_key = keys.packed_bit_xor_u64x2.unwrap();
        let load16_key = keys.load16.unwrap();
        let copy_key = keys.copy_i64;
        let ext_key = keys.extend_integer_word;
        let add_key = keys.add_i64;
        let store_key = keys.store.unwrap();
        let ret_key = keys.return_unit;

        let fa_row = env.constraint(fa_key).unwrap();
        let xor_row = env.constraint(xor_key).unwrap();
        let load16_row = env.constraint(load16_key).unwrap();
        let copy_row = env.constraint(copy_key).unwrap();
        let ext_row = env.constraint(ext_key).unwrap();
        let add_row = env.constraint(add_key).unwrap();
        let store_row = env.constraint(store_key).unwrap();
        let gpr = fa_row.operands[0].class;

        let src_a = VirtualRegisterId(0);
        let src_b = VirtualRegisterId(1);
        let dst_ext = VirtualRegisterId(2);
        let p_tmp = VirtualRegisterId(3);
        let tmp_slot = LocalStorageSlotId::Inlined {
            call_site: 0,
            slot_index: 0,
        };

        let mut vregs = vec![
            VirtualRegister {
                id: src_a,
                scalar_type: i64_ty(),
                class: gpr,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: src_b,
                scalar_type: i64_ty(),
                class: gpr,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(2).unwrap(),
                    parameter_index: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: dst_ext,
                scalar_type: i64_ty(),
                class: gpr,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(3).unwrap(),
                    parameter_index: 2,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: p_tmp,
                scalar_type: i64_ty(),
                class: gpr,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(0),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ];

        let mut next_vid = 4u32;
        let mut alloc_vreg = |iid: u32| -> VirtualRegisterId {
            let vid = VirtualRegisterId(next_vid);
            next_vid += 1;
            vregs.push(VirtualRegister {
                id: vid,
                scalar_type: i64_ty(),
                class: gpr,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(iid),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            });
            vid
        };

        let mut insts = vec![
            SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(tmp_slot),
                    byte_offset: 0,
                },
                constraint: fa_key,
                operands: vec![op_from(fa_row, 0, p_tmp)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::PackedBitXorU64x2,
                constraint: xor_key,
                operands: vec![
                    op_from(xor_row, 0, src_a),
                    op_from(xor_row, 1, src_b),
                    op_from(xor_row, 2, p_tmp),
                ],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
        ];

        let mut next_iid = 2u32;
        for word in 0u32..4 {
            let mut lane_zexts = [VirtualRegisterId(0); 2];
            for (sub, out_zext) in lane_zexts.iter_mut().enumerate() {
                let off = word * 4 + sub as u32 * 2;
                let i_load = next_iid;
                next_iid += 1;
                let raw = alloc_vreg(i_load);
                insts.push(SelectedInstruction {
                    id: SelectedInstructionId(i_load),
                    kind: SelectedInstructionKind::Load16 { byte_offset: off },
                    constraint: load16_key,
                    operands: vec![op_from(load16_row, 0, p_tmp), op_from(load16_row, 1, raw)],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                });

                let i_sext = next_iid;
                next_iid += 1;
                let sext = alloc_vreg(i_sext);
                insts.push(SelectedInstruction {
                    id: SelectedInstructionId(i_sext),
                    kind: SelectedInstructionKind::SignExtendI16,
                    constraint: ext_key,
                    operands: vec![op_from(ext_row, 0, raw), op_from(ext_row, 1, sext)],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                });

                let i_zext = next_iid;
                next_iid += 1;
                let zext = alloc_vreg(i_zext);
                insts.push(SelectedInstruction {
                    id: SelectedInstructionId(i_zext),
                    kind: SelectedInstructionKind::ZeroExtendU16,
                    constraint: copy_key,
                    operands: vec![op_from(copy_row, 0, sext), op_from(copy_row, 1, zext)],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                });
                *out_zext = zext;
            }

            let i_or = next_iid;
            next_iid += 1;
            let packed = alloc_vreg(i_or);
            insts.push(SelectedInstruction {
                id: SelectedInstructionId(i_or),
                kind: SelectedInstructionKind::ShiftedAluI64 {
                    op: ShiftedAluOp::BitwiseOr,
                    shift_kind: ShiftDirection::Left,
                    shift: 16,
                },
                constraint: add_key,
                operands: vec![
                    op_from(add_row, 0, lane_zexts[0]),
                    op_from(add_row, 1, lane_zexts[1]),
                    op_from(add_row, 2, packed),
                ],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            });

            let i_st = next_iid;
            next_iid += 1;
            insts.push(SelectedInstruction {
                id: SelectedInstructionId(i_st),
                kind: SelectedInstructionKind::Store {
                    byte_offset: word * 4,
                    byte_size: 4,
                },
                constraint: store_key,
                operands: vec![
                    op_from(store_row, 0, dst_ext),
                    op_from(store_row, 1, packed),
                ],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            });
        }

        let mut func = base_function(
            vec![SelectedLocalStorageSlot {
                id: tmp_slot,
                byte_size: 16,
                alignment: 16,
            }],
            vregs,
            insts,
            SelectedInstructionId(next_iid),
            ret_key,
        );
        promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

        let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
        assert!(
            kinds.contains(&SelectedInstructionKind::PackedStore128 { byte_offset: 0 }),
            "expected 8x16 ShiftedAluI64 stores to coalesce into PackedStore128 for {target:?}, got {kinds:?}"
        );
        assert!(
            !kinds.iter().any(|k| matches!(
                k,
                SelectedInstructionKind::PackedStore32 { .. }
                    | SelectedInstructionKind::Store { .. }
                    | SelectedInstructionKind::Load16 { .. }
                    | SelectedInstructionKind::SignExtendI16
                    | SelectedInstructionKind::ZeroExtendU16
                    | SelectedInstructionKind::ShiftedAluI64 { .. }
            )),
            "expected split 16-bit loads, extends, shifted ORs, and 32-bit stores eliminated for {target:?}, got {kinds:?}"
        );
    }
}

#[test]
fn signed_narrow_load_promotion_rehomes_result_origin_to_sign_extend() {
    for target in [NativeTarget::linux_x64(), NativeTarget::macos_arm64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let fa_key = keys.frame_address.unwrap();
        let fa_row = env.constraint(fa_key).unwrap();
        let store_key = keys.store.unwrap();
        let store_row = env.constraint(store_key).unwrap();
        let load32_key = keys.load32.unwrap();
        let load32_row = env.constraint(load32_key).unwrap();
        let copy_row = env.constraint(keys.copy_i64).unwrap();
        let ret_key = keys.return_unit;
        let gpr = fa_row.operands[0].class;

        let local_slot = LocalStorageSlotId::Inlined {
            call_site: 1,
            slot_index: 2,
        };
        let p_ext = VirtualRegisterId(0);
        let p_slot = VirtualRegisterId(1);
        let r_raw_val = VirtualRegisterId(2);
        let r_loaded = VirtualRegisterId(3);
        let r_ext = VirtualRegisterId(4);
        let r_dst = VirtualRegisterId(5);

        let i32_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap());
        let vregs = vec![
            VirtualRegister {
                id: p_ext,
                scalar_type: i64_ty(),
                class: gpr,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: p_slot,
                scalar_type: i64_ty(),
                class: gpr,
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(0),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: r_raw_val,
                scalar_type: i64_ty(),
                class: gpr,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(1),
                    source_value: ValueId::new(2).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: r_loaded,
                scalar_type: i32_ty,
                class: gpr,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(3),
                    source_value: ValueId::new(3).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: r_ext,
                scalar_type: i32_ty,
                class: gpr,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(4),
                    source_value: ValueId::new(4).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: r_dst,
                scalar_type: i64_ty(),
                class: gpr,
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(5),
                    source_value: ValueId::new(5).unwrap(),
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ];

        // Store 4 bytes to an inlined local slot, then load 32-bit + SignExtendI32.
        // When `block_promotion` splits a signed narrow load into `Load32(inst.id -> raw)`
        // + `SignExtendI32(ext_inst.id -> dst)`, `dst.origin.instruction` MUST be rehomed
        // to `ext_inst.id` so `runtime_spill` locates `dst`'s actual defining instruction.
        let insts = vec![
            SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(local_slot),
                    byte_offset: 0,
                },
                constraint: fa_key,
                operands: vec![op_from(fa_row, 0, p_slot)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::Load32 { byte_offset: 0 },
                constraint: load32_key,
                operands: vec![
                    op_from(load32_row, 0, p_ext),
                    op_from(load32_row, 1, r_raw_val),
                ],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 4,
                },
                constraint: store_key,
                operands: vec![
                    op_from(store_row, 0, p_slot),
                    op_from(store_row, 1, r_raw_val),
                ],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(3),
                kind: SelectedInstructionKind::Load32 { byte_offset: 0 },
                constraint: load32_key,
                operands: vec![
                    op_from(load32_row, 0, p_slot),
                    op_from(load32_row, 1, r_loaded),
                ],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(4),
                kind: SelectedInstructionKind::SignExtendI32,
                constraint: keys.copy_i64,
                operands: vec![op_from(copy_row, 0, r_loaded), op_from(copy_row, 1, r_ext)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(5),
                kind: SelectedInstructionKind::CopyI64,
                constraint: keys.copy_i64,
                operands: vec![op_from(copy_row, 0, r_ext), op_from(copy_row, 1, r_dst)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(6),
                kind: SelectedInstructionKind::Store {
                    byte_offset: 8,
                    byte_size: 8,
                },
                constraint: store_key,
                operands: vec![op_from(store_row, 0, p_ext), op_from(store_row, 1, r_dst)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
        ];

        let mut func = base_function(
            vec![SelectedLocalStorageSlot {
                id: local_slot,
                byte_size: 16,
                alignment: 8,
            }],
            vregs,
            insts,
            SelectedInstructionId(7),
            ret_key,
        );
        promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

        // Every referenced instruction-defined VirtualRegister must have its
        // `origin.origin_instruction()` actually define that register.
        for vreg in &func.virtual_registers {
            let Some(origin_inst_id) = vreg.origin.origin_instruction() else {
                continue;
            };
            let is_used_or_def = func.blocks.iter().any(|b| {
                b.instructions
                    .iter()
                    .any(|i| i.operands.iter().any(|o| o.virtual_register == vreg.id))
            });
            if !is_used_or_def {
                continue;
            }
            let defines_vreg = func.blocks.iter().any(|b| {
                b.instructions.iter().any(|i| {
                    i.id == origin_inst_id
                        && i.operands
                            .iter()
                            .any(|o| o.virtual_register == vreg.id && o.access.writes())
                })
            });
            assert!(
                defines_vreg,
                "{target:?}: vreg {:?} has origin {:?}, which does not define it",
                vreg.id, vreg.origin
            );
        }
    }
}

#[test]
fn coalesces_quad_external_load16_and_zeros_to_packed_load64_zero_extend() {
    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let load16_key = keys.load16.unwrap();
        let load16_row = env.constraint(load16_key).unwrap();
        let store_key = keys.store.unwrap();
        let store_row = env.constraint(store_key).unwrap();
        let mat_key = keys.materialize_i64;
        let mat_row = env.constraint(mat_key).unwrap();
        let fa_key = keys.frame_address.unwrap();
        let fa_row = env.constraint(fa_key).unwrap();
        let add_key = keys.packed_add_i16x8.unwrap();
        let add_row = env.constraint(add_key).unwrap();
        let ret_key = keys.return_unit;
        let gpr_class = load16_row.operands[0].class;
        let i64_ty = || ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());

        let op_from = |row: &RegisterInstructionConstraint, idx: usize, vreg: VirtualRegisterId| {
            SelectedOperand {
                operand: row.operands[idx].operand,
                virtual_register: vreg,
                access: row.operands[idx].access,
                class: row.operands[idx].class,
                fixed_view: None,
                tied_to: None,
                early_clobber: false,
            }
        };

        let p_src = VirtualRegisterId(0);
        let p_dst = VirtualRegisterId(1);
        let r0 = VirtualRegisterId(2);
        let r1 = VirtualRegisterId(3);
        let r2 = VirtualRegisterId(4);
        let r3 = VirtualRegisterId(5);
        let r_zero = VirtualRegisterId(6);
        let p_slot = VirtualRegisterId(7);
        let local_slot = LocalStorageSlotId::Inlined {
            call_site: 1,
            slot_index: 1,
        };

        let vregs: Vec<VirtualRegister> = (0..8u32)
            .map(|id| VirtualRegister {
                id: VirtualRegisterId(id),
                class: gpr_class,
                scalar_type: i64_ty(),
                origin: if id < 2 {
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
            })
            .collect();

        let mut insts = vec![
            SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::Load16 { byte_offset: 0 },
                constraint: load16_key,
                operands: vec![op_from(load16_row, 0, p_src), op_from(load16_row, 1, r0)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(3),
                kind: SelectedInstructionKind::Load16 { byte_offset: 2 },
                constraint: load16_key,
                operands: vec![op_from(load16_row, 0, p_src), op_from(load16_row, 1, r1)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(4),
                kind: SelectedInstructionKind::Load16 { byte_offset: 4 },
                constraint: load16_key,
                operands: vec![op_from(load16_row, 0, p_src), op_from(load16_row, 1, r2)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(5),
                kind: SelectedInstructionKind::Load16 { byte_offset: 6 },
                constraint: load16_key,
                operands: vec![op_from(load16_row, 0, p_src), op_from(load16_row, 1, r3)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(6),
                kind: SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(0),
                },
                constraint: mat_key,
                operands: vec![op_from(mat_row, 0, r_zero)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(7),
                kind: SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(local_slot),
                    byte_offset: 0,
                },
                constraint: fa_key,
                operands: vec![op_from(fa_row, 0, p_slot)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
        ];
        for (idx, &(off, reg)) in [
            (0u32, r0),
            (2, r1),
            (4, r2),
            (6, r3),
            (8, r_zero),
            (10, r_zero),
            (12, r_zero),
            (14, r_zero),
        ]
        .iter()
        .enumerate()
        {
            insts.push(SelectedInstruction {
                id: SelectedInstructionId(10 + idx as u32),
                kind: SelectedInstructionKind::Store {
                    byte_offset: off,
                    byte_size: 2,
                },
                constraint: store_key,
                operands: vec![op_from(store_row, 0, p_slot), op_from(store_row, 1, reg)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            });
        }
        insts.push(SelectedInstruction {
            id: SelectedInstructionId(20),
            kind: SelectedInstructionKind::PackedAddI16x8,
            constraint: add_key,
            operands: vec![
                op_from(add_row, 0, p_slot),
                op_from(add_row, 1, p_slot),
                op_from(add_row, 2, p_dst),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        });

        let mut func = base_function(
            vec![SelectedLocalStorageSlot {
                id: local_slot,
                byte_size: 16,
                alignment: 8,
            }],
            vregs,
            insts,
            SelectedInstructionId(30),
            ret_key,
        );
        promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

        let kinds: Vec<&SelectedInstructionKind> = func.blocks[0]
            .instructions
            .iter()
            .map(|i| &i.kind)
            .collect();
        assert!(
            kinds.iter().any(|k| matches!(
                k,
                SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset: 0 }
            )),
            "{target:?}: expected 4x Load16 + zeros to coalesce to PackedLoad64ZeroExtend(0), got {kinds:?}"
        );
        assert!(
            !kinds
                .iter()
                .any(|k| matches!(k, SelectedInstructionKind::Load16 { .. })),
            "{target:?}: expected dead Load16s to be eliminated after coalescing, got {kinds:?}"
        );
        assert!(
            !kinds
                .iter()
                .any(|k| matches!(k, SelectedInstructionKind::Store { .. })),
            "{target:?}: expected zero local stack stores after coalescing, got {kinds:?}"
        );
    }
}

#[test]
fn proved_value_ranges_elide_redundant_zero_extends_and_masks_on_both_isas() {
    use operation_evidence::value_ranges::{MachineValueRanges, ValueRange};
    use selected_instructions::SelectedOperand;
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType, ValueId};

    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let u8_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
    let param_val_small = ValueId::new(10).unwrap();
    let param_val_wide = ValueId::new(11).unwrap();
    let param_val_narrow = ValueId::new(12).unwrap();

    let machine_ranges = MachineValueRanges {
        parameters: vec![
            (param_val_small, ValueRange::new(0, 15).unwrap()),
            (param_val_wide, ValueRange::new(0, 300).unwrap()),
            (param_val_narrow, ValueRange::new(0, 15).unwrap()),
        ],
        return_range: None,
    };

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let copy_row = env.constraint(keys.copy_i64).unwrap();
        let gpr = copy_row.operands[0].class;

        let mk_vreg =
            |id: u32, scalar_type: ScalarType, origin: VirtualRegisterOrigin| VirtualRegister {
                id: VirtualRegisterId(id),
                scalar_type,
                class: gpr,
                origin,
                definition_site: None,
                entry_fixed_view: None,
            };
        let mk_unary =
            |inst_id: u32, kind: SelectedInstructionKind, src: u32, dst: u32| SelectedInstruction {
                id: SelectedInstructionId(inst_id),
                kind,
                constraint: keys.copy_i64,
                operands: vec![
                    SelectedOperand {
                        operand: 0,
                        virtual_register: VirtualRegisterId(src),
                        access: RegisterOperandAccess::Use,
                        class: gpr,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                    SelectedOperand {
                        operand: 1,
                        virtual_register: VirtualRegisterId(dst),
                        access: RegisterOperandAccess::Def,
                        class: gpr,
                        fixed_view: None,
                        tied_to: None,
                        early_clobber: false,
                    },
                ],
                implicit_uses: Vec::new(),
                implicit_defs: Vec::new(),
                clobbers: Vec::new(),
                provenance: SelectedInstructionProvenance::default(),
            };

        // v0: u64 in [0, 15] -> ZeroExtendU8, SignExtendI8, And(0xff), AndMask(4) all elided.
        // v1: u64 in [0, 300] -> ZeroExtendU8 & And(0xff) MUST remain; ZeroExtendU16 elided.
        // v2: u8 in [0, 15] -> entry ZeroExtendU8(v2 -> v10) MUST remain (ABI upper bits);
        //                      downstream And(0xf)(v10 -> v11) IS elided.
        let vregs = vec![
            mk_vreg(
                0,
                u64_ty,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: param_val_small,
                    parameter_index: 0,
                },
            ),
            mk_vreg(
                1,
                u64_ty,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: param_val_wide,
                    parameter_index: 1,
                },
            ),
            mk_vreg(
                2,
                u8_ty,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: param_val_narrow,
                    parameter_index: 2,
                },
            ),
            mk_vreg(
                3,
                u64_ty,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(1),
                    operand: 1,
                },
            ),
            mk_vreg(
                4,
                u64_ty,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(2),
                    operand: 1,
                },
            ),
            mk_vreg(
                5,
                u64_ty,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(3),
                    operand: 1,
                },
            ),
            mk_vreg(
                6,
                u64_ty,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(4),
                    operand: 1,
                },
            ),
            mk_vreg(
                7,
                u64_ty,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(5),
                    operand: 1,
                },
            ),
            mk_vreg(
                8,
                u64_ty,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(6),
                    operand: 1,
                },
            ),
            mk_vreg(
                9,
                u64_ty,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(7),
                    operand: 1,
                },
            ),
            mk_vreg(
                10,
                u8_ty,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(8),
                    source_value: param_val_narrow,
                },
            ),
            mk_vreg(
                11,
                u64_ty,
                VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(9),
                    operand: 1,
                },
            ),
        ];

        let insts = vec![
            mk_unary(1, SelectedInstructionKind::ZeroExtendU8, 0, 3),
            mk_unary(2, SelectedInstructionKind::SignExtendI8, 0, 4),
            mk_unary(
                3,
                SelectedInstructionKind::BitwiseAndI64Immediate { mask: 0xff },
                0,
                5,
            ),
            mk_unary(
                4,
                SelectedInstructionKind::BitwiseAndI64Mask { width: 4 },
                0,
                6,
            ),
            mk_unary(5, SelectedInstructionKind::ZeroExtendU8, 1, 7),
            mk_unary(
                6,
                SelectedInstructionKind::BitwiseAndI64Immediate { mask: 0xff },
                1,
                8,
            ),
            mk_unary(7, SelectedInstructionKind::ZeroExtendU16, 1, 9),
            mk_unary(8, SelectedInstructionKind::ZeroExtendU8, 2, 10),
            mk_unary(
                9,
                SelectedInstructionKind::BitwiseAndI64Immediate { mask: 0xf },
                10,
                11,
            ),
        ];

        let mut func = base_function(
            Vec::new(),
            vregs,
            insts,
            SelectedInstructionId(99),
            keys.return_unit,
        );
        let multi_def =
            crate::selected_rewrites::vector_promotion::slot_analysis::collect_multi_def_vregs(
                &func,
            );
        assert!(
            crate::selected_rewrites::vector_promotion::cleanup::eliminate_redundant_extensions(
                &mut func,
                &env,
                &keys,
                |v| multi_def.contains(&v),
                Some(crate::aegraph::EntryRanges::external(&machine_ranges)),
            )
        );

        let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
        // v0 ([0, 15]): all 4 elided to CopyI64
        assert_eq!(kinds[0], SelectedInstructionKind::CopyI64, "{target:?}");
        assert_eq!(kinds[1], SelectedInstructionKind::CopyI64, "{target:?}");
        assert_eq!(kinds[2], SelectedInstructionKind::CopyI64, "{target:?}");
        assert_eq!(kinds[3], SelectedInstructionKind::CopyI64, "{target:?}");
        // v1 ([0, 300]): u8 & 0xff kept; u16 elided
        assert_eq!(
            kinds[4],
            SelectedInstructionKind::ZeroExtendU8,
            "{target:?}"
        );
        assert_eq!(
            kinds[5],
            SelectedInstructionKind::BitwiseAndI64Immediate { mask: 0xff },
            "{target:?}"
        );
        assert_eq!(kinds[6], SelectedInstructionKind::CopyI64, "{target:?}");
        // v2 (narrow u8 ABI entry in [0, 15]): entry normalization kept; downstream & 0xf elided
        assert_eq!(
            kinds[7],
            SelectedInstructionKind::ZeroExtendU8,
            "{target:?}"
        );
        assert_eq!(kinds[8], SelectedInstructionKind::CopyI64, "{target:?}");
    }
}

#[test]
fn known_zero_bits_propagate_through_shifts_clz_bool_and_select_i64() {
    use selected_instructions::{SelectI64Condition, SelectedOperand};
    use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};

    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let copy_row = env.constraint(keys.copy_i64).unwrap();
        let gpr = copy_row.operands[0].class;

        let mk_vreg = |id: u32| VirtualRegister {
            id: VirtualRegisterId(id),
            scalar_type: u64_ty,
            class: gpr,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(id + 1),
                operand: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        let op_use = |idx: u16, r: u32| SelectedOperand {
            operand: idx,
            virtual_register: VirtualRegisterId(r),
            access: RegisterOperandAccess::Use,
            class: gpr,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let op_def = |idx: u16, r: u32| SelectedOperand {
            operand: idx,
            virtual_register: VirtualRegisterId(r),
            access: RegisterOperandAccess::Def,
            class: gpr,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let mk_inst = |id: u32, kind: SelectedInstructionKind, operands: Vec<SelectedOperand>| {
            SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint: keys.copy_i64,
                operands,
                implicit_uses: Vec::new(),
                implicit_defs: Vec::new(),
                clobbers: Vec::new(),
                provenance: SelectedInstructionProvenance::default(),
            }
        };

        // v0 = unknown entry param
        // v1 = v0 >>u 56 (cb=8)
        // v2 = LeadingZerosU64(v0) (cb=7)
        // v3 = SelectI64(v1, v2) (cb=max(8,7)=8)
        // v4 = ZeroExtendU8(v3) -> elided to CopyI64!
        // v5 = MaterializeBooleanEqual() (cb=1)
        // v6 = BitwiseAndI64Immediate(v5, mask=0xff) -> elided to CopyI64!
        let mut vregs: Vec<_> = (0..7).map(mk_vreg).collect();
        vregs[0].origin = VirtualRegisterOrigin::EntryParameter {
            source_value: semantic_vocabulary::ValueId::new(1).unwrap(),
            parameter_index: 0,
        };

        let insts = vec![
            mk_inst(
                1,
                SelectedInstructionKind::ShiftRightU64Immediate { shift: 56 },
                vec![op_use(0, 0), op_def(1, 1)],
            ),
            mk_inst(
                2,
                SelectedInstructionKind::LeadingZerosU64,
                vec![op_use(0, 0), op_def(1, 2)],
            ),
            mk_inst(
                3,
                SelectedInstructionKind::SelectI64 {
                    condition: SelectI64Condition::Equal,
                },
                vec![op_use(0, 1), op_use(1, 2), op_def(2, 3)],
            ),
            mk_inst(
                4,
                SelectedInstructionKind::ZeroExtendU8,
                vec![op_use(0, 3), op_def(1, 4)],
            ),
            mk_inst(
                5,
                SelectedInstructionKind::MaterializeBooleanEqual,
                vec![op_def(0, 5)],
            ),
            mk_inst(
                6,
                SelectedInstructionKind::BitwiseAndI64Immediate { mask: 0xff },
                vec![op_use(0, 5), op_def(1, 6)],
            ),
        ];

        let mut func = base_function(
            Vec::new(),
            vregs,
            insts,
            SelectedInstructionId(99),
            keys.return_unit,
        );
        let multi_def =
            crate::selected_rewrites::vector_promotion::slot_analysis::collect_multi_def_vregs(
                &func,
            );
        assert!(
            crate::selected_rewrites::vector_promotion::cleanup::eliminate_redundant_extensions(
                &mut func,
                &env,
                &keys,
                |v| multi_def.contains(&v),
                None,
            )
        );
        let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
        assert_eq!(kinds[3], SelectedInstructionKind::CopyI64, "{target:?}");
        assert_eq!(kinds[5], SelectedInstructionKind::CopyI64, "{target:?}");
    }
}

#[test]
fn block_promotion_guards_unknown_xor_f32_upper_bits_and_multi_def_vector_ops() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let packed = PackedRegKeys::from_keys(&keys, &env).unwrap();
    let gpr = env.constraint(keys.copy_i64).unwrap().operands[0].class;
    let fpr = env
        .constraint(keys.bits_to_float32.unwrap())
        .unwrap()
        .operands[1]
        .class;
    let vec_cls = env.constraint(packed.store_128).unwrap().operands[1].class;
    let f32_ty = ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary32);
    let slot = LocalStorageSlotId::Structural {
        operation: semantic_vocabulary::OperationId::new(1).unwrap(),
        place: semantic_vocabulary::PlaceId::new(1).unwrap(),
    };
    let make_inst =
        |id: u32, kind: SelectedInstructionKind, key: RegisterConstraintKey, regs: &[u32]| {
            let row = env.constraint(key).unwrap();
            SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint: key,
                operands: cleanup::make_operands(
                    row,
                    &regs
                        .iter()
                        .copied()
                        .map(VirtualRegisterId)
                        .collect::<Vec<_>>(),
                ),
                implicit_uses: row.implicit_uses.clone(),
                implicit_defs: row.implicit_defs.clone(),
                clobbers: row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            }
        };
    let mk_entry = |id: u32, class: RegisterClassId, scalar_type: ScalarType| VirtualRegister {
        id: VirtualRegisterId(id),
        class,
        scalar_type,
        origin: VirtualRegisterOrigin::EntryParameter {
            source_value: ValueId::new(u64::from(id) + 1).unwrap(),
            parameter_index: 0,
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let mk_tmp =
        |id: u32, def_inst: u32, class: RegisterClassId, scalar_type: ScalarType| VirtualRegister {
            id: VirtualRegisterId(id),
            class,
            scalar_type,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(def_inst),
                source_value: ValueId::new(u64::from(id) + 1).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        };

    // 1. `ShiftedAluI64(BitwiseXor)` on two `SignExtendI32` values must NOT treat
    //    `SymByte::Unknown ^ SymByte::Unknown` as `SymByte::Const(0)` and fold a subsequent
    //    8-byte external store to zero.
    {
        let mut func = base_function(
            vec![],
            vec![
                mk_entry(0, gpr, i64_ty()),  // x
                mk_entry(1, gpr, i64_ty()),  // y
                mk_tmp(2, 1, gpr, i64_ty()), // sx
                mk_tmp(3, 2, gpr, i64_ty()), // sy
                mk_tmp(4, 3, gpr, i64_ty()), // sx ^ sy
                mk_tmp(5, 4, gpr, i64_ty()), // hi32 = (sx ^ sy) >> 32
                mk_entry(6, gpr, i64_ty()),  // out_ptr
            ],
            vec![
                make_inst(
                    1,
                    SelectedInstructionKind::SignExtendI32,
                    keys.copy_i64,
                    &[0, 2],
                ),
                make_inst(
                    2,
                    SelectedInstructionKind::SignExtendI32,
                    keys.copy_i64,
                    &[1, 3],
                ),
                make_inst(
                    3,
                    SelectedInstructionKind::ShiftedAluI64 {
                        op: selected_instructions::ShiftedAluOp::BitwiseXor,
                        shift_kind: selected_instructions::ShiftDirection::Left,
                        shift: 0,
                    },
                    keys.add_i64,
                    &[2, 3, 4],
                ),
                make_inst(
                    4,
                    SelectedInstructionKind::ShiftRightU64Immediate { shift: 32 },
                    keys.copy_i64,
                    &[4, 5],
                ),
                make_inst(
                    5,
                    SelectedInstructionKind::Store {
                        byte_offset: 0,
                        byte_size: 8,
                    },
                    keys.store.unwrap(),
                    &[6, 5],
                ),
                make_inst(
                    6,
                    SelectedInstructionKind::Store {
                        byte_offset: 8,
                        byte_size: 8,
                    },
                    keys.store.unwrap(),
                    &[6, 5],
                ),
            ],
            SelectedInstructionId(99),
            keys.return_unit,
        );
        promote_function(
            &mut func,
            &env,
            &keys,
            &packed,
            vec_cls,
            gpr,
            PromotionMode::Explicit(None, None),
        )
        .unwrap();
        // If `Unknown ^ Unknown` wrongly evaluated to `Const(0)`, `v5` would become all-zero and
        // the pair of 8-byte stores would coalesce into `PackedMaterializeZero + PackedStore128`.
        assert!(
            !func.blocks[0]
                .instructions
                .iter()
                .any(|i| matches!(i.kind, SelectedInstructionKind::PackedMaterializeZero)),
            "Unknown ^ Unknown must not fold to zero"
        );
    }

    // 2. `BitsToFloat32` -> `Float32ToBits` must zero upper 32 bits of the symbolic GPR bytes,
    //    NOT preserve the input's upper 32 bits (`0x1234_5678`).
    {
        let mut func = base_function(
            vec![SelectedLocalStorageSlot {
                id: slot,
                byte_size: 8,
                alignment: 8,
            }],
            vec![
                mk_tmp(0, 1, gpr, i64_ty()), // raw 64-bit constant 0x1234_5678_3f80_0000
                mk_tmp(1, 2, fpr, f32_ty),   // f32 bits
                mk_tmp(2, 3, gpr, i64_ty()), // roundtrip bits (must be 0x0000_0000_3f80_0000)
                mk_tmp(3, 4, gpr, i64_ty()), // slot addr
                mk_tmp(4, 6, gpr, i64_ty()), // reloaded 64-bit word
                mk_entry(5, gpr, i64_ty()),  // out ptr
            ],
            vec![
                make_inst(
                    1,
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(0x1234_5678_3f80_0000),
                    },
                    keys.materialize_i64,
                    &[0],
                ),
                make_inst(
                    2,
                    SelectedInstructionKind::BitsToFloat32,
                    keys.bits_to_float32.unwrap(),
                    &[0, 1],
                ),
                make_inst(
                    3,
                    SelectedInstructionKind::Float32ToBits,
                    keys.float32_to_bits.unwrap(),
                    &[1, 2],
                ),
                make_inst(
                    4,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: 0,
                    },
                    keys.frame_address.unwrap(),
                    &[3],
                ),
                make_inst(
                    5,
                    SelectedInstructionKind::Store {
                        byte_offset: 0,
                        byte_size: 8,
                    },
                    keys.store.unwrap(),
                    &[3, 2],
                ),
                make_inst(
                    6,
                    SelectedInstructionKind::Load64 { byte_offset: 0 },
                    keys.load64.unwrap(),
                    &[3, 4],
                ),
                make_inst(
                    7,
                    SelectedInstructionKind::Store {
                        byte_offset: 0,
                        byte_size: 8,
                    },
                    keys.store.unwrap(),
                    &[5, 4],
                ),
            ],
            SelectedInstructionId(99),
            keys.return_unit,
        );
        promote_function(
            &mut func,
            &env,
            &keys,
            &packed,
            vec_cls,
            gpr,
            PromotionMode::Explicit(None, None),
        )
        .unwrap();
        // Forwarding `v4` from `v0` or folding it to `0x1234_5678_3f80_0000` would be unsound;
        // upper 32 bits must be zeroed (`0x0000_0000_3f80_0000`).
        assert!(
            !func.blocks[0].instructions.iter().any(|i| {
                i.id == SelectedInstructionId(6)
                    && ((matches!(i.kind, SelectedInstructionKind::CopyI64)
                        && i.operands[0].virtual_register == VirtualRegisterId(0))
                        || matches!(
                            i.kind,
                            SelectedInstructionKind::MaterializeI64 {
                                value: IntegerValue::Unsigned(0x1234_5678_3f80_0000)
                                    | IntegerValue::Signed(0x1234_5678_3f80_0000),
                            }
                        ))
            }),
            "Float32ToBits must zero upper 32 bits instead of forwarding BitsToFloat32 input"
        );
    }

    // 3. `PackedBitOr` -> `PackedBitSelectI16x8Reg` must NOT fuse when `if_true` is multi-def
    //    (redefined between `PackedBitAnd` and `PackedBitOr`), while its single-def twin DOES fuse.
    let run_bitselect = |redefine_if_true: bool| {
        let mut insts = vec![
            make_inst(
                1,
                SelectedInstructionKind::PackedBitAndU32x4Reg,
                packed.bit_and_u32x4_reg.unwrap(),
                &[0, 1, 3], // mask & if_true -> v3
            ),
            make_inst(
                2,
                SelectedInstructionKind::PackedBitAndNotU32x4Reg,
                packed.bit_andnot_u32x4_reg.unwrap(),
                &[0, 2, 4], // !mask & if_false -> v4
            ),
        ];
        if redefine_if_true {
            insts.push(make_inst(
                3,
                SelectedInstructionKind::PackedCopy128Reg,
                packed.copy_128_reg.unwrap(),
                &[2, 1], // overwrite if_true (v1) before PackedBitOr!
            ));
        }
        insts.push(make_inst(
            4,
            SelectedInstructionKind::PackedBitOrU32x4Reg,
            packed.bit_or_u32x4_reg.unwrap(),
            &[3, 4, 5],
        ));
        insts.push(make_inst(
            5,
            SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
            packed.store_128,
            &[6, 5],
        ));
        let mut func = base_function(
            vec![],
            vec![
                mk_entry(0, vec_cls, packed_vector_scalar_type()), // mask
                mk_entry(1, vec_cls, packed_vector_scalar_type()), // if_true
                mk_entry(2, vec_cls, packed_vector_scalar_type()), // if_false
                mk_tmp(3, 1, vec_cls, packed_vector_scalar_type()),
                mk_tmp(4, 2, vec_cls, packed_vector_scalar_type()),
                mk_tmp(5, 4, vec_cls, packed_vector_scalar_type()),
                mk_entry(6, gpr, i64_ty()),
            ],
            insts,
            SelectedInstructionId(99),
            keys.return_unit,
        );
        promote_function(
            &mut func,
            &env,
            &keys,
            &packed,
            vec_cls,
            gpr,
            PromotionMode::Explicit(None, None),
        )
        .unwrap();
        func.blocks[0]
            .instructions
            .iter()
            .any(|i| matches!(i.kind, SelectedInstructionKind::PackedBitSelectI16x8Reg))
    };
    assert!(
        run_bitselect(false),
        "single-def BitAnd/BitAndNot/BitOr should fuse to BitSelect"
    );
    assert!(
        !run_bitselect(true),
        "multi-def if_true must prevent BitSelect fusion"
    );

    // 4. `PackedStore128` of a multi-def vector register to a local slot must NOT defer or
    //    forward `VecLaneByte` across a later redefinition of that vector register, while its
    //    single-def twin forwards the load to a copy without keeping the local reload.
    let run_vec_store_reload = |redefine_src: bool| {
        let mut insts = vec![
            make_inst(
                1,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                keys.frame_address.unwrap(),
                &[0],
            ),
            make_inst(
                2,
                SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                packed.store_128,
                &[0, 1],
            ),
        ];
        if redefine_src {
            insts.push(make_inst(
                3,
                SelectedInstructionKind::PackedCopy128Reg,
                packed.copy_128_reg.unwrap(),
                &[2, 1], // redefine v1 before reload!
            ));
        }
        insts.push(make_inst(
            4,
            SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
            packed.load_128,
            &[0, 3],
        ));
        insts.push(make_inst(
            5,
            SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
            packed.store_128,
            &[4, 3],
        ));
        if redefine_src {
            insts.push(make_inst(
                6,
                SelectedInstructionKind::PackedStore128 { byte_offset: 16 },
                packed.store_128,
                &[4, 1], // keep redefined v1 live
            ));
        }
        let mut func = base_function(
            vec![SelectedLocalStorageSlot {
                id: slot,
                byte_size: 16,
                alignment: 16,
            }],
            vec![
                mk_tmp(0, 1, gpr, i64_ty()),                        // local slot ptr
                mk_entry(1, vec_cls, packed_vector_scalar_type()),  // stored vec
                mk_entry(2, vec_cls, packed_vector_scalar_type()),  // replacement vec
                mk_tmp(3, 4, vec_cls, packed_vector_scalar_type()), // reloaded vec
                mk_entry(4, gpr, i64_ty()),                         // out ptr
            ],
            insts,
            SelectedInstructionId(99),
            keys.return_unit,
        );
        promote_function(
            &mut func,
            &env,
            &keys,
            &packed,
            vec_cls,
            gpr,
            PromotionMode::Explicit(None, None),
        )
        .unwrap();
        func
    };
    let single_def_func = run_vec_store_reload(false);
    assert!(
        !single_def_func.blocks[0]
            .instructions
            .iter()
            .any(|i| matches!(
                i.kind,
                SelectedInstructionKind::PackedLoad128 { .. }
                    | SelectedInstructionKind::PackedLoad128Frame { .. }
            )),
        "single-def PackedStore128/PackedLoad128 should forward without reloading from the local slot"
    );
    let multi_def_func = run_vec_store_reload(true);
    let multi_insts = &multi_def_func.blocks[0].instructions;
    let store_pos = multi_insts.iter().position(|i| {
        matches!(
            i.kind,
            SelectedInstructionKind::PackedStore128 { .. }
                | SelectedInstructionKind::PackedStore128Frame { .. }
        )
    });
    let redef_pos = multi_insts
        .iter()
        .position(|i| matches!(i.kind, SelectedInstructionKind::PackedCopy128Reg));
    let reload_pos = multi_insts.iter().position(|i| {
        matches!(
            i.kind,
            SelectedInstructionKind::PackedLoad128 { .. }
                | SelectedInstructionKind::PackedLoad128Frame { .. }
        )
    });
    assert!(
        matches!((store_pos, redef_pos), (Some(s), Some(r)) if s < r),
        "multi-def PackedStore128 must stay before its redefinition: {multi_insts:?}"
    );
    assert!(
        matches!((redef_pos, reload_pos), (Some(r), Some(l)) if r < l),
        "reload after multi-def PackedStore128 must remain a load instead of forwarding the redefined vector: {multi_insts:?}"
    );
}

#[test]
fn integer_sums_reserve_a_carry_bit_before_removing_extensions() {
    use SelectedInstructionKind as K;
    for target in [NativeTarget::linux_x64(), NativeTarget::macos_arm64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let gpr = env.constraint(keys.copy_i64).unwrap().operands[0].class;
        let instruction = |id, kind, key, ids: &[u32]| {
            let row = env.constraint(key).unwrap();
            SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint: key,
                operands: ids
                    .iter()
                    .enumerate()
                    .map(|(i, &v)| op_from(row, i, VirtualRegisterId(v)))
                    .collect(),
                implicit_uses: row.implicit_uses.clone(),
                implicit_defs: row.implicit_defs.clone(),
                clobbers: row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            }
        };
        for (lhs, rhs, op, extension, elide) in [
            (32768, 32768, K::WrappingAddI64, K::SignExtendI32, true),
            (63, 63, K::WrappingAddI64, K::SignExtendI8, true),
            (64, 64, K::WrappingAddI64, K::SignExtendI8, false),
            (-64, -64, K::WrappingAddI64, K::SignExtendI8, true),
            (-65, -64, K::WrappingAddI64, K::SignExtendI8, false),
            (127, 127, K::WrappingAddI64, K::ZeroExtendU8, true),
            (128, 128, K::WrappingAddI64, K::ZeroExtendU8, false),
            (0, 1, K::WrappingSubtractI64, K::ZeroExtendU8, false),
            (-64, 63, K::WrappingSubtractI64, K::SignExtendI8, true),
            (64, -64, K::WrappingSubtractI64, K::SignExtendI8, false),
            (
                1,
                i32::MAX as i128,
                K::WrappingAddI64,
                K::SignExtendI32,
                false,
            ),
            (
                i64::MIN as i128,
                1,
                K::WrappingSubtractI64,
                K::SignExtendI32,
                false,
            ),
        ] {
            let key = if op == K::WrappingAddI64 {
                keys.add_i64
            } else {
                keys.subtract_i64
            };
            let literal = |id, n| {
                instruction(
                    id,
                    K::MaterializeI64 {
                        value: IntegerValue::Signed(n),
                    },
                    keys.materialize_i64,
                    &[id],
                )
            };
            let vregs = [0, 0, 2, 1]
                .into_iter()
                .enumerate()
                .map(|(i, pos)| {
                    make_vreg(
                        VirtualRegisterId(i as u32),
                        gpr,
                        SelectedInstructionId(i as u32),
                        pos,
                    )
                })
                .collect();
            let mut f = base_function(
                vec![],
                vregs,
                vec![
                    literal(0, lhs),
                    literal(1, rhs),
                    instruction(2, op, key, &[0, 1, 2]),
                    instruction(3, extension, keys.extend_integer_word, &[2, 3]),
                ],
                SelectedInstructionId(4),
                keys.return_unit,
            );
            cleanup::eliminate_redundant_extensions(&mut f, &env, &keys, |_| false, None);
            assert_eq!(
                f.blocks[0].instructions[3].kind,
                if elide { K::CopyI64 } else { extension },
                "{target:?} {lhs} {op:?} {rhs}"
            );
        }
    }
}

#[test]
fn vec128_promotion_preserves_boundary_settlement_block_indices() {
    use selected_instructions::{
        SelectedBoundarySettlement, SelectedBoundarySettlementPayload, SelectedSuccessor,
        SelectedTerminator,
    };

    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let load128_key = keys.packed_load_128.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let load64_key = keys.load64.unwrap();
    let jump_key = keys.jump;
    let ret_key = keys.return_unit;

    let fa_row = env.constraint(fa_key).unwrap();
    let load128_row = env.constraint(load128_key).unwrap();
    let store128_row = env.constraint(store128_key).unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let gpr = fa_row.operands[0].class;
    let vec_class = load128_row.operands[1].class;

    let slot = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let ext_ptr = VirtualRegisterId(0);
    let p_b0 = VirtualRegisterId(1);
    let v_in = VirtualRegisterId(2);
    let p_b1 = VirtualRegisterId(3);
    let loaded_b1 = VirtualRegisterId(4);
    let u128_ty = ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 128)
            .unwrap(),
    );

    let mut func = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            structural: None,
            local_storage_slots: vec![SelectedLocalStorageSlot {
                id: slot,
                byte_size: 16,
                alignment: 16,
            }],
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: vec![SelectedBoundarySettlement {
                block: SelectedBlockId(1),
                instruction_index: 1,
                settlement: SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                    edge: EdgeId::new(2).unwrap(),
                    execution: target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                        target_vocabulary::CompilerBuiltinExecution::ZeroedRun,
                    ),
                    boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
                    source: ValueId::new(1).unwrap(),
                },
            }],
            virtual_registers: vec![
                VirtualRegister {
                    id: ext_ptr,
                    scalar_type: i64_ty(),
                    class: gpr,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                make_vreg(p_b0, gpr, SelectedInstructionId(0), 0),
                VirtualRegister {
                    id: v_in,
                    scalar_type: u128_ty,
                    class: vec_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(1),
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                make_vreg(p_b1, gpr, SelectedInstructionId(4), 0),
                make_vreg(loaded_b1, gpr, SelectedInstructionId(5), 1),
            ],
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![
            // B0: writes `v_in` to local `slot`, jumps to settled block B1.
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(0),
                        kind: SelectedInstructionKind::FrameAddress {
                            slot: FrameStorageSlotId::Local(slot),
                            byte_offset: 0,
                        },
                        constraint: fa_key,
                        operands: vec![op_from(fa_row, 0, p_b0)],
                        implicit_uses: fa_row.implicit_uses.clone(),
                        implicit_defs: fa_row.implicit_defs.clone(),
                        clobbers: fa_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                        constraint: load128_key,
                        operands: vec![
                            op_from(load128_row, 0, ext_ptr),
                            op_from(load128_row, 1, v_in),
                        ],
                        implicit_uses: load128_row.implicit_uses.clone(),
                        implicit_defs: load128_row.implicit_defs.clone(),
                        clobbers: load128_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                        constraint: store128_key,
                        operands: vec![
                            op_from(store128_row, 0, p_b0),
                            op_from(store128_row, 1, v_in),
                        ],
                        implicit_uses: store128_row.implicit_uses.clone(),
                        implicit_defs: store128_row.implicit_defs.clone(),
                        clobbers: store128_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ],
                terminator: SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::Jump,
                        constraint: jump_key,
                        operands: Vec::new(),
                        implicit_uses: Vec::new(),
                        implicit_defs: Vec::new(),
                        clobbers: Vec::new(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    successor: SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(1).unwrap()),
                        block: SelectedBlockId(1),
                        source_target: BlockId::new(2).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                },
            },
            // B1 (settled at instruction_index 1): reads from local `slot`.
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(4),
                        kind: SelectedInstructionKind::FrameAddress {
                            slot: FrameStorageSlotId::Local(slot),
                            byte_offset: 0,
                        },
                        constraint: fa_key,
                        operands: vec![op_from(fa_row, 0, p_b1)],
                        implicit_uses: fa_row.implicit_uses.clone(),
                        implicit_defs: fa_row.implicit_defs.clone(),
                        clobbers: fa_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(5),
                        kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
                        constraint: load64_key,
                        operands: vec![
                            op_from(load64_row, 0, p_b1),
                            op_from(load64_row, 1, loaded_b1),
                        ],
                        implicit_uses: load64_row.implicit_uses.clone(),
                        implicit_defs: load64_row.implicit_defs.clone(),
                        clobbers: load64_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(6),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: ret_key,
                        operands: Vec::new(),
                        implicit_uses: Vec::new(),
                        implicit_defs: Vec::new(),
                        clobbers: Vec::new(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(2).unwrap(),
                },
            },
        ]
        .into(),
    };

    promote_packed_functions(std::slice::from_mut(&mut func), None, &env).unwrap();

    // B0 must flush its pending PackedStore128 before jumping into settled block B1, and
    // B1's instructions must remain intact at the settlement index.
    let settlement = &func.boundary_settlements[0];
    let settled_block = func
        .blocks
        .iter()
        .find(|b| b.id == settlement.block)
        .expect("settled block must survive");
    assert!(
        (settlement.instruction_index as usize) < settled_block.instructions.len(),
        "settlement index {} must remain in bounds of settled block len {}",
        settlement.instruction_index,
        settled_block.instructions.len()
    );
    assert!(
        matches!(
            settled_block.instructions[settlement.instruction_index as usize].kind,
            SelectedInstructionKind::Load64 { .. } | SelectedInstructionKind::Load64Frame { .. }
        ),
        "Load64 in settled block must stay at settlement index, got {:?}",
        settled_block.instructions[settlement.instruction_index as usize].kind
    );
    assert!(
        func.blocks
            .iter()
            .flat_map(|b| b.instructions.iter())
            .any(|i| matches!(
                i.kind,
                SelectedInstructionKind::PackedStore128 { .. }
                    | SelectedInstructionKind::PackedStore128Frame { .. }
            )),
        "pending PackedStore128 must be flushed to memory before entering settled block"
    );
}

#[test]
fn vec128_promotion_preserves_obligation_bearing_loads_and_deletes_forwarded_encoded_scalar_access()
{
    use selected_instructions::{
        SelectedMemoryAccess, SelectedMemoryAccessOrigin, SelectedMemoryAccessRole,
    };

    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let load128_key = keys.packed_load_128.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let store_key = keys.store.unwrap();
    let load64_key = keys.load64.unwrap();
    let load_enc_key = keys.load_encoded_scalar.unwrap();
    let mat_key = keys.materialize_i64;
    let ret_key = keys.return_unit;

    let fa_row = env.constraint(fa_key).unwrap();
    let load128_row = env.constraint(load128_key).unwrap();
    let store128_row = env.constraint(store128_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let load_enc_row = env.constraint(load_enc_key).unwrap();
    let mat_row = env.constraint(mat_key).unwrap();
    let gpr = fa_row.operands[0].class;
    let vec_class = load128_row.operands[1].class;

    let slot = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let u128_ty = ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 128)
            .unwrap(),
    );

    let ext_ptr = VirtualRegisterId(0);
    let val_in = VirtualRegisterId(1);
    let p_slot = VirtualRegisterId(2);
    let v_in = VirtualRegisterId(3);
    let v_obs = VirtualRegisterId(4);
    let g_obs = VirtualRegisterId(5);
    let codec_v = VirtualRegisterId(6);
    let s0 = VirtualRegisterId(7);
    let s1 = VirtualRegisterId(8);
    let s2 = VirtualRegisterId(9);
    let g_enc = VirtualRegisterId(10);

    let mut func = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            structural: None,
            local_storage_slots: vec![SelectedLocalStorageSlot {
                id: slot,
                byte_size: 16,
                alignment: 16,
            }],
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: vec![
                // Obligation-bearing external PackedLoad128 (inst 3) must NOT be deleted.
                SelectedMemoryAccess {
                    instruction: SelectedInstructionId(3),
                    origin: SelectedMemoryAccessOrigin::Operation(
                        semantic_vocabulary::OperationId::new(10).unwrap(),
                    ),
                    place: semantic_vocabulary::PlaceId::new(1).unwrap(),
                    byte_offset: 0,
                    byte_count: 16,
                    role: SelectedMemoryAccessRole::ReadByteSpan {
                        length: ValueId::new(2).unwrap(),
                        obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
                        accepted_fact:
                            optimization_core::AcceptedObligationFactIdentity::from_bytes([1; 32]),
                    },
                },
                // Obligation-bearing local Load64 (inst 5) must NOT be deleted.
                SelectedMemoryAccess {
                    instruction: SelectedInstructionId(5),
                    origin: SelectedMemoryAccessOrigin::Operation(
                        semantic_vocabulary::OperationId::new(11).unwrap(),
                    ),
                    place: semantic_vocabulary::PlaceId::new(2).unwrap(),
                    byte_offset: 0,
                    byte_count: 8,
                    role: SelectedMemoryAccessRole::ReadByteSpan {
                        length: ValueId::new(2).unwrap(),
                        obligation: semantic_vocabulary::ObligationId::new(2).unwrap(),
                        accepted_fact:
                            optimization_core::AcceptedObligationFactIdentity::from_bytes([2; 32]),
                    },
                },
                // Non-obligation local LoadEncodedScalar (inst 7) forwarded to ZeroExtendU32
                // MUST have its memory access deleted.
                SelectedMemoryAccess {
                    instruction: SelectedInstructionId(7),
                    origin: SelectedMemoryAccessOrigin::Operation(
                        semantic_vocabulary::OperationId::new(12).unwrap(),
                    ),
                    place: semantic_vocabulary::PlaceId::new(3).unwrap(),
                    byte_offset: 0,
                    byte_count: 4,
                    role: SelectedMemoryAccessRole::ReadLocal { slot },
                },
            ],
            boundary_settlements: Vec::new(),
            virtual_registers: vec![
                VirtualRegister {
                    id: ext_ptr,
                    scalar_type: i64_ty(),
                    class: gpr,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: val_in,
                    scalar_type: i64_ty(),
                    class: gpr,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(2).unwrap(),
                        parameter_index: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                make_vreg(p_slot, gpr, SelectedInstructionId(0), 0),
                VirtualRegister {
                    id: v_in,
                    scalar_type: u128_ty,
                    class: vec_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(1),
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: v_obs,
                    scalar_type: u128_ty,
                    class: vec_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(3),
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                make_vreg(g_obs, gpr, SelectedInstructionId(5), 1),
                make_vreg(codec_v, gpr, SelectedInstructionId(6), 0),
                make_vreg(s0, gpr, SelectedInstructionId(7), 2),
                make_vreg(s1, gpr, SelectedInstructionId(7), 3),
                make_vreg(s2, gpr, SelectedInstructionId(7), 4),
                make_vreg(g_enc, gpr, SelectedInstructionId(7), 5),
            ],
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![
                SelectedInstruction {
                    id: SelectedInstructionId(0),
                    kind: SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: 0,
                    },
                    constraint: fa_key,
                    operands: vec![op_from(fa_row, 0, p_slot)],
                    implicit_uses: fa_row.implicit_uses.clone(),
                    implicit_defs: fa_row.implicit_defs.clone(),
                    clobbers: fa_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                    constraint: load128_key,
                    operands: vec![
                        op_from(load128_row, 0, ext_ptr),
                        op_from(load128_row, 1, v_in),
                    ],
                    implicit_uses: load128_row.implicit_uses.clone(),
                    implicit_defs: load128_row.implicit_defs.clone(),
                    clobbers: load128_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                    constraint: store128_key,
                    operands: vec![
                        op_from(store128_row, 0, ext_ptr),
                        op_from(store128_row, 1, v_in),
                    ],
                    implicit_uses: store128_row.implicit_uses.clone(),
                    implicit_defs: store128_row.implicit_defs.clone(),
                    clobbers: store128_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                // Obligation-bearing external PackedLoad128 right after PackedStore128.
                SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                    constraint: load128_key,
                    operands: vec![
                        op_from(load128_row, 0, ext_ptr),
                        op_from(load128_row, 1, v_obs),
                    ],
                    implicit_uses: load128_row.implicit_uses.clone(),
                    implicit_defs: load128_row.implicit_defs.clone(),
                    clobbers: load128_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(4),
                    kind: SelectedInstructionKind::Store {
                        byte_offset: 0,
                        byte_size: 8,
                    },
                    constraint: store_key,
                    operands: vec![op_from(store_row, 0, p_slot), op_from(store_row, 1, val_in)],
                    implicit_uses: store_row.implicit_uses.clone(),
                    implicit_defs: store_row.implicit_defs.clone(),
                    clobbers: store_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                // Obligation-bearing local Load64 right after Store.
                SelectedInstruction {
                    id: SelectedInstructionId(5),
                    kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
                    constraint: load64_key,
                    operands: vec![
                        op_from(load64_row, 0, p_slot),
                        op_from(load64_row, 1, g_obs),
                    ],
                    implicit_uses: load64_row.implicit_uses.clone(),
                    implicit_defs: load64_row.implicit_defs.clone(),
                    clobbers: load64_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(6),
                    kind: SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(4),
                    },
                    constraint: mat_key,
                    operands: vec![op_from(mat_row, 0, codec_v)],
                    implicit_uses: mat_row.implicit_uses.clone(),
                    implicit_defs: mat_row.implicit_defs.clone(),
                    clobbers: mat_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                // Non-obligation local LoadEncodedScalar forwarded to ZeroExtendU32.
                SelectedInstruction {
                    id: SelectedInstructionId(7),
                    kind: SelectedInstructionKind::LoadEncodedScalar,
                    constraint: load_enc_key,
                    operands: vec![
                        op_from(load_enc_row, 0, p_slot),
                        op_from(load_enc_row, 1, codec_v),
                        op_from(load_enc_row, 2, s0),
                        op_from(load_enc_row, 3, s1),
                        op_from(load_enc_row, 4, s2),
                        op_from(load_enc_row, 5, g_enc),
                    ],
                    implicit_uses: load_enc_row.implicit_uses.clone(),
                    implicit_defs: load_enc_row.implicit_defs.clone(),
                    clobbers: load_enc_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                // Keep all results live via external stores.
                SelectedInstruction {
                    id: SelectedInstructionId(8),
                    kind: SelectedInstructionKind::PackedStore128 { byte_offset: 16 },
                    constraint: store128_key,
                    operands: vec![
                        op_from(store128_row, 0, ext_ptr),
                        op_from(store128_row, 1, v_obs),
                    ],
                    implicit_uses: store128_row.implicit_uses.clone(),
                    implicit_defs: store128_row.implicit_defs.clone(),
                    clobbers: store128_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(9),
                    kind: SelectedInstructionKind::Store {
                        byte_offset: 32,
                        byte_size: 8,
                    },
                    constraint: store_key,
                    operands: vec![op_from(store_row, 0, ext_ptr), op_from(store_row, 1, g_obs)],
                    implicit_uses: store_row.implicit_uses.clone(),
                    implicit_defs: store_row.implicit_defs.clone(),
                    clobbers: store_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(10),
                    kind: SelectedInstructionKind::Store {
                        byte_offset: 40,
                        byte_size: 8,
                    },
                    constraint: store_key,
                    operands: vec![op_from(store_row, 0, ext_ptr), op_from(store_row, 1, g_enc)],
                    implicit_uses: store_row.implicit_uses.clone(),
                    implicit_defs: store_row.implicit_defs.clone(),
                    clobbers: store_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
            ],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(11),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: ret_key,
                    operands: Vec::new(),
                    implicit_uses: Vec::new(),
                    implicit_defs: Vec::new(),
                    clobbers: Vec::new(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(1).unwrap(),
            },
        }]
        .into(),
    };

    promote_packed_functions(std::slice::from_mut(&mut func), None, &env).unwrap();

    // Both obligation-bearing ReadByteSpan accesses must survive on actual load instructions.
    let read_byte_span_count = func
        .memory_accesses
        .iter()
        .filter(|a| matches!(a.role, SelectedMemoryAccessRole::ReadByteSpan { .. }))
        .count();
    assert_eq!(
        read_byte_span_count, 2,
        "both obligation-bearing ReadByteSpan loads must be preserved"
    );
    for access in &func.memory_accesses {
        let inst = func
            .blocks
            .iter()
            .flat_map(|b| b.instructions.iter())
            .find(|i| i.id == access.instruction)
            .expect("memory_access must reference a surviving instruction");
        assert!(
            inst.kind.effect().memory != selected_instructions::MemoryEffect::None,
            "memory_access {:?} must not point to non-memory instruction {:?}",
            access.role,
            inst.kind
        );
    }
    assert!(
        !func
            .memory_accesses
            .iter()
            .any(|a| matches!(a.role, SelectedMemoryAccessRole::ReadLocal { .. })),
        "forwarded LoadEncodedScalar memory_access must be deleted"
    );
}

#[test]
fn vec128_promotion_hoists_mid_block_frame_address_before_live_flag_producer() {
    use selected_instructions::{SelectedSuccessor, SelectedTerminator};

    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let load128_key = keys.packed_load_128.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let cmp0_key = keys.compare_i64_zero;
    let load8_key = keys.load8.unwrap();
    let store_key = keys.store.unwrap();
    let br_key = keys.conditional_branch;
    let ret_key = keys.return_unit;

    let fa_row = env.constraint(fa_key).unwrap();
    let load128_row = env.constraint(load128_key).unwrap();
    let store128_row = env.constraint(store128_key).unwrap();
    let cmp0_row = env.constraint(cmp0_key).unwrap();
    let load8_row = env.constraint(load8_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let br_row = env.constraint(br_key).unwrap();
    let gpr = fa_row.operands[0].class;
    let vec_class = load128_row.operands[1].class;
    let flag_units = env
        .physical()
        .model()
        .view_named("condition_flags")
        .unwrap()
        .units
        .clone();

    let slot = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let u128_ty = ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 128)
            .unwrap(),
    );

    let ext_ptr = VirtualRegisterId(0);
    let cond_v = VirtualRegisterId(1);
    let p_slot = VirtualRegisterId(2);
    let v_in = VirtualRegisterId(3);
    let byte_out = VirtualRegisterId(4);

    let mut func = SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            structural: None,
            local_storage_slots: vec![SelectedLocalStorageSlot {
                id: slot,
                byte_size: 16,
                alignment: 16,
            }],
            outgoing_arguments: Vec::new(),
            calls: Vec::new(),
            normalized_foreign_calls: Vec::new(),
            memory_accesses: Vec::new(),
            boundary_settlements: Vec::new(),
            virtual_registers: vec![
                VirtualRegister {
                    id: ext_ptr,
                    scalar_type: i64_ty(),
                    class: gpr,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(1).unwrap(),
                        parameter_index: 0,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                VirtualRegister {
                    id: cond_v,
                    scalar_type: i64_ty(),
                    class: gpr,
                    origin: VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(2).unwrap(),
                        parameter_index: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                make_vreg(p_slot, gpr, SelectedInstructionId(0), 0),
                VirtualRegister {
                    id: v_in,
                    scalar_type: u128_ty,
                    class: vec_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(1),
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                },
                make_vreg(byte_out, gpr, SelectedInstructionId(4), 1),
            ],
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(0),
                        kind: SelectedInstructionKind::FrameAddress {
                            slot: FrameStorageSlotId::Local(slot),
                            byte_offset: 0,
                        },
                        constraint: fa_key,
                        operands: vec![op_from(fa_row, 0, p_slot)],
                        implicit_uses: fa_row.implicit_uses.clone(),
                        implicit_defs: fa_row.implicit_defs.clone(),
                        clobbers: fa_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                        constraint: load128_key,
                        operands: vec![
                            op_from(load128_row, 0, ext_ptr),
                            op_from(load128_row, 1, v_in),
                        ],
                        implicit_uses: load128_row.implicit_uses.clone(),
                        implicit_defs: load128_row.implicit_defs.clone(),
                        clobbers: load128_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    // Deferred pending local vector write.
                    SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                        constraint: store128_key,
                        operands: vec![
                            op_from(store128_row, 0, p_slot),
                            op_from(store128_row, 1, v_in),
                        ],
                        implicit_uses: store128_row.implicit_uses.clone(),
                        implicit_defs: store128_row.implicit_defs.clone(),
                        clobbers: store128_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    // Flag producer live through the Load8 + Store to ConditionalBranchNonZero.
                    SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::CompareI64Zero,
                        constraint: cmp0_key,
                        operands: vec![op_from(cmp0_row, 0, cond_v)],
                        implicit_uses: cmp0_row.implicit_uses.clone(),
                        implicit_defs: cmp0_row.implicit_defs.clone(),
                        clobbers: cmp0_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    // Forces mid-block `flush_pending_overlap` -> `local_addr_vreg` -> `FrameAddress`.
                    SelectedInstruction {
                        id: SelectedInstructionId(4),
                        kind: SelectedInstructionKind::Load8 { byte_offset: 0 },
                        constraint: load8_key,
                        operands: vec![
                            op_from(load8_row, 0, p_slot),
                            op_from(load8_row, 1, byte_out),
                        ],
                        implicit_uses: load8_row.implicit_uses.clone(),
                        implicit_defs: load8_row.implicit_defs.clone(),
                        clobbers: load8_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(5),
                        kind: SelectedInstructionKind::Store {
                            byte_offset: 16,
                            byte_size: 1,
                        },
                        constraint: store_key,
                        operands: vec![
                            op_from(store_row, 0, ext_ptr),
                            op_from(store_row, 1, byte_out),
                        ],
                        implicit_uses: store_row.implicit_uses.clone(),
                        implicit_defs: store_row.implicit_defs.clone(),
                        clobbers: store_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(6),
                        kind: SelectedInstructionKind::ConditionalBranchNonZero,
                        constraint: br_key,
                        operands: Vec::new(),
                        implicit_uses: br_row.implicit_uses.clone(),
                        implicit_defs: br_row.implicit_defs.clone(),
                        clobbers: br_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    when_nonzero: SelectedSuccessor {
                        role: SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(1).unwrap()),
                        block: SelectedBlockId(1),
                        source_target: BlockId::new(2).unwrap(),
                        bindings: Vec::new(),
                        structural_bindings: Vec::new(),
                        structural_case: None,
                        work: Vec::new(),
                    },
                    when_zero: SelectedSuccessor {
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
                instructions: vec![SelectedInstruction {
                    id: SelectedInstructionId(9),
                    kind: SelectedInstructionKind::Store {
                        byte_offset: 24,
                        byte_size: 8,
                    },
                    constraint: store_key,
                    operands: vec![
                        op_from(store_row, 0, ext_ptr),
                        op_from(store_row, 1, cond_v),
                    ],
                    implicit_uses: store_row.implicit_uses.clone(),
                    implicit_defs: store_row.implicit_defs.clone(),
                    clobbers: store_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                }],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(7),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: ret_key,
                        operands: Vec::new(),
                        implicit_uses: Vec::new(),
                        implicit_defs: Vec::new(),
                        clobbers: Vec::new(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(3).unwrap(),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(8),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: ret_key,
                        operands: Vec::new(),
                        implicit_uses: Vec::new(),
                        implicit_defs: Vec::new(),
                        clobbers: Vec::new(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(4).unwrap(),
                },
            },
        ]
        .into(),
    };

    promote_packed_functions(std::slice::from_mut(&mut func), None, &env).unwrap();

    assert!(
        matches!(
            func.blocks[0].terminator,
            SelectedTerminator::ConditionalBranch { .. }
        ),
        "ConditionalBranch must remain live on B0"
    );
    let cmp_pos = func.blocks[0]
        .instructions
        .iter()
        .position(|i| i.kind == SelectedInstructionKind::CompareI64Zero)
        .expect("CompareI64Zero must remain");
    for tail_inst in &func.blocks[0].instructions[(cmp_pos + 1)..] {
        assert!(
            !tail_inst.clobbers.iter().any(|u| flag_units.contains(u))
                && !tail_inst
                    .implicit_defs
                    .iter()
                    .any(|u| flag_units.contains(u)),
            "instruction {:?} emitted after CompareI64Zero clobbers live condition_flags before ConditionalBranch; block insts={:?}; term={:?}",
            tail_inst.kind,
            func.blocks[0]
                .instructions
                .iter()
                .map(|i| &i.kind)
                .collect::<Vec<_>>(),
            selected_instructions::terminator_instruction(&func.blocks[0].terminator).kind,
        );
    }
}

#[test]
fn block_promotion_and_cleanup_preserve_inlined_obligations_and_external_obligation_reads() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let load64_key = keys.load64.unwrap();
    let load128_key = keys.packed_load_128.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let from_pair_key = keys.packed_from_gpr64_pair.unwrap();
    let ret_key = keys.return_unit;

    let fa_row = env.constraint(fa_key).unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let load128_row = env.constraint(load128_key).unwrap();
    let store128_row = env.constraint(store128_key).unwrap();
    let from_pair_row = env.constraint(from_pair_key).unwrap();
    let gpr = fa_row.operands[0].class;
    let vec_class = load128_row.operands[1].class;

    let slot = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let u128_ty = ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 128)
            .unwrap(),
    );
    let callee = MachineId::new(9).unwrap();
    let ob_store = semantic_vocabulary::ObligationId::new(1).unwrap();
    let ob_load = semantic_vocabulary::ObligationId::new(2).unwrap();

    let build = |with_inlined_obligations: bool, with_ext_obligation_read: bool| {
        let ext_in = VirtualRegisterId(0);
        let ext_out = VirtualRegisterId(1);
        let p_local = VirtualRegisterId(2);
        let g_lo = VirtualRegisterId(3);
        let g_hi = VirtualRegisterId(4);
        let v_pair = VirtualRegisterId(5);
        let v_loaded = VirtualRegisterId(6);

        let mut store_prov = SelectedInstructionProvenance::default();
        let mut load_prov = SelectedInstructionProvenance::default();
        if with_inlined_obligations {
            store_prov.push_inlined_obligation(callee, ob_store);
            load_prov.push_inlined_obligation(callee, ob_load);
        }
        let memory_accesses = if with_ext_obligation_read {
            vec![selected_instructions::SelectedMemoryAccess {
                instruction: SelectedInstructionId(2),
                origin: selected_instructions::SelectedMemoryAccessOrigin::Operation(
                    semantic_vocabulary::OperationId::new(1).unwrap(),
                ),
                place: semantic_vocabulary::PlaceId::new(1).unwrap(),
                byte_offset: 0,
                byte_count: 8,
                role: SelectedMemoryAccessRole::ReadByteSpan {
                    length: ValueId::new(2).unwrap(),
                    obligation: semantic_vocabulary::ObligationId::new(3).unwrap(),
                    accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes(
                        [3; 32],
                    ),
                },
            }]
        } else {
            vec![]
        };

        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                structural_block_parameters: Vec::new(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                local_storage_slots: vec![SelectedLocalStorageSlot {
                    id: slot,
                    byte_size: 16,
                    alignment: 16,
                }],
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses,
                boundary_settlements: Vec::new(),
                virtual_registers: vec![
                    VirtualRegister {
                        id: ext_in,
                        scalar_type: i64_ty(),
                        class: gpr,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(1).unwrap(),
                            parameter_index: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: ext_out,
                        scalar_type: i64_ty(),
                        class: gpr,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(2).unwrap(),
                            parameter_index: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    make_vreg(p_local, gpr, SelectedInstructionId(1), 0),
                    make_vreg(g_lo, gpr, SelectedInstructionId(2), 1),
                    make_vreg(g_hi, gpr, SelectedInstructionId(3), 1),
                    VirtualRegister {
                        id: v_pair,
                        scalar_type: u128_ty,
                        class: vec_class,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(4),
                            operand: 2,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: v_loaded,
                        scalar_type: u128_ty,
                        class: vec_class,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(6),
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
                        kind: SelectedInstructionKind::FrameAddress {
                            slot: FrameStorageSlotId::Local(slot),
                            byte_offset: 0,
                        },
                        constraint: fa_key,
                        operands: vec![op_from(fa_row, 0, p_local)],
                        implicit_uses: fa_row.implicit_uses.clone(),
                        implicit_defs: fa_row.implicit_defs.clone(),
                        clobbers: fa_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
                        constraint: load64_key,
                        operands: vec![
                            op_from(load64_row, 0, ext_in),
                            op_from(load64_row, 1, g_lo),
                        ],
                        implicit_uses: load64_row.implicit_uses.clone(),
                        implicit_defs: load64_row.implicit_defs.clone(),
                        clobbers: load64_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::Load64 { byte_offset: 8 },
                        constraint: load64_key,
                        operands: vec![
                            op_from(load64_row, 0, ext_in),
                            op_from(load64_row, 1, g_hi),
                        ],
                        implicit_uses: load64_row.implicit_uses.clone(),
                        implicit_defs: load64_row.implicit_defs.clone(),
                        clobbers: load64_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(4),
                        kind: SelectedInstructionKind::PackedFromGpr64Pair,
                        constraint: from_pair_key,
                        operands: vec![
                            op_from(from_pair_row, 0, g_lo),
                            op_from(from_pair_row, 1, g_hi),
                            op_from(from_pair_row, 2, v_pair),
                        ],
                        implicit_uses: from_pair_row.implicit_uses.clone(),
                        implicit_defs: from_pair_row.implicit_defs.clone(),
                        clobbers: from_pair_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(5),
                        kind: SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                        constraint: store128_key,
                        operands: vec![
                            op_from(store128_row, 0, p_local),
                            op_from(store128_row, 1, v_pair),
                        ],
                        implicit_uses: store128_row.implicit_uses.clone(),
                        implicit_defs: store128_row.implicit_defs.clone(),
                        clobbers: store128_row.clobbers.clone(),
                        provenance: store_prov,
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(6),
                        kind: SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                        constraint: load128_key,
                        operands: vec![
                            op_from(load128_row, 0, p_local),
                            op_from(load128_row, 1, v_loaded),
                        ],
                        implicit_uses: load128_row.implicit_uses.clone(),
                        implicit_defs: load128_row.implicit_defs.clone(),
                        clobbers: load128_row.clobbers.clone(),
                        provenance: load_prov,
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(7),
                        kind: SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                        constraint: store128_key,
                        operands: vec![
                            op_from(store128_row, 0, ext_out),
                            op_from(store128_row, 1, v_loaded),
                        ],
                        implicit_uses: store128_row.implicit_uses.clone(),
                        implicit_defs: store128_row.implicit_defs.clone(),
                        clobbers: store128_row.clobbers.clone(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(10),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: ret_key,
                        operands: Vec::new(),
                        implicit_uses: Vec::new(),
                        implicit_defs: Vec::new(),
                        clobbers: Vec::new(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]
            .into(),
        }
    };

    // Clean twin: folds Load64 pair -> PackedLoad128 and elides local round-trip.
    let mut func_clean = build(false, false);
    promote_packed_functions(std::slice::from_mut(&mut func_clean), None, &env).unwrap();
    assert!(
        func_clean.blocks[0]
            .instructions
            .iter()
            .any(|i| matches!(i.kind, SelectedInstructionKind::PackedLoad128 { .. }))
            && !func_clean.blocks[0]
                .instructions
                .iter()
                .any(|i| i.kind == SelectedInstructionKind::PackedFromGpr64Pair),
        "clean Load64 pair feeding PackedFromGpr64Pair should fold into PackedLoad128"
    );

    // Inlined obligations on local PackedStore128 / PackedLoad128 must NEVER be dropped.
    let mut func_inlined_ob = build(true, false);
    promote_packed_functions(std::slice::from_mut(&mut func_inlined_ob), None, &env).unwrap();
    let all_inlined: Vec<_> = func_inlined_ob
        .blocks
        .iter()
        .flat_map(|b| {
            b.instructions.iter().chain(std::iter::once(
                selected_instructions::terminator_instruction(&b.terminator),
            ))
        })
        .flat_map(|i| i.provenance.inlined_obligations().iter().copied())
        .collect();
    assert!(
        all_inlined.contains(&(callee, ob_store)) && all_inlined.contains(&(callee, ob_load)),
        "inlined obligations on local PackedStore128/PackedLoad128 must survive promotion and cleanup: {all_inlined:?}"
    );

    // External obligation-read Load64 must NOT be folded away into PackedFromGpr64Pair -> PackedLoad128.
    let mut func_ext_ob = build(false, true);
    promote_packed_functions(std::slice::from_mut(&mut func_ext_ob), None, &env).unwrap();
    assert!(
        func_ext_ob.blocks[0]
            .instructions
            .iter()
            .any(|i| i.kind == SelectedInstructionKind::PackedFromGpr64Pair)
            && !func_ext_ob.blocks[0]
                .instructions
                .iter()
                .any(|i| matches!(i.kind, SelectedInstructionKind::PackedLoad128 { .. })),
        "external Load64 marked as obligation-read ReadByteSpan must not fold into PackedLoad128: {:?}",
        func_ext_ob.blocks[0]
            .instructions
            .iter()
            .map(|i| &i.kind)
            .collect::<Vec<_>>()
    );
    assert!(
        func_ext_ob
            .memory_accesses
            .iter()
            .any(|a| matches!(a.role, SelectedMemoryAccessRole::ReadByteSpan { .. })),
        "ReadByteSpan obligation-read memory access must survive"
    );
}

#[test]
fn packed_promotion_refuses_bsl_fusion_when_mask_is_multi_def() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let packed_keys = PackedRegKeys::from_keys(&keys, &env).unwrap();
    let fa_key = keys.frame_address.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let and_key = packed_keys.bit_and_i16x8_reg;
    let andnot_key = packed_keys.bit_andnot_i16x8_reg;
    let copy128_key = packed_keys.copy_128_reg.unwrap();
    let add_mem_key = keys
        .for_semantic(selected_instructions::MachineSemanticKind::PackedAddI16x8)
        .unwrap();
    let ret_key = keys.return_unit;

    let fa_row = env.constraint(fa_key).unwrap();
    let store128_row = env.constraint(store128_key).unwrap();
    let and_row = env.constraint(and_key).unwrap();
    let andnot_row = env.constraint(andnot_key).unwrap();
    let copy128_row = env.constraint(copy128_key).unwrap();
    let add_mem_row = env.constraint(add_mem_key).unwrap();
    let gpr = fa_row.operands[0].class;
    let vec_class = and_row.operands[0].class;
    let u128_ty = ScalarType::Integer(
        semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 128)
            .unwrap(),
    );

    let slot_a = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let slot_b = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 1,
    };

    let build = |redefine_mask: bool| {
        let ext_out = VirtualRegisterId(0);
        let v_mask = VirtualRegisterId(1);
        let v_x = VirtualRegisterId(2);
        let v_y = VirtualRegisterId(3);
        let v_other = VirtualRegisterId(4);
        let p_a = VirtualRegisterId(5);
        let p_b = VirtualRegisterId(6);
        let v_and = VirtualRegisterId(7);
        let v_andnot = VirtualRegisterId(8);

        let mut instructions = vec![
            SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_a),
                    byte_offset: 0,
                },
                constraint: fa_key,
                operands: vec![op_from(fa_row, 0, p_a)],
                implicit_uses: fa_row.implicit_uses.clone(),
                implicit_defs: fa_row.implicit_defs.clone(),
                clobbers: fa_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_b),
                    byte_offset: 0,
                },
                constraint: fa_key,
                operands: vec![op_from(fa_row, 0, p_b)],
                implicit_uses: fa_row.implicit_uses.clone(),
                implicit_defs: fa_row.implicit_defs.clone(),
                clobbers: fa_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(3),
                kind: SelectedInstructionKind::PackedBitAndI16x8Reg,
                constraint: and_key,
                operands: vec![
                    op_from(and_row, 0, v_mask),
                    op_from(and_row, 1, v_x),
                    op_from(and_row, 2, v_and),
                ],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(4),
                kind: SelectedInstructionKind::PackedBitAndNotI16x8Reg,
                constraint: andnot_key,
                operands: vec![
                    op_from(andnot_row, 0, v_mask),
                    op_from(andnot_row, 1, v_y),
                    op_from(andnot_row, 2, v_andnot),
                ],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(5),
                kind: SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                constraint: store128_key,
                operands: vec![
                    op_from(store128_row, 0, p_a),
                    op_from(store128_row, 1, v_and),
                ],
                implicit_uses: store128_row.implicit_uses.clone(),
                implicit_defs: store128_row.implicit_defs.clone(),
                clobbers: store128_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(6),
                kind: SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                constraint: store128_key,
                operands: vec![
                    op_from(store128_row, 0, p_b),
                    op_from(store128_row, 1, v_andnot),
                ],
                implicit_uses: store128_row.implicit_uses.clone(),
                implicit_defs: store128_row.implicit_defs.clone(),
                clobbers: store128_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
        ];
        if redefine_mask {
            // Overwrite `v_mask` before `PackedAddI16x8`: fusing to `bsl(v_mask, v_x, v_y)`
            // would read the overwritten `v_mask` instead of the pre-redefinition mask.
            instructions.push(SelectedInstruction {
                id: SelectedInstructionId(7),
                kind: SelectedInstructionKind::PackedCopy128Reg,
                constraint: copy128_key,
                operands: vec![
                    op_from(copy128_row, 0, v_other),
                    op_from(copy128_row, 1, v_mask),
                ],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            });
        }
        instructions.push(SelectedInstruction {
            id: SelectedInstructionId(8),
            kind: SelectedInstructionKind::PackedAddI16x8,
            constraint: add_mem_key,
            operands: vec![
                op_from(add_mem_row, 0, p_a),
                op_from(add_mem_row, 1, p_b),
                op_from(add_mem_row, 2, ext_out),
            ],
            implicit_uses: add_mem_row.implicit_uses.clone(),
            implicit_defs: add_mem_row.implicit_defs.clone(),
            clobbers: add_mem_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        });

        SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                structural_block_parameters: Vec::new(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                local_storage_slots: vec![
                    SelectedLocalStorageSlot {
                        id: slot_a,
                        byte_size: 16,
                        alignment: 16,
                    },
                    SelectedLocalStorageSlot {
                        id: slot_b,
                        byte_size: 16,
                        alignment: 16,
                    },
                ],
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![
                    VirtualRegister {
                        id: ext_out,
                        scalar_type: i64_ty(),
                        class: gpr,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(1).unwrap(),
                            parameter_index: 0,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: v_mask,
                        scalar_type: u128_ty,
                        class: vec_class,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(2).unwrap(),
                            parameter_index: 1,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: v_x,
                        scalar_type: u128_ty,
                        class: vec_class,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(3).unwrap(),
                            parameter_index: 2,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: v_y,
                        scalar_type: u128_ty,
                        class: vec_class,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(4).unwrap(),
                            parameter_index: 3,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: v_other,
                        scalar_type: u128_ty,
                        class: vec_class,
                        origin: VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(5).unwrap(),
                            parameter_index: 4,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    make_vreg(p_a, gpr, SelectedInstructionId(1), 0),
                    make_vreg(p_b, gpr, SelectedInstructionId(2), 0),
                    VirtualRegister {
                        id: v_and,
                        scalar_type: u128_ty,
                        class: vec_class,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(3),
                            operand: 2,
                        },
                        definition_site: None,
                        entry_fixed_view: None,
                    },
                    VirtualRegister {
                        id: v_andnot,
                        scalar_type: u128_ty,
                        class: vec_class,
                        origin: VirtualRegisterOrigin::InstructionScratch {
                            instruction: SelectedInstructionId(4),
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
                instructions,
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(10),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: ret_key,
                        operands: Vec::new(),
                        implicit_uses: Vec::new(),
                        implicit_defs: Vec::new(),
                        clobbers: Vec::new(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]
            .into(),
        }
    };

    // Single-def mask: fuses cleanly into PackedBitSelectI16x8Reg.
    let mut func_ok = build(false);
    promote_packed_functions(std::slice::from_mut(&mut func_ok), None, &env).unwrap();
    assert!(
        func_ok.blocks[0]
            .instructions
            .iter()
            .any(|i| i.kind == SelectedInstructionKind::PackedBitSelectI16x8Reg),
        "single-def mask should fuse (m & x) + (~m & y) into PackedBitSelectI16x8Reg"
    );

    // Multi-def mask: must NOT fuse into PackedBitSelectI16x8Reg (would read overwritten mask).
    let mut func_multi = build(true);
    promote_packed_functions(std::slice::from_mut(&mut func_multi), None, &env).unwrap();
    assert!(
        !func_multi.blocks[0]
            .instructions
            .iter()
            .any(|i| i.kind == SelectedInstructionKind::PackedBitSelectI16x8Reg),
        "must not fuse (m & x) + (~m & y) into PackedBitSelectI16x8Reg when mask is multi-def"
    );
    assert!(
        func_multi.blocks[0]
            .instructions
            .iter()
            .any(|i| i.kind == SelectedInstructionKind::PackedAddI16x8Reg),
        "multi-def mask fallback must emit PackedAddI16x8Reg using the preserved intermediates"
    );
}
