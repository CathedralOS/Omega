use super::promote_and_simplify;
use register_model::{RegisterInstructionConstraint, RegisterOperandAccess};
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedBlock, SelectedBlockId, SelectedBlockOrigin,
    SelectedFunction, SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
    SelectedInstructionKind, SelectedInstructionProvenance, SelectedLocalStorageSlot,
    SelectedOperand, SelectedTerminator, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
};
use semantic_vocabulary::{
    BlockId, EdgeId, IntegerSign, IntegerType, IntegerValue, MachineId, ScalarType, ValueId,
};
use std::sync::Arc;
use target::NativeTarget;
use target_vocabulary::TerminalPsiProvenance;

fn i64_ty() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap())
}

fn op_from(
    row: &RegisterInstructionConstraint,
    idx: usize,
    vreg: VirtualRegisterId,
) -> SelectedOperand {
    let c = &row.operands[idx];
    SelectedOperand {
        operand: c.operand,
        virtual_register: vreg,
        access: c.access,
        class: c.class,
        fixed_view: c.fixed_view,
        tied_to: c.tied_to,
        early_clobber: c.early_clobber,
    }
}

fn base_function(
    slots: Vec<SelectedLocalStorageSlot>,
    vregs: Vec<VirtualRegister>,
    insts: Vec<SelectedInstruction>,
    term_id: SelectedInstructionId,
    ret_key: register_model::RegisterConstraintKey,
) -> SelectedFunction {
    SelectedFunction {
        contracts: Arc::new(SelectedFunctionContracts {
            structural_block_parameters: Vec::new(),
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: TerminalPsiProvenance {
                operations: vec![],
                edges: vec![],
            },
            structural: None,
            local_storage_slots: slots,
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
            instructions: insts,
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: term_id,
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
    }
}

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
                SelectedInstructionKind::WrappingMultiplyI64
                    | SelectedInstructionKind::ShiftLeftI64Immediate { .. }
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
        .filter(|k| matches!(k, SelectedInstructionKind::PackedLoad128 { byte_offset: 0 }))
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
                SelectedInstructionKind::WrappingMultiplyI64
                    | SelectedInstructionKind::ShiftLeftI64Immediate { .. }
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

fn make_vreg(
    id: VirtualRegisterId,
    class: register_model::RegisterClassId,
    inst_id: SelectedInstructionId,
    operand: u16,
) -> VirtualRegister {
    VirtualRegister {
        id,
        scalar_type: i64_ty(),
        class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: inst_id,
            operand,
        },
        definition_site: None,
        entry_fixed_view: None,
    }
}

fn validate_selected_program(
    env: &register_environment::ValidatedTargetRegisterEnvironment,
    target: NativeTarget,
    func: SelectedFunction,
) -> SelectedFunction {
    let mut plan = (*selected_instructions::test_support::placeholder_plan(1)).clone();
    plan.target = target;
    plan.entry = func.machine;
    plan.functions = vec![func].into();
    let program = selected_instructions::SelectedProgram {
        work_schedule: plan.work_schedule,
        plan: Arc::new(plan),
        optimization_unit: optimization_core::OptimizationUnitIdentity::from_bytes([2; 32]),
    };
    let custody = selected_instructions::StagedOptimizedCustodyCore {
        psi: program.plan.psi,
        target: program.plan.target,
        entry: program.plan.entry,
        selection: optimization_core::OptimizationSelectionIdentity::from_bytes([3; 32]),
        budget_per_pass: optimization_core::OptimizationWorkBudget::new(1, 1, 1, 1, 1).unwrap(),
        optimization_unit: program.optimization_unit,
        work_schedule: program.work_schedule,
        register_environment: env.identity(),
    };
    let selected = optimization_core::OptimizationSelections::new([
        optimization_core::Optimization::SelectedPackedVectorPromotion,
    ])
    .unwrap();
    let run = crate::selected_rewrites::structural_rewrites::run_structural_rewrites(
        &program, custody, env, &selected,
    )
    .unwrap()
    .unwrap();
    crate::selected_rewrites::structural_rewrites::validate_structural_rewrites(&run).unwrap();
    let rewritten = run.output_program(&program);
    let live = selected_instruction_analyses::liveness::analyze_liveness(&rewritten).unwrap();
    selected_instruction_analyses::live_ranges::analyze_live_ranges(&rewritten, &live).unwrap();
    rewritten.plan.functions[0].clone()
}

#[test]
fn promotes_deinterleave3_to_interleave4_rgb_without_stack_round_trip() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let load64_key = keys.load64.unwrap();
    let store64_key = keys.store64.unwrap();
    let store8_key = keys.store.unwrap();
    let d3_key = keys.packed_deinterleave3_u8x16.unwrap();
    let i4_key = keys.packed_interleave4_u8x16.unwrap();

    let fa_row = env.constraint(fa_key).unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let store64_row = env.constraint(store64_key).unwrap();
    let store8_row = env.constraint(store8_key).unwrap();
    let d3_row = env.constraint(d3_key).unwrap();
    let i4_row = env.constraint(i4_key).unwrap();
    let gpr = fa_row.operands[0].class;

    let slot_rgb = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let slot_rgba = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 1,
    };

    let ext_in = VirtualRegisterId(0);
    let ext_out = VirtualRegisterId(1);
    let lp_rgb = VirtualRegisterId(2);
    let lp_rgba = VirtualRegisterId(3);
    let c_ff = VirtualRegisterId(4);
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
        make_vreg(lp_rgb, gpr, SelectedInstructionId(0), 0),
        make_vreg(lp_rgba, gpr, SelectedInstructionId(1), 0),
        make_vreg(c_ff, gpr, SelectedInstructionId(3), 0),
    ];

    let mut insts = vec![
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_rgb),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, lp_rgb)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_rgba),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, lp_rgba)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::PackedDeinterleave3U8x16,
            constraint: d3_key,
            operands: vec![op_from(d3_row, 0, ext_in), op_from(d3_row, 1, lp_rgb)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(3),
            kind: SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(u128::from(u64::MAX)),
            },
            constraint: keys.materialize_i64,
            operands: vec![SelectedOperand {
                operand: 0,
                virtual_register: c_ff,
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
    ];

    let mut next_id = 4u32;
    // Copy 3 x 16B planes (6 x 8B) from slot_rgb -> slot_rgba via Load64 + Store(8).
    for w in 0..6u32 {
        let tmp = VirtualRegisterId(5 + w);
        let load_id = SelectedInstructionId(next_id);
        next_id += 1;
        vregs.push(make_vreg(tmp, gpr, load_id, 1));
        insts.push(SelectedInstruction {
            id: load_id,
            kind: SelectedInstructionKind::Load64 { byte_offset: w * 8 },
            constraint: load64_key,
            operands: vec![op_from(load64_row, 0, lp_rgb), op_from(load64_row, 1, tmp)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        });
        let store_id = SelectedInstructionId(next_id);
        next_id += 1;
        insts.push(SelectedInstruction {
            id: store_id,
            kind: SelectedInstructionKind::Store {
                byte_offset: w * 8,
                byte_size: 8,
            },
            constraint: store8_key,
            operands: vec![op_from(store8_row, 0, lp_rgba), op_from(store8_row, 1, tmp)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        });
    }
    // Alpha channel [48..64] set to 0xFF via Store64.
    for off in [48u32, 56u32] {
        let sid = SelectedInstructionId(next_id);
        next_id += 1;
        insts.push(SelectedInstruction {
            id: sid,
            kind: SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot_rgba),
                byte_offset: off,
            },
            constraint: store64_key,
            operands: vec![op_from(store64_row, 0, c_ff)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        });
    }
    insts.push(SelectedInstruction {
        id: SelectedInstructionId(next_id),
        kind: SelectedInstructionKind::PackedInterleave4U8x16,
        constraint: i4_key,
        operands: vec![op_from(i4_row, 0, lp_rgba), op_from(i4_row, 1, ext_out)],
        implicit_uses: vec![],
        implicit_defs: vec![],
        clobbers: vec![],
        provenance: SelectedInstructionProvenance::default(),
    });
    next_id += 1;

    let func = base_function(
        vec![
            SelectedLocalStorageSlot {
                id: slot_rgb,
                byte_size: 48,
                alignment: 16,
            },
            SelectedLocalStorageSlot {
                id: slot_rgba,
                byte_size: 64,
                alignment: 16,
            },
        ],
        vregs,
        insts,
        SelectedInstructionId(next_id),
        keys.return_i64,
    );
    let out = validate_selected_program(&env, NativeTarget::linux_arm64(), func);
    let kinds: Vec<_> = out.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedDeinterleave3U8x16MemToRegs),
        "kinds={kinds:?}"
    );
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedInterleave4U8x16RegsToMem),
        "kinds={kinds:?}"
    );
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedFromGpr64Pair),
        "kinds={kinds:?}"
    );
    assert!(
        !kinds.iter().any(|k| matches!(
            k,
            SelectedInstructionKind::Load64 { .. }
                | SelectedInstructionKind::Store64 { .. }
                | SelectedInstructionKind::Store { .. }
                | SelectedInstructionKind::PackedLoad128 { .. }
                | SelectedInstructionKind::PackedStore128 { .. }
        )),
        "expected zero stack round-trips, kinds={kinds:?}"
    );
}

#[test]
fn coalesces_promoted_interleave_regs_to_mem_packed_load_store128_staging() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let load128_key = keys.packed_load_128.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let d4_key = keys.packed_deinterleave4_u8x16.unwrap();
    let i4_key = keys.packed_interleave4_u8x16.unwrap();
    let i3_key = keys.packed_interleave3_u8x16.unwrap();

    let fa_row = env.constraint(fa_key).unwrap();
    let load128_row = env.constraint(load128_key).unwrap();
    let store128_row = env.constraint(store128_key).unwrap();
    let d4_row = env.constraint(d4_key).unwrap();
    let i4_row = env.constraint(i4_key).unwrap();
    let i3_row = env.constraint(i3_key).unwrap();
    let gpr = fa_row.operands[0].class;
    let vec128 = load128_row.operands[1].class;

    for (use_interleave4, n_vecs, interleave_kind, interleave_key, interleave_row, expected_kind) in [
        (
            true,
            4u32,
            SelectedInstructionKind::PackedInterleave4U8x16,
            i4_key,
            i4_row,
            SelectedInstructionKind::PackedInterleave4U8x16RegsToMem,
        ),
        (
            false,
            3u32,
            SelectedInstructionKind::PackedInterleave3U8x16,
            i3_key,
            i3_row,
            SelectedInstructionKind::PackedInterleave3U8x16RegsToMem,
        ),
    ] {
        let slot_planar = LocalStorageSlotId::Inlined {
            call_site: 1,
            slot_index: 0,
        };
        let slot_tmp = LocalStorageSlotId::Inlined {
            call_site: 1,
            slot_index: 1,
        };
        let ext_in = VirtualRegisterId(0);
        let ext_out = VirtualRegisterId(1);
        let lp_planar = VirtualRegisterId(2);
        let lp_tmp = VirtualRegisterId(3);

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
            make_vreg(lp_planar, gpr, SelectedInstructionId(0), 0),
            make_vreg(lp_tmp, gpr, SelectedInstructionId(1), 0),
        ];

        let mut insts = vec![
            SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_planar),
                    byte_offset: 0,
                },
                constraint: fa_key,
                operands: vec![op_from(fa_row, 0, lp_planar)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(1),
                kind: SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_tmp),
                    byte_offset: 0,
                },
                constraint: fa_key,
                operands: vec![op_from(fa_row, 0, lp_tmp)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::PackedDeinterleave4U8x16,
                constraint: d4_key,
                operands: vec![op_from(d4_row, 0, ext_in), op_from(d4_row, 1, lp_planar)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(3),
                kind: interleave_kind,
                constraint: interleave_key,
                operands: vec![
                    op_from(interleave_row, 0, lp_planar),
                    op_from(interleave_row, 1, lp_tmp),
                ],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
        ];

        let mut next_id = 4u32;
        for chunk in 0..n_vecs {
            let vreg = VirtualRegisterId(4 + chunk);
            let load_id = SelectedInstructionId(next_id);
            next_id += 1;
            vregs.push(make_vreg(vreg, vec128, load_id, 1));
            insts.push(SelectedInstruction {
                id: load_id,
                kind: SelectedInstructionKind::PackedLoad128 {
                    byte_offset: chunk * 16,
                },
                constraint: load128_key,
                operands: vec![
                    op_from(load128_row, 0, lp_tmp),
                    op_from(load128_row, 1, vreg),
                ],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            });
            let store_id = SelectedInstructionId(next_id);
            next_id += 1;
            insts.push(SelectedInstruction {
                id: store_id,
                kind: SelectedInstructionKind::PackedStore128 {
                    byte_offset: chunk * 16,
                },
                constraint: store128_key,
                operands: vec![
                    op_from(store128_row, 0, ext_out),
                    op_from(store128_row, 1, vreg),
                ],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            });
        }

        let func = base_function(
            vec![
                SelectedLocalStorageSlot {
                    id: slot_planar,
                    byte_size: 64,
                    alignment: 16,
                },
                SelectedLocalStorageSlot {
                    id: slot_tmp,
                    byte_size: n_vecs * 16,
                    alignment: 16,
                },
            ],
            vregs,
            insts,
            SelectedInstructionId(next_id),
            keys.return_i64,
        );
        let out = validate_selected_program(&env, NativeTarget::linux_arm64(), func);
        let block = &out.blocks[0];
        let kinds: Vec<_> = block.instructions.iter().map(|i| i.kind).collect();
        let st_inst = block
            .instructions
            .iter()
            .find(|i| i.kind == expected_kind)
            .unwrap_or_else(|| {
                panic!("expected {expected_kind:?} (use_interleave4={use_interleave4}), kinds={kinds:?}")
            });
        assert_eq!(
            st_inst.operands[0].virtual_register, ext_out,
            "expected direct write to ext_out without stack temp"
        );
        assert!(
            !kinds.iter().any(|k| matches!(
                k,
                SelectedInstructionKind::PackedLoad128 { .. }
                    | SelectedInstructionKind::PackedStore128 { .. }
            )),
            "expected zero PackedLoad128/PackedStore128 staging copies, kinds={kinds:?}"
        );
    }
}

#[test]
fn promotes_deinterleave4_to_interleave3_rgba_without_stack_round_trip() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let load64_key = keys.load64.unwrap();
    let store8_key = keys.store.unwrap();
    let d4_key = keys.packed_deinterleave4_u8x16.unwrap();
    let i3_key = keys.packed_interleave3_u8x16.unwrap();

    let fa_row = env.constraint(fa_key).unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let store8_row = env.constraint(store8_key).unwrap();
    let d4_row = env.constraint(d4_key).unwrap();
    let i3_row = env.constraint(i3_key).unwrap();
    let gpr = fa_row.operands[0].class;

    let slot_rgba = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let slot_rgb = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 1,
    };
    let ext_in = VirtualRegisterId(0);
    let ext_out = VirtualRegisterId(1);
    let lp_rgba = VirtualRegisterId(2);
    let lp_rgb = VirtualRegisterId(3);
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
        make_vreg(lp_rgba, gpr, SelectedInstructionId(0), 0),
        make_vreg(lp_rgb, gpr, SelectedInstructionId(1), 0),
    ];
    let mut insts = vec![
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_rgba),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, lp_rgba)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_rgb),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, lp_rgb)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::PackedDeinterleave4U8x16,
            constraint: d4_key,
            operands: vec![op_from(d4_row, 0, ext_in), op_from(d4_row, 1, lp_rgba)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
    ];
    let mut next_id = 3u32;
    for w in 0..6u32 {
        let tmp = VirtualRegisterId(4 + w);
        let load_id = SelectedInstructionId(next_id);
        next_id += 1;
        vregs.push(make_vreg(tmp, gpr, load_id, 1));
        insts.push(SelectedInstruction {
            id: load_id,
            kind: SelectedInstructionKind::Load64 { byte_offset: w * 8 },
            constraint: load64_key,
            operands: vec![op_from(load64_row, 0, lp_rgba), op_from(load64_row, 1, tmp)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        });
        let store_id = SelectedInstructionId(next_id);
        next_id += 1;
        insts.push(SelectedInstruction {
            id: store_id,
            kind: SelectedInstructionKind::Store {
                byte_offset: w * 8,
                byte_size: 8,
            },
            constraint: store8_key,
            operands: vec![op_from(store8_row, 0, lp_rgb), op_from(store8_row, 1, tmp)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        });
    }
    insts.push(SelectedInstruction {
        id: SelectedInstructionId(next_id),
        kind: SelectedInstructionKind::PackedInterleave3U8x16,
        constraint: i3_key,
        operands: vec![op_from(i3_row, 0, lp_rgb), op_from(i3_row, 1, ext_out)],
        implicit_uses: vec![],
        implicit_defs: vec![],
        clobbers: vec![],
        provenance: SelectedInstructionProvenance::default(),
    });
    next_id += 1;

    let func = base_function(
        vec![
            SelectedLocalStorageSlot {
                id: slot_rgba,
                byte_size: 64,
                alignment: 16,
            },
            SelectedLocalStorageSlot {
                id: slot_rgb,
                byte_size: 48,
                alignment: 16,
            },
        ],
        vregs,
        insts,
        SelectedInstructionId(next_id),
        keys.return_i64,
    );
    let out = validate_selected_program(&env, NativeTarget::linux_arm64(), func);
    let kinds: Vec<_> = out.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedDeinterleave4U8x16MemToRegs),
        "kinds={kinds:?}"
    );
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedInterleave3U8x16RegsToMem),
        "kinds={kinds:?}"
    );
    assert!(
        !kinds.iter().any(|k| matches!(
            k,
            SelectedInstructionKind::Load64 { .. }
                | SelectedInstructionKind::Store { .. }
                | SelectedInstructionKind::PackedLoad128 { .. }
                | SelectedInstructionKind::PackedStore128 { .. }
        )),
        "expected zero stack round-trips, kinds={kinds:?}"
    );
}

#[test]
fn promotes_interleave4_u8x8_and_concat_u8x8_without_stack_round_trip() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let load64_key = keys.load64.unwrap();
    let store64_key = keys.store64.unwrap();
    let store_key = keys.store.unwrap();
    let concat_key = keys.packed_concat_u8x8.unwrap();
    let i4_u8x8_key = keys.packed_interleave4_u8x8.unwrap();

    let fa_row = env.constraint(fa_key).unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let store64_row = env.constraint(store64_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let concat_row = env.constraint(concat_key).unwrap();
    let i4_row = env.constraint(i4_u8x8_key).unwrap();
    let gpr = fa_row.operands[0].class;

    let slot_pair = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let slot_a = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 1,
    };
    let slot_b = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 2,
    };
    let slot_cat = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 3,
    };

    let ext_in = VirtualRegisterId(0);
    let ext_out0 = VirtualRegisterId(1);
    let ext_out1 = VirtualRegisterId(2);
    let lp_pair = VirtualRegisterId(3);
    let lp_a = VirtualRegisterId(4);
    let lp_b = VirtualRegisterId(5);
    let lp_cat = VirtualRegisterId(6);
    let c_zero = VirtualRegisterId(7);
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
            id: ext_out0,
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
            id: ext_out1,
            scalar_type: i64_ty(),
            class: gpr,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(3).unwrap(),
                parameter_index: 2,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        make_vreg(lp_pair, gpr, SelectedInstructionId(0), 0),
        make_vreg(lp_a, gpr, SelectedInstructionId(1), 0),
        make_vreg(lp_b, gpr, SelectedInstructionId(2), 0),
        make_vreg(lp_cat, gpr, SelectedInstructionId(3), 0),
        make_vreg(c_zero, gpr, SelectedInstructionId(4), 0),
    ];

    let mut insts = vec![
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_pair),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, lp_pair)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_a),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, lp_a)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_b),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, lp_b)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(3),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_cat),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, lp_cat)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(4),
            kind: SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(0),
            },
            constraint: keys.materialize_i64,
            operands: vec![SelectedOperand {
                operand: 0,
                virtual_register: c_zero,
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
    ];
    let mut next_id = 5u32;
    let mut next_vid = 8u32;
    // Dead zero-init strb on slot_pair before overwriting all 32 bytes.
    for byte_off in 0..32u32 {
        let sid = SelectedInstructionId(next_id);
        next_id += 1;
        insts.push(SelectedInstruction {
            id: sid,
            kind: SelectedInstructionKind::Store {
                byte_offset: byte_off,
                byte_size: 1,
            },
            constraint: store_key,
            operands: vec![
                op_from(store_row, 0, lp_pair),
                op_from(store_row, 1, c_zero),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        });
    }
    // Load 4 x 8B words from ext_in and write into slot_pair (4 x 8B) + slot_a/slot_b.
    let mut words = Vec::new();
    for i in 0..4u32 {
        let w = VirtualRegisterId(next_vid);
        next_vid += 1;
        let lid = SelectedInstructionId(next_id);
        next_id += 1;
        vregs.push(make_vreg(w, gpr, lid, 1));
        insts.push(SelectedInstruction {
            id: lid,
            kind: SelectedInstructionKind::Load64 { byte_offset: i * 8 },
            constraint: load64_key,
            operands: vec![op_from(load64_row, 0, ext_in), op_from(load64_row, 1, w)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        });
        let sid = SelectedInstructionId(next_id);
        next_id += 1;
        insts.push(SelectedInstruction {
            id: sid,
            kind: SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot_pair),
                byte_offset: i * 8,
            },
            constraint: store64_key,
            operands: vec![op_from(store64_row, 0, w)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        });
        words.push(w);
    }
    for (slot, word) in [(slot_a, words[0]), (slot_b, words[1])] {
        let sid = SelectedInstructionId(next_id);
        next_id += 1;
        insts.push(SelectedInstruction {
            id: sid,
            kind: SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            constraint: store64_key,
            operands: vec![op_from(store64_row, 0, word)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        });
    }
    insts.push(SelectedInstruction {
        id: SelectedInstructionId(next_id),
        kind: SelectedInstructionKind::PackedInterleave4U8x8,
        constraint: i4_u8x8_key,
        operands: vec![op_from(i4_row, 0, lp_pair), op_from(i4_row, 1, ext_out0)],
        implicit_uses: vec![],
        implicit_defs: vec![],
        clobbers: vec![],
        provenance: SelectedInstructionProvenance::default(),
    });
    next_id += 1;
    insts.push(SelectedInstruction {
        id: SelectedInstructionId(next_id),
        kind: SelectedInstructionKind::PackedConcatU8x8,
        constraint: concat_key,
        operands: vec![
            op_from(concat_row, 0, lp_a),
            op_from(concat_row, 1, lp_b),
            op_from(concat_row, 2, lp_cat),
        ],
        implicit_uses: vec![],
        implicit_defs: vec![],
        clobbers: vec![],
        provenance: SelectedInstructionProvenance::default(),
    });
    next_id += 1;
    for half in 0..2u32 {
        let tmp = VirtualRegisterId(next_vid);
        next_vid += 1;
        let lid = SelectedInstructionId(next_id);
        next_id += 1;
        vregs.push(make_vreg(tmp, gpr, lid, 1));
        insts.push(SelectedInstruction {
            id: lid,
            kind: SelectedInstructionKind::Load64 {
                byte_offset: half * 8,
            },
            constraint: load64_key,
            operands: vec![op_from(load64_row, 0, lp_cat), op_from(load64_row, 1, tmp)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        });
        let sid = SelectedInstructionId(next_id);
        next_id += 1;
        insts.push(SelectedInstruction {
            id: sid,
            kind: SelectedInstructionKind::Store {
                byte_offset: half * 8,
                byte_size: 8,
            },
            constraint: store_row.key,
            operands: vec![op_from(store_row, 0, ext_out1), op_from(store_row, 1, tmp)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        });
    }

    let func = base_function(
        vec![
            SelectedLocalStorageSlot {
                id: slot_pair,
                byte_size: 32,
                alignment: 16,
            },
            SelectedLocalStorageSlot {
                id: slot_a,
                byte_size: 8,
                alignment: 8,
            },
            SelectedLocalStorageSlot {
                id: slot_b,
                byte_size: 8,
                alignment: 8,
            },
            SelectedLocalStorageSlot {
                id: slot_cat,
                byte_size: 16,
                alignment: 16,
            },
        ],
        vregs,
        insts,
        SelectedInstructionId(next_id),
        keys.return_i64,
    );
    let out = validate_selected_program(&env, NativeTarget::linux_arm64(), func);
    let kinds: Vec<_> = out.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedInterleave4U8x8RegsToMem),
        "kinds={kinds:?}"
    );
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedConcatU8x8Reg),
        "kinds={kinds:?}"
    );
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedStore128 { byte_offset: 0 }),
        "kinds={kinds:?}"
    );
    assert!(
        !kinds.iter().any(|k| matches!(
            k,
            SelectedInstructionKind::Store { byte_size: 1, .. }
                | SelectedInstructionKind::Store64 { .. }
        )),
        "expected dead strb & Store64 eliminated, kinds={kinds:?}"
    );
}

#[test]
fn promotes_shuffle_general_i16x8_in_registers() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let load64_key = keys.load64.unwrap();
    let store64_key = keys.store64.unwrap();
    let store_key = keys.store.unwrap();
    let shuf_key = keys.packed_shuffle_general_i16x8.unwrap();
    let add_key = keys.packed_add_i16x8.unwrap();

    let fa_row = env.constraint(fa_key).unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let store64_row = env.constraint(store64_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let shuf_row = env.constraint(shuf_key).unwrap();
    let add_row = env.constraint(add_key).unwrap();
    let gpr = fa_row.operands[0].class;

    let slot_a = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let slot_b = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 1,
    };
    let slot_s = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 2,
    };
    let slot_out = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 3,
    };
    let ext_in = VirtualRegisterId(0);
    let ext_out = VirtualRegisterId(1);
    let lp_a = VirtualRegisterId(2);
    let lp_b = VirtualRegisterId(3);
    let lp_s = VirtualRegisterId(4);
    let lp_out = VirtualRegisterId(5);
    let c0 = VirtualRegisterId(6);
    let w0 = VirtualRegisterId(7);
    let w1 = VirtualRegisterId(8);
    let r0 = VirtualRegisterId(9);
    let r1 = VirtualRegisterId(10);

    let vregs = vec![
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
        make_vreg(lp_a, gpr, SelectedInstructionId(0), 0),
        make_vreg(lp_b, gpr, SelectedInstructionId(1), 0),
        make_vreg(lp_s, gpr, SelectedInstructionId(2), 0),
        make_vreg(lp_out, gpr, SelectedInstructionId(3), 0),
        make_vreg(c0, gpr, SelectedInstructionId(4), 0),
        make_vreg(w0, gpr, SelectedInstructionId(5), 1),
        make_vreg(w1, gpr, SelectedInstructionId(6), 1),
        make_vreg(r0, gpr, SelectedInstructionId(13), 1),
        make_vreg(r1, gpr, SelectedInstructionId(14), 1),
    ];

    let lanes = [0, 8, 1, 9, 2, 10, 3, 11];
    let insts = vec![
        SelectedInstruction {
            id: SelectedInstructionId(0),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_a),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, lp_a)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_b),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, lp_b)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_s),
                byte_offset: 0,
            },
            constraint: fa_key,
            operands: vec![op_from(fa_row, 0, lp_s)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(3),
            kind: SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_out),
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
            id: SelectedInstructionId(4),
            kind: SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(0),
            },
            constraint: keys.materialize_i64,
            operands: vec![SelectedOperand {
                operand: 0,
                virtual_register: c0,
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
            id: SelectedInstructionId(5),
            kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
            constraint: load64_key,
            operands: vec![op_from(load64_row, 0, ext_in), op_from(load64_row, 1, w0)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(6),
            kind: SelectedInstructionKind::Load64 { byte_offset: 8 },
            constraint: load64_key,
            operands: vec![op_from(load64_row, 0, ext_in), op_from(load64_row, 1, w1)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(7),
            kind: SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot_a),
                byte_offset: 0,
            },
            constraint: store64_key,
            operands: vec![op_from(store64_row, 0, w0)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(8),
            kind: SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot_a),
                byte_offset: 8,
            },
            constraint: store64_key,
            operands: vec![op_from(store64_row, 0, w1)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(9),
            kind: SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot_b),
                byte_offset: 0,
            },
            constraint: store64_key,
            operands: vec![op_from(store64_row, 0, c0)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(10),
            kind: SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot_b),
                byte_offset: 8,
            },
            constraint: store64_key,
            operands: vec![op_from(store64_row, 0, c0)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(11),
            kind: SelectedInstructionKind::PackedShuffleGeneralI16x8 { lanes },
            constraint: shuf_key,
            operands: vec![
                op_from(shuf_row, 0, lp_a),
                op_from(shuf_row, 1, lp_b),
                op_from(shuf_row, 2, lp_s),
                op_from(shuf_row, 3, c0),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(12),
            kind: SelectedInstructionKind::PackedAddI16x8,
            constraint: add_key,
            operands: vec![
                op_from(add_row, 0, lp_s),
                op_from(add_row, 1, lp_a),
                op_from(add_row, 2, lp_out),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(13),
            kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
            constraint: load64_key,
            operands: vec![op_from(load64_row, 0, lp_out), op_from(load64_row, 1, r0)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(14),
            kind: SelectedInstructionKind::Load64 { byte_offset: 8 },
            constraint: load64_key,
            operands: vec![op_from(load64_row, 0, lp_out), op_from(load64_row, 1, r1)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(15),
            kind: SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            constraint: store_key,
            operands: vec![op_from(store_row, 0, ext_out), op_from(store_row, 1, r0)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(16),
            kind: SelectedInstructionKind::Store {
                byte_offset: 8,
                byte_size: 8,
            },
            constraint: store_key,
            operands: vec![op_from(store_row, 0, ext_out), op_from(store_row, 1, r1)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
    ];

    let func = base_function(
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
            SelectedLocalStorageSlot {
                id: slot_s,
                byte_size: 16,
                alignment: 16,
            },
            SelectedLocalStorageSlot {
                id: slot_out,
                byte_size: 16,
                alignment: 16,
            },
        ],
        vregs,
        insts,
        SelectedInstructionId(17),
        keys.return_i64,
    );
    let out = validate_selected_program(&env, NativeTarget::linux_arm64(), func);
    let kinds: Vec<_> = out.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedShuffleGeneralI16x8Reg { lanes }),
        "kinds={kinds:?}"
    );
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedAddI16x8Reg),
        "kinds={kinds:?}"
    );
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedStore128 { byte_offset: 0 }),
        "kinds={kinds:?}"
    );
    assert!(
        !kinds
            .iter()
            .any(|k| matches!(k, SelectedInstructionKind::PackedShuffleGeneralI16x8 { .. })),
        "kinds={kinds:?}"
    );
}

#[test]
fn eliminates_dead_zero_init_and_slot_copy_chains_across_blocks() {
    for target in [NativeTarget::linux_arm64(), NativeTarget::linux_x64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let fa_key = keys.frame_address.unwrap();
        let load64_key = keys.load64.unwrap();
        let store64_key = keys.store64.unwrap();
        let store_key = keys.store.unwrap();
        let add_key = keys.packed_add_i16x8.unwrap();

        let fa_row = env.constraint(fa_key).unwrap();
        let load64_row = env.constraint(load64_key).unwrap();
        let store64_row = env.constraint(store64_key).unwrap();
        let store_row = env.constraint(store_key).unwrap();
        let add_row = env.constraint(add_key).unwrap();
        let gpr = fa_row.operands[0].class;

        let slot_a = LocalStorageSlotId::Inlined {
            call_site: 0,
            slot_index: 0,
        };
        let slot_b = LocalStorageSlotId::Inlined {
            call_site: 0,
            slot_index: 1,
        };
        let ext_in = VirtualRegisterId(0);
        let ext_out = VirtualRegisterId(1);
        let c0 = VirtualRegisterId(2);
        let lp_a = VirtualRegisterId(3);
        let lp_b = VirtualRegisterId(4);
        let t0 = VirtualRegisterId(5);
        let t1 = VirtualRegisterId(6);
        let r0 = VirtualRegisterId(7);
        let r1 = VirtualRegisterId(8);

        let vregs = vec![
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
            make_vreg(c0, gpr, SelectedInstructionId(0), 0),
            make_vreg(lp_a, gpr, SelectedInstructionId(1), 0),
            make_vreg(lp_b, gpr, SelectedInstructionId(2), 0),
            make_vreg(t0, gpr, SelectedInstructionId(21), 1),
            make_vreg(t1, gpr, SelectedInstructionId(22), 1),
            make_vreg(r0, gpr, SelectedInstructionId(26), 1),
            make_vreg(r1, gpr, SelectedInstructionId(27), 1),
        ];

        // Block 0: zero-init slot_a via 16 x strb + 2 x Store64(0)
        let mut b0_insts = vec![
            SelectedInstruction {
                id: SelectedInstructionId(0),
                kind: SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(0),
                },
                constraint: keys.materialize_i64,
                operands: vec![SelectedOperand {
                    operand: 0,
                    virtual_register: c0,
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
                    slot: FrameStorageSlotId::Local(slot_a),
                    byte_offset: 0,
                },
                constraint: fa_key,
                operands: vec![op_from(fa_row, 0, lp_a)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(2),
                kind: SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_b),
                    byte_offset: 0,
                },
                constraint: fa_key,
                operands: vec![op_from(fa_row, 0, lp_b)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
        ];
        for i in 0..16u32 {
            b0_insts.push(SelectedInstruction {
                id: SelectedInstructionId(3 + i),
                kind: SelectedInstructionKind::Store {
                    byte_offset: i,
                    byte_size: 1,
                },
                constraint: store_key,
                operands: vec![op_from(store_row, 0, lp_a), op_from(store_row, 1, c0)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            });
        }
        b0_insts.push(SelectedInstruction {
            id: SelectedInstructionId(19),
            kind: SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot_a),
                byte_offset: 0,
            },
            constraint: store64_key,
            operands: vec![op_from(store64_row, 0, c0)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        });
        b0_insts.push(SelectedInstruction {
            id: SelectedInstructionId(20),
            kind: SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot_a),
                byte_offset: 8,
            },
            constraint: store64_key,
            operands: vec![op_from(store64_row, 0, c0)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        });

        // Block 1: Load64(slot_a) -> Store(slot_b), then PackedAddI16x8(slot_b, ext_in, slot_b)
        let b1_insts = vec![
            SelectedInstruction {
                id: SelectedInstructionId(21),
                kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
                constraint: load64_key,
                operands: vec![op_from(load64_row, 0, lp_a), op_from(load64_row, 1, t0)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(22),
                kind: SelectedInstructionKind::Load64 { byte_offset: 8 },
                constraint: load64_key,
                operands: vec![op_from(load64_row, 0, lp_a), op_from(load64_row, 1, t1)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(23),
                kind: SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                constraint: store_key,
                operands: vec![op_from(store_row, 0, lp_b), op_from(store_row, 1, t0)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(24),
                kind: SelectedInstructionKind::Store {
                    byte_offset: 8,
                    byte_size: 8,
                },
                constraint: store_key,
                operands: vec![op_from(store_row, 0, lp_b), op_from(store_row, 1, t1)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(25),
                kind: SelectedInstructionKind::PackedAddI16x8,
                constraint: add_key,
                operands: vec![
                    op_from(add_row, 0, lp_b),
                    op_from(add_row, 1, ext_in),
                    op_from(add_row, 2, lp_b),
                ],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
        ];

        // Block 2: read slot_b via Load64 + Store(ext_out)
        let b2_insts = vec![
            SelectedInstruction {
                id: SelectedInstructionId(26),
                kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
                constraint: load64_key,
                operands: vec![op_from(load64_row, 0, lp_b), op_from(load64_row, 1, r0)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(27),
                kind: SelectedInstructionKind::Load64 { byte_offset: 8 },
                constraint: load64_key,
                operands: vec![op_from(load64_row, 0, lp_b), op_from(load64_row, 1, r1)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(28),
                kind: SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                constraint: store_key,
                operands: vec![op_from(store_row, 0, ext_out), op_from(store_row, 1, r0)],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(29),
                kind: SelectedInstructionKind::Store {
                    byte_offset: 8,
                    byte_size: 8,
                },
                constraint: store_key,
                operands: vec![op_from(store_row, 0, ext_out), op_from(store_row, 1, r1)],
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
            b0_insts,
            SelectedInstructionId(30),
            keys.return_i64,
        );
        func.blocks = vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: func.blocks[0].instructions.clone(),
                terminator: SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(31),
                        kind: SelectedInstructionKind::Jump,
                        constraint: keys.jump,
                        operands: vec![],
                        implicit_uses: vec![],
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    successor: selected_instructions::SelectedSuccessor {
                        role: selected_instructions::SelectedSuccessorRole::Semantic,
                        psi_edge: Some(EdgeId::new(1).unwrap()),
                        block: SelectedBlockId(1),
                        source_target: BlockId::new(2).unwrap(),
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
                instructions: b1_insts,
                terminator: SelectedTerminator::Jump {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(32),
                        kind: SelectedInstructionKind::Jump,
                        constraint: keys.jump,
                        operands: vec![],
                        implicit_uses: vec![],
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    successor: selected_instructions::SelectedSuccessor {
                        role: selected_instructions::SelectedSuccessorRole::Semantic,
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
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                instructions: b2_insts,
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(33),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_i64,
                        operands: vec![],
                        implicit_uses: vec![],
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(3).unwrap(),
                },
            },
        ]
        .into();

        let out = validate_selected_program(&env, target, func);
        let all_kinds: Vec<_> = out
            .blocks
            .iter()
            .flat_map(|b| b.instructions.iter().map(|i| i.kind))
            .collect();
        assert!(
            all_kinds.contains(&SelectedInstructionKind::PackedAddI16x8Reg),
            "target={target:?}, kinds={all_kinds:?}"
        );
        assert!(
            all_kinds.contains(&SelectedInstructionKind::PackedStore128 { byte_offset: 0 }),
            "target={target:?}, kinds={all_kinds:?}"
        );
        assert!(
            !all_kinds.iter().any(|k| matches!(
                k,
                SelectedInstructionKind::Load64 { .. }
                    | SelectedInstructionKind::Store64 { .. }
                    | SelectedInstructionKind::Store { .. }
            )),
            "expected all local dead zero-inits and slot copies eliminated across blocks, kinds={all_kinds:?}"
        );
    }
}

#[test]
fn does_not_copy_propagate_edge_transfer_parameter_across_argument_def() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let keys = env.selected_keys();
    let copy_key = keys.copy_i64;
    let mat_key = keys.materialize_i64;
    let store_key = keys.store.unwrap();
    let jump_key = keys.jump;
    let copy_row = env.constraint(copy_key).unwrap();
    let mat_row = env.constraint(mat_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let gpr_class = copy_row.operands[0].class;

    // Loop block where `param` is an edge-transfer parameter, `saved = CopyI64(param)`,
    // `next_arg = MaterializeI64(1)` is passed back to `param` on the back-edge, and
    // `Store64(ext_ptr, saved)` observes `saved` after `next_arg` is defined.
    // Substituting `param` for `saved` would extend `param`'s live range across `next_arg`,
    // making the two members of the edge-transfer same-home component interfere in Stage 07.
    let ext_ptr = VirtualRegisterId(0);
    let param = VirtualRegisterId(1);
    let saved = VirtualRegisterId(2);
    let next_arg = VirtualRegisterId(3);
    let vregs = vec![
        VirtualRegister {
            id: ext_ptr,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                parameter_index: 0,
                source_value: ValueId::new(1).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: param,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::BlockParameter {
                block: SelectedBlockId(0),
                parameter_index: 0,
                source_value: ValueId::new(2).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: saved,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(0),
                source_value: ValueId::new(3).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: next_arg,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(1),
                source_value: ValueId::new(4).unwrap(),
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
                edges: vec![EdgeId::new(1).unwrap()],
            },
            structural: None,
            local_storage_slots: vec![],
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
                    kind: SelectedInstructionKind::CopyI64,
                    constraint: copy_key,
                    operands: vec![op_from(copy_row, 0, param), op_from(copy_row, 1, saved)],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::for_sign(IntegerSign::Signed, 1).unwrap(),
                    },
                    constraint: mat_key,
                    operands: vec![op_from(mat_row, 0, next_arg)],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::Store {
                        byte_offset: 0,
                        byte_size: 8,
                    },
                    constraint: store_key,
                    operands: vec![op_from(store_row, 0, ext_ptr), op_from(store_row, 1, saved)],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
            ],
            terminator: SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::Jump,
                    constraint: jump_key,
                    operands: vec![],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                successor: selected_instructions::SelectedSuccessor {
                    block: SelectedBlockId(0),
                    role: selected_instructions::SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(1).unwrap(),
                    psi_edge: Some(EdgeId::new(1).unwrap()),
                    bindings: vec![selected_instructions::SelectedValueBinding {
                        semantic: target_vocabulary::ValueBinding {
                            argument: ValueId::new(4).unwrap(),
                            parameter: ValueId::new(2).unwrap(),
                            scalar_type: i64_ty(),
                        },
                        transport: selected_instructions::SelectedValueTransport::Registers {
                            argument: next_arg,
                            parameter: param,
                        },
                    }],
                    structural_bindings: vec![],
                    structural_case: None,
                    work: vec![],
                },
            },
        }]
        .into(),
    };

    promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

    let store_inst = func.blocks[0]
        .instructions
        .iter()
        .find(|inst| matches!(inst.kind, SelectedInstructionKind::Store { .. }))
        .expect("external store must survive");
    assert_eq!(
        store_inst.operands[1].virtual_register, saved,
        "edge-transfer parameter must not be copy-propagated across back-edge argument definition"
    );
}

#[test]
fn does_not_invert_boolean_branch_when_taken_target_is_entry_block() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let keys = env.selected_keys();
    let cmp_key = keys.compare_i64;
    let eq_key = keys.materialize_boolean;
    let cmpz_key = keys.compare_i64_zero;
    let br_key = keys.conditional_branch;
    let ret_key = keys.return_unit;
    let cmp_row = env.constraint(cmp_key).unwrap();
    let eq_row = env.constraint(eq_key).unwrap();
    let cmpz_row = env.constraint(cmpz_key).unwrap();
    let gpr_class = cmp_row.operands[0].class;

    let lhs = VirtualRegisterId(0);
    let rhs = VirtualRegisterId(1);
    let flag = VirtualRegisterId(2);
    let vregs = vec![
        VirtualRegister {
            id: lhs,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                parameter_index: 0,
                source_value: ValueId::new(1).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: rhs,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                parameter_index: 1,
                source_value: ValueId::new(2).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: flag,
            scalar_type: ScalarType::Boolean,
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(1),
                source_value: ValueId::new(3).unwrap(),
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
                edges: vec![EdgeId::new(1).unwrap(), EdgeId::new(2).unwrap()],
            },
            structural: None,
            local_storage_slots: vec![],
            outgoing_arguments: vec![],
            calls: vec![],
            normalized_foreign_calls: vec![],
            memory_accesses: vec![],
            boundary_settlements: vec![],
            virtual_registers: vregs,
        }),
        entry_block: SelectedBlockId(0),
        blocks: vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![
                    SelectedInstruction {
                        id: SelectedInstructionId(0),
                        kind: SelectedInstructionKind::CompareI64,
                        constraint: cmp_key,
                        operands: vec![op_from(cmp_row, 0, lhs), op_from(cmp_row, 1, rhs)],
                        implicit_uses: vec![],
                        implicit_defs: cmp_row.implicit_defs.clone(),
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(1),
                        kind: SelectedInstructionKind::MaterializeBooleanEqual,
                        constraint: eq_key,
                        operands: vec![op_from(eq_row, 0, flag)],
                        implicit_uses: eq_row.implicit_uses.clone(),
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::CompareI64Zero,
                        constraint: cmpz_key,
                        operands: vec![op_from(cmpz_row, 0, flag)],
                        implicit_uses: vec![],
                        implicit_defs: cmpz_row.implicit_defs.clone(),
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    },
                ],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(3),
                        kind: SelectedInstructionKind::ConditionalBranchNonZero,
                        constraint: br_key,
                        operands: vec![],
                        implicit_uses: env.constraint(br_key).unwrap().implicit_uses.clone(),
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    // Taken target loops back to entry_block (SelectedBlockId(0)).
                    // Inverting this branch would make entry_block a fallthrough target,
                    // violating Stage 12 `ordinary::derive_order`.
                    when_nonzero: selected_instructions::SelectedSuccessor {
                        block: SelectedBlockId(0),
                        role: selected_instructions::SelectedSuccessorRole::Semantic,
                        source_target: BlockId::new(1).unwrap(),
                        psi_edge: Some(EdgeId::new(1).unwrap()),
                        bindings: vec![],
                        structural_bindings: vec![],
                        structural_case: None,
                        work: vec![],
                    },
                    when_zero: selected_instructions::SelectedSuccessor {
                        block: SelectedBlockId(1),
                        role: selected_instructions::SelectedSuccessorRole::Semantic,
                        source_target: BlockId::new(2).unwrap(),
                        psi_edge: Some(EdgeId::new(2).unwrap()),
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
                instructions: vec![],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(4),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: ret_key,
                        operands: vec![],
                        implicit_uses: vec![],
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(2).unwrap(),
                },
            },
        ]
        .into(),
    };

    // Even when both paths join at the return block, their edge identities
    // differ. Dropping the equality test would select the other edge.
    let mut joined = func.clone();
    if let SelectedTerminator::ConditionalBranch {
        when_nonzero,
        when_zero,
        ..
    } = &mut joined.blocks[0].terminator
    {
        when_nonzero.block = when_zero.block;
        when_nonzero.source_target = when_zero.source_target;
    }
    let original = joined.blocks[0].clone();
    promote_and_simplify(std::slice::from_mut(&mut joined), &env).unwrap();
    assert_eq!(joined.blocks[0].instructions, original.instructions);
    assert_eq!(joined.blocks[0].terminator, original.terminator);

    promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

    let SelectedTerminator::ConditionalBranch {
        when_nonzero,
        when_zero,
        ..
    } = &func.blocks[0].terminator
    else {
        panic!("expected conditional branch terminator");
    };
    assert_eq!(when_nonzero.block, SelectedBlockId(0));
    assert_eq!(when_zero.block, SelectedBlockId(1));
}

#[test]
fn aarch64_does_not_coalesce_unaligned_external_stores_above_255() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let mat_key = keys.materialize_i64;
    let store_key = keys.store.unwrap();
    let ret_key = keys.return_unit;
    let mat_row = env.constraint(mat_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let gpr_class = mat_row.operands[0].class;

    let ext_ptr = VirtualRegisterId(0);
    let zero = VirtualRegisterId(1);
    let vregs = vec![
        VirtualRegister {
            id: ext_ptr,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                parameter_index: 0,
                source_value: ValueId::new(1).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: zero,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(0),
                source_value: ValueId::new(2).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];
    let mk = |id: u32,
              kind: SelectedInstructionKind,
              constraint: register_model::RegisterConstraintKey,
              row: &RegisterInstructionConstraint,
              ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint,
        operands: ops
            .iter()
            .enumerate()
            .map(|(i, &v)| op_from(row, i, v))
            .collect(),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let insts = vec![
        mk(
            0,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(0),
            },
            mat_key,
            mat_row,
            &[zero],
        ),
        // Offset 504 is 8-byte aligned (> 255, not 16-byte aligned): must NOT coalesce.
        mk(
            1,
            SelectedInstructionKind::Store {
                byte_offset: 504,
                byte_size: 8,
            },
            store_key,
            store_row,
            &[ext_ptr, zero],
        ),
        mk(
            2,
            SelectedInstructionKind::Store {
                byte_offset: 512,
                byte_size: 8,
            },
            store_key,
            store_row,
            &[ext_ptr, zero],
        ),
        // Offset 528 is 16-byte aligned (528 / 16 == 33 <= 4095): MAY coalesce into PackedStore128.
        mk(
            3,
            SelectedInstructionKind::Store {
                byte_offset: 528,
                byte_size: 8,
            },
            store_key,
            store_row,
            &[ext_ptr, zero],
        ),
        mk(
            4,
            SelectedInstructionKind::Store {
                byte_offset: 536,
                byte_size: 8,
            },
            store_key,
            store_row,
            &[ext_ptr, zero],
        ),
    ];
    let mut func = base_function(vec![], vregs, insts, SelectedInstructionId(5), ret_key);
    promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

    let kinds: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert!(
        !kinds.contains(&SelectedInstructionKind::PackedStore128 { byte_offset: 504 }),
        "unaligned offset 504 > 255 cannot be encoded on AArch64: kinds={kinds:?}"
    );
    assert!(
        kinds.contains(&SelectedInstructionKind::PackedStore128 { byte_offset: 528 }),
        "16-byte aligned offset 528 should still coalesce on AArch64: kinds={kinds:?}"
    );
}

#[test]
fn folds_quad_external_load32_and_splat_to_packed_f32x4_on_x86_64_and_aarch64() {
    for target in [NativeTarget::windows_x64(), NativeTarget::linux_arm64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let fa_key = keys.frame_address.unwrap();
        let load32_key = keys.load32.unwrap();
        let store_key = keys.store.unwrap();
        let pack_mul_key = keys.packed_mul_f32x4.unwrap();
        let ret_key = keys.return_unit;

        let fa_row = env.constraint(fa_key).unwrap();
        let load32_row = env.constraint(load32_key).unwrap();
        let store_row = env.constraint(store_key).unwrap();
        let pack_mul_row = env.constraint(pack_mul_key).unwrap();

        let src_quad = VirtualRegisterId(0);
        let src_splat = VirtualRegisterId(1);
        let dst_ext = VirtualRegisterId(2);
        let q0 = VirtualRegisterId(3);
        let q1 = VirtualRegisterId(4);
        let q2 = VirtualRegisterId(5);
        let q3 = VirtualRegisterId(6);
        let sp = VirtualRegisterId(7);
        let lp_q = VirtualRegisterId(8);
        let lp_s = VirtualRegisterId(9);

        let slot_q = LocalStorageSlotId::Structural {
            operation: semantic_vocabulary::OperationId::new(1).unwrap(),
            place: semantic_vocabulary::PlaceId::new(1).unwrap(),
        };
        let slot_s = LocalStorageSlotId::Structural {
            operation: semantic_vocabulary::OperationId::new(2).unwrap(),
            place: semantic_vocabulary::PlaceId::new(2).unwrap(),
        };
        let gpr = fa_row.operands[0].class;
        let mut vregs: Vec<VirtualRegister> = [src_quad, src_splat, dst_ext]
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
            (q0, 0),
            (q1, 1),
            (q2, 2),
            (q3, 3),
            (sp, 4),
            (lp_q, 5),
            (lp_s, 10),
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

        let mk = |id,
                  kind,
                  constraint,
                  row: &RegisterInstructionConstraint,
                  ops: &[VirtualRegisterId]| {
            SelectedInstruction {
                id: SelectedInstructionId(id),
                kind,
                constraint,
                operands: ops
                    .iter()
                    .enumerate()
                    .map(|(i, &v)| op_from(row, i, v))
                    .collect(),
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            }
        };

        let insts = vec![
            mk(
                0,
                SelectedInstructionKind::Load32 { byte_offset: 0 },
                load32_key,
                load32_row,
                &[src_quad, q0],
            ),
            mk(
                1,
                SelectedInstructionKind::Load32 { byte_offset: 4 },
                load32_key,
                load32_row,
                &[src_quad, q1],
            ),
            mk(
                2,
                SelectedInstructionKind::Load32 { byte_offset: 8 },
                load32_key,
                load32_row,
                &[src_quad, q2],
            ),
            mk(
                3,
                SelectedInstructionKind::Load32 { byte_offset: 12 },
                load32_key,
                load32_row,
                &[src_quad, q3],
            ),
            mk(
                4,
                SelectedInstructionKind::Load32 { byte_offset: 0 },
                load32_key,
                load32_row,
                &[src_splat, sp],
            ),
            mk(
                5,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_q),
                    byte_offset: 0,
                },
                fa_key,
                fa_row,
                &[lp_q],
            ),
            mk(
                6,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 4,
                },
                store_key,
                store_row,
                &[lp_q, q0],
            ),
            mk(
                7,
                SelectedInstructionKind::Store {
                    byte_offset: 4,
                    byte_size: 4,
                },
                store_key,
                store_row,
                &[lp_q, q1],
            ),
            mk(
                8,
                SelectedInstructionKind::Store {
                    byte_offset: 8,
                    byte_size: 4,
                },
                store_key,
                store_row,
                &[lp_q, q2],
            ),
            mk(
                9,
                SelectedInstructionKind::Store {
                    byte_offset: 12,
                    byte_size: 4,
                },
                store_key,
                store_row,
                &[lp_q, q3],
            ),
            mk(
                10,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot_s),
                    byte_offset: 0,
                },
                fa_key,
                fa_row,
                &[lp_s],
            ),
            mk(
                11,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 4,
                },
                store_key,
                store_row,
                &[lp_s, sp],
            ),
            mk(
                12,
                SelectedInstructionKind::Store {
                    byte_offset: 4,
                    byte_size: 4,
                },
                store_key,
                store_row,
                &[lp_s, sp],
            ),
            mk(
                13,
                SelectedInstructionKind::Store {
                    byte_offset: 8,
                    byte_size: 4,
                },
                store_key,
                store_row,
                &[lp_s, sp],
            ),
            mk(
                14,
                SelectedInstructionKind::Store {
                    byte_offset: 12,
                    byte_size: 4,
                },
                store_key,
                store_row,
                &[lp_s, sp],
            ),
            mk(
                15,
                SelectedInstructionKind::PackedMulF32x4,
                pack_mul_key,
                pack_mul_row,
                &[lp_q, lp_s, dst_ext],
            ),
        ];
        let mut func = base_function(
            vec![
                SelectedLocalStorageSlot {
                    id: slot_q,
                    byte_size: 16,
                    alignment: 16,
                },
                SelectedLocalStorageSlot {
                    id: slot_s,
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
        assert!(
            kinds.contains(&SelectedInstructionKind::PackedLoad128 { byte_offset: 0 }),
            "{target:?}: expected 4x Load32 to coalesce into PackedLoad128: kinds={kinds:?}"
        );
        assert!(
            kinds.contains(&SelectedInstructionKind::PackedLoad32ZeroExtend { byte_offset: 0 })
                && kinds.contains(&SelectedInstructionKind::PackedTblU8x16Reg),
            "{target:?}: expected 4-lane splat to promote to PackedLoad32ZeroExtend + PackedTblU8x16Reg: kinds={kinds:?}"
        );
        assert!(
            !kinds.iter().any(|k| matches!(
                k,
                SelectedInstructionKind::Load32 { .. } | SelectedInstructionKind::Store { .. }
            )),
            "{target:?}: expected all dead scalar Load32 and local Store instructions to be eliminated: kinds={kinds:?}"
        );
    }
}

#[test]
fn late_vzeroupper_placement_inserts_before_calls_and_returns_only_for_vector256() {
    use selected_instructions::{SelectedCallTarget, SelectedSuccessor, SelectedSuccessorRole};

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let keys = env.selected_keys();
    let load256_key = keys.packed_load_256.expect("x86-64 packed_load_256");
    let store256_key = keys.packed_store_256.expect("x86-64 packed_store_256");
    let add256_key = keys
        .packed_add_f32x8_reg
        .expect("x86-64 packed_add_f32x8_reg");
    let load128_key = keys.packed_load_128.expect("x86-64 packed_load_128");
    let store128_key = keys.packed_store_128.expect("x86-64 packed_store_128");
    let vzeroupper_key = keys.vzeroupper.expect("x86-64 vzeroupper");
    let call_key = keys.call_unit[0];
    let br_key = keys.conditional_branch;
    let ret_key = keys.return_unit;

    let load256_row = env.constraint(load256_key).unwrap();
    let store256_row = env.constraint(store256_key).unwrap();
    let add256_row = env.constraint(add256_key).unwrap();
    let load128_row = env.constraint(load128_key).unwrap();
    let store128_row = env.constraint(store128_key).unwrap();
    let vzeroupper_row = env.constraint(vzeroupper_key).unwrap();
    let br_row = env.constraint(br_key).unwrap();
    let call_row = env.constraint(call_key).unwrap();

    let gpr_class = load256_row.operands[0].class;
    let vec256_class = load256_row.operands[1].class;
    let vec128_class = load128_row.operands[1].class;
    let u128_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());
    let callee = SelectedCallTarget::Machine(MachineId::new(2).unwrap());

    let mk = |id: u32,
              kind: SelectedInstructionKind,
              key: register_model::RegisterConstraintKey,
              row: &RegisterInstructionConstraint,
              ops: &[VirtualRegisterId]| {
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: key,
            operands: ops
                .iter()
                .enumerate()
                .map(|(i, &v)| op_from(row, i, v))
                .collect(),
            implicit_uses: row.implicit_uses.clone(),
            implicit_defs: row.implicit_defs.clone(),
            clobbers: row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        }
    };

    // 1. VECTOR256-using function with:
    //    - Block 0 (loop body): PackedLoad256 -> PackedAddF32x8Reg -> PackedStore256 -> Jump Block 1
    //    - Block 1 (exit): CallUnit -> ReturnUnit
    let ptr = VirtualRegisterId(0);
    let v_a = VirtualRegisterId(1);
    let v_sum = VirtualRegisterId(2);
    let vregs256 = vec![
        VirtualRegister {
            id: ptr,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v_a,
            class: vec256_class,
            scalar_type: u128_ty,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(0),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v_sum,
            class: vec256_class,
            scalar_type: u128_ty,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(1),
                operand: 2,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];
    let mut func256 = base_function(vec![], vregs256, vec![], SelectedInstructionId(10), ret_key);
    func256.blocks = vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![
                mk(
                    0,
                    SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
                    load256_key,
                    load256_row,
                    &[ptr, v_a],
                ),
                mk(
                    1,
                    SelectedInstructionKind::PackedAddF32x8Reg,
                    add256_key,
                    add256_row,
                    &[v_a, v_a, v_sum],
                ),
                mk(
                    2,
                    SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
                    store256_key,
                    store256_row,
                    &[ptr, v_sum],
                ),
            ],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::ConditionalBranchNonZero,
                    constraint: br_key,
                    operands: vec![],
                    implicit_uses: br_row.implicit_uses.clone(),
                    implicit_defs: vec![],
                    clobbers: br_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                when_nonzero: SelectedSuccessor {
                    block: SelectedBlockId(0),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(1).unwrap(),
                    psi_edge: Some(EdgeId::new(1).unwrap()),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
                when_zero: SelectedSuccessor {
                    block: SelectedBlockId(1),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(2).unwrap(),
                    psi_edge: Some(EdgeId::new(3).unwrap()),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![mk(
                4,
                SelectedInstructionKind::CallUnit { target: callee },
                call_key,
                call_row,
                &[],
            )],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(5),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: ret_key,
                    operands: vec![],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(2).unwrap(),
            },
        },
    ]
    .into();

    promote_and_simplify(std::slice::from_mut(&mut func256), &env).unwrap();

    // Loop body block 0 must contain ZERO VZeroUpper instructions.
    assert!(
        !func256.blocks[0]
            .instructions
            .iter()
            .any(|i| i.kind == SelectedInstructionKind::VZeroUpper),
        "loop body must not contain VZeroUpper: {:?}",
        func256.blocks[0]
            .instructions
            .iter()
            .map(|i| i.kind)
            .collect::<Vec<_>>()
    );

    // Exit block 1 must have: VZeroUpper -> CallUnit -> VZeroUpper (before Return).
    let b1_kinds: Vec<_> = func256.blocks[1]
        .instructions
        .iter()
        .map(|i| i.kind)
        .collect();
    assert_eq!(
        b1_kinds,
        vec![
            SelectedInstructionKind::VZeroUpper,
            SelectedInstructionKind::CallUnit { target: callee },
            SelectedInstructionKind::VZeroUpper,
        ]
    );
    for inst in &func256.blocks[1].instructions {
        if inst.kind == SelectedInstructionKind::VZeroUpper {
            assert_eq!(inst.constraint, vzeroupper_key);
            assert_eq!(inst.clobbers, vzeroupper_row.clobbers);
            assert_eq!(inst.clobbers.len(), 16);
        }
    }

    // 2. VECTOR128-only function with CallUnit and Return must receive ZERO VZeroUpper instructions.
    let v128 = VirtualRegisterId(1);
    let vregs128 = vec![
        VirtualRegister {
            id: ptr,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v128,
            class: vec128_class,
            scalar_type: u128_ty,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(0),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];
    let mut func128 = base_function(
        vec![],
        vregs128,
        vec![
            mk(
                0,
                SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                load128_key,
                load128_row,
                &[ptr, v128],
            ),
            mk(
                1,
                SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                store128_key,
                store128_row,
                &[ptr, v128],
            ),
            mk(
                2,
                SelectedInstructionKind::CallUnit { target: callee },
                call_key,
                call_row,
                &[],
            ),
        ],
        SelectedInstructionId(3),
        ret_key,
    );
    promote_and_simplify(std::slice::from_mut(&mut func128), &env).unwrap();
    assert!(
        !func128
            .blocks
            .iter()
            .flat_map(|b| b.instructions.iter())
            .any(|i| i.kind == SelectedInstructionKind::VZeroUpper),
        "VECTOR128-only function must not receive VZeroUpper"
    );
}

#[test]
fn scalar_float_promotion_rebinds_gpr_result_origin_to_float_to_bits() {
    use selected_instructions::{IeeeFloatArithmeticForm, IeeeFloatArithmeticOperation};
    use semantic_vocabulary::IeeeFloatFormat;

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let keys = env.selected_keys();
    let float_bin_key = keys.ieee_float_arithmetic.unwrap();
    let float_un_key = keys.ieee_float_unary.unwrap();
    let add_key = keys.add_i64;
    let store_key = keys.store.unwrap();
    let ret_key = keys.return_unit;
    let float_bin_row = env.constraint(float_bin_key).unwrap();
    let float_un_row = env.constraint(float_un_key).unwrap();
    let add_row = env.constraint(add_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let gpr_class = float_bin_row.operands[0].class;

    let f32_ty = ScalarType::IeeeFloat(IeeeFloatFormat::Binary32);
    let a = VirtualRegisterId(0);
    let b = VirtualRegisterId(1);
    let dst_ptr = VirtualRegisterId(2);
    let sum = VirtualRegisterId(3);
    let root = VirtualRegisterId(4);
    let mixed = VirtualRegisterId(5);

    let vregs = vec![
        VirtualRegister {
            id: a,
            scalar_type: f32_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                parameter_index: 0,
                source_value: ValueId::new(1).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: b,
            scalar_type: f32_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                parameter_index: 1,
                source_value: ValueId::new(2).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: dst_ptr,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                parameter_index: 2,
                source_value: ValueId::new(3).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: sum,
            scalar_type: f32_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(0),
                source_value: ValueId::new(4).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: root,
            scalar_type: f32_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(1),
                source_value: ValueId::new(5).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: mixed,
            scalar_type: i64_ty(),
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(2),
                source_value: ValueId::new(6).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];

    let mk = |id: u32,
              kind: SelectedInstructionKind,
              constraint: register_model::RegisterConstraintKey,
              row: &RegisterInstructionConstraint,
              ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint,
        operands: ops
            .iter()
            .enumerate()
            .map(|(i, &v)| op_from(row, i, v))
            .collect(),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let add_form = IeeeFloatArithmeticForm {
        format: IeeeFloatFormat::Binary32,
        operation: IeeeFloatArithmeticOperation::Add,
    };
    let sqrt_form = IeeeFloatArithmeticForm {
        format: IeeeFloatFormat::Binary32,
        operation: IeeeFloatArithmeticOperation::SquareRoot,
    };

    let insts = vec![
        mk(
            0,
            SelectedInstructionKind::NearestIeeeFloatArithmetic { form: add_form },
            float_bin_key,
            float_bin_row,
            &[a, b, sum],
        ),
        mk(
            1,
            SelectedInstructionKind::NearestIeeeFloatArithmetic { form: sqrt_form },
            float_un_key,
            float_un_row,
            &[sum, root],
        ),
        // Consume both `sum` and `root` in GPR so their `Float32ToBits` definitions remain live.
        mk(
            2,
            SelectedInstructionKind::WrappingAddI64,
            add_key,
            add_row,
            &[sum, root, mixed],
        ),
        mk(
            3,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            store_key,
            store_row,
            &[dst_ptr, mixed],
        ),
    ];

    let mut func = base_function(vec![], vregs, insts, SelectedInstructionId(4), ret_key);
    promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

    for target_vreg in [sum, root] {
        let def_inst = func.blocks[0]
            .instructions
            .iter()
            .find(|inst| {
                inst.operands.iter().any(|op| {
                    op.virtual_register == target_vreg && op.access == RegisterOperandAccess::Def
                })
            })
            .expect("live GPR float result must have a defining instruction");
        assert_eq!(
            def_inst.kind,
            SelectedInstructionKind::Float32ToBits,
            "promoted GPR float result must be defined by Float32ToBits"
        );
        let vreg = func
            .virtual_register(target_vreg)
            .expect("live GPR float result must remain in virtual_registers");
        assert!(
            matches!(
                vreg.origin,
                VirtualRegisterOrigin::InstructionResult { instruction, .. }
                    if instruction == def_inst.id
            ),
            "expected vreg {target_vreg:?} origin to be rebound to {:?}, got {:?}",
            def_inst.id,
            vreg.origin
        );
    }
}

#[test]
fn promotes_vec256_chained_ops_and_eliminates_local_slot_round_trips() {
    use register_model::RegisterClassId;
    use semantic_vocabulary::{OperationId, PlaceId};

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let load32_key = keys.packed_load_32_zero_extend.unwrap();
    let store32_key = keys.packed_store_32.unwrap();
    let load256_key = keys.packed_load_256.unwrap();
    let store256_key = keys.packed_store_256.unwrap();
    let splat_key = keys.packed_splat_f32x8_reg.unwrap();
    let mul_key = keys.packed_mul_f32x8_reg.unwrap();
    let fma_key = keys.packed_fma_f32x8_reg.unwrap();
    let hsum_key = keys.packed_hsum_f32x8_to_f32_reg.unwrap();
    let ret_key = keys.return_unit;

    let fa_row = env.constraint(fa_key).unwrap();
    let load32_row = env.constraint(load32_key).unwrap();
    let store32_row = env.constraint(store32_key).unwrap();
    let load256_row = env.constraint(load256_key).unwrap();
    let store256_row = env.constraint(store256_key).unwrap();
    let splat_row = env.constraint(splat_key).unwrap();
    let mul_row = env.constraint(mul_key).unwrap();
    let fma_row = env.constraint(fma_key).unwrap();
    let hsum_row = env.constraint(hsum_key).unwrap();

    let gpr_class = fa_row.operands[0].class;
    let vec128_class = load32_row.operands[1].class;
    let vec256_class = load256_row.operands[1].class;
    let u128_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());
    let u256_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 256).unwrap());

    let slot_splat = LocalStorageSlotId::Structural {
        operation: OperationId::new(1).unwrap(),
        place: PlaceId::new(1).unwrap(),
    };
    let slot_mul = LocalStorageSlotId::Structural {
        operation: OperationId::new(2).unwrap(),
        place: PlaceId::new(2).unwrap(),
    };
    let slot_fma = LocalStorageSlotId::Structural {
        operation: OperationId::new(3).unwrap(),
        place: PlaceId::new(3).unwrap(),
    };

    let in_ptr = VirtualRegisterId(0);
    let out_ptr = VirtualRegisterId(1);
    let p_splat = VirtualRegisterId(2);
    let p_mul = VirtualRegisterId(3);
    let p_fma = VirtualRegisterId(4);
    let v_s32 = VirtualRegisterId(5);
    let v_splat = VirtualRegisterId(6);
    let v_l1 = VirtualRegisterId(7);
    let v_mul = VirtualRegisterId(8);
    let v_l2 = VirtualRegisterId(9);
    let v_l3 = VirtualRegisterId(10);
    let v_fma = VirtualRegisterId(11);
    let v_l4 = VirtualRegisterId(12);
    let v_hsum = VirtualRegisterId(13);

    let scratch = |id: VirtualRegisterId,
                   class: RegisterClassId,
                   scalar_type: ScalarType,
                   inst: u32,
                   operand: u16| VirtualRegister {
        id,
        class,
        scalar_type,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: SelectedInstructionId(inst),
            operand,
        },
        definition_site: None,
        entry_fixed_view: None,
    };

    let vregs = vec![
        VirtualRegister {
            id: in_ptr,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: out_ptr,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(2).unwrap(),
                parameter_index: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        scratch(p_splat, gpr_class, i64_ty(), 0, 0),
        scratch(p_mul, gpr_class, i64_ty(), 1, 0),
        scratch(p_fma, gpr_class, i64_ty(), 2, 0),
        scratch(v_s32, vec128_class, u128_ty, 3, 1),
        scratch(v_splat, vec256_class, u256_ty, 4, 1),
        scratch(v_l1, vec256_class, u256_ty, 6, 1),
        scratch(v_mul, vec256_class, u256_ty, 7, 2),
        scratch(v_l2, vec256_class, u256_ty, 9, 1),
        scratch(v_l3, vec256_class, u256_ty, 10, 1),
        scratch(v_fma, vec256_class, u256_ty, 11, 3),
        scratch(v_l4, vec256_class, u256_ty, 13, 1),
        scratch(v_hsum, vec128_class, u128_ty, 14, 1),
    ];

    let mk = |id: u32,
              kind: SelectedInstructionKind,
              constraint: register_model::RegisterConstraintKey,
              row: &RegisterInstructionConstraint,
              ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint,
        operands: ops
            .iter()
            .enumerate()
            .map(|(i, &v)| op_from(row, i, v))
            .collect(),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let insts = vec![
        mk(
            0,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_splat),
                byte_offset: 0,
            },
            fa_key,
            fa_row,
            &[p_splat],
        ),
        mk(
            1,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_mul),
                byte_offset: 0,
            },
            fa_key,
            fa_row,
            &[p_mul],
        ),
        mk(
            2,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_fma),
                byte_offset: 0,
            },
            fa_key,
            fa_row,
            &[p_fma],
        ),
        mk(
            3,
            SelectedInstructionKind::PackedLoad32ZeroExtend { byte_offset: 0 },
            load32_key,
            load32_row,
            &[in_ptr, v_s32],
        ),
        mk(
            4,
            SelectedInstructionKind::PackedSplatF32x8Reg,
            splat_key,
            splat_row,
            &[v_s32, v_splat],
        ),
        mk(
            5,
            SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
            store256_key,
            store256_row,
            &[p_splat, v_splat],
        ),
        mk(
            6,
            SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
            load256_key,
            load256_row,
            &[p_splat, v_l1],
        ),
        mk(
            7,
            SelectedInstructionKind::PackedMulF32x8Reg,
            mul_key,
            mul_row,
            &[v_l1, v_l1, v_mul],
        ),
        mk(
            8,
            SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
            store256_key,
            store256_row,
            &[p_mul, v_mul],
        ),
        mk(
            9,
            SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
            load256_key,
            load256_row,
            &[p_mul, v_l2],
        ),
        mk(
            10,
            SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
            load256_key,
            load256_row,
            &[p_splat, v_l3],
        ),
        mk(
            11,
            SelectedInstructionKind::PackedFmaF32x8Reg,
            fma_key,
            fma_row,
            &[v_l2, v_l3, v_l3, v_fma],
        ),
        mk(
            12,
            SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
            store256_key,
            store256_row,
            &[p_fma, v_fma],
        ),
        mk(
            13,
            SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
            load256_key,
            load256_row,
            &[p_fma, v_l4],
        ),
        mk(
            14,
            SelectedInstructionKind::PackedHsumF32x8ToF32Reg,
            hsum_key,
            hsum_row,
            &[v_l4, v_hsum],
        ),
        mk(
            15,
            SelectedInstructionKind::PackedStore32 { byte_offset: 0 },
            store32_key,
            store32_row,
            &[out_ptr, v_hsum],
        ),
    ];

    let slots = vec![
        SelectedLocalStorageSlot {
            id: slot_splat,
            byte_size: 32,
            alignment: 32,
        },
        SelectedLocalStorageSlot {
            id: slot_mul,
            byte_size: 32,
            alignment: 32,
        },
        SelectedLocalStorageSlot {
            id: slot_fma,
            byte_size: 32,
            alignment: 32,
        },
    ];

    let mut func = base_function(slots, vregs, insts, SelectedInstructionId(16), ret_key);
    promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

    let kinds: Vec<SelectedInstructionKind> =
        func.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert!(
        !kinds.iter().any(|k| matches!(
            k,
            SelectedInstructionKind::PackedLoad256 { .. }
                | SelectedInstructionKind::PackedStore256 { .. }
                | SelectedInstructionKind::PackedCopy256Reg
        )),
        "expected zero local 256-bit loads/stores/copies, got {kinds:?}"
    );
    assert!(kinds.contains(&SelectedInstructionKind::PackedSplatF32x8Reg));
    assert!(kinds.contains(&SelectedInstructionKind::PackedMulF32x8Reg));
    assert!(kinds.contains(&SelectedInstructionKind::PackedFmaF32x8Reg));
    assert!(kinds.contains(&SelectedInstructionKind::PackedHsumF32x8ToF32Reg));
    assert_eq!(kinds.last(), Some(&SelectedInstructionKind::VZeroUpper));
}

#[test]
fn promotes_vec256_loop_carried_accumulator_with_4x8_byte_copy_backedge() {
    use register_model::RegisterClassId;
    use selected_instructions::{SelectedBlocks, SelectedSuccessor, SelectedSuccessorRole};
    use semantic_vocabulary::{OperationId, PlaceId};

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::windows_x64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let load64_key = keys.load64.unwrap();
    let store_key = keys.store.unwrap();
    let load256_key = keys.packed_load_256.unwrap();
    let store256_key = keys.packed_store_256.unwrap();
    let fma_key = keys.packed_fma_f32x8_reg.unwrap();
    let jump_key = keys.jump;
    let br_key = keys.conditional_branch;
    let ret_key = keys.return_unit;

    let fa_row = env.constraint(fa_key).unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let load256_row = env.constraint(load256_key).unwrap();
    let store256_row = env.constraint(store256_key).unwrap();
    let fma_row = env.constraint(fma_key).unwrap();
    let br_row = env.constraint(br_key).unwrap();

    let gpr_class = fa_row.operands[0].class;
    let vec256_class = load256_row.operands[1].class;
    let u256_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 256).unwrap());

    let acc_slot = LocalStorageSlotId::StructuralBlockParameter {
        block: BlockId::new(2).unwrap(),
        place: PlaceId::new(1).unwrap(),
    };
    let next_slot = LocalStorageSlotId::Structural {
        operation: OperationId::new(1).unwrap(),
        place: PlaceId::new(2).unwrap(),
    };

    let init_ptr = VirtualRegisterId(0);
    let cond = VirtualRegisterId(1);
    let out_ptr = VirtualRegisterId(2);
    let p_acc_entry = VirtualRegisterId(3);
    let v_init = VirtualRegisterId(4);
    let p_acc_body = VirtualRegisterId(5);
    let p_next_body = VirtualRegisterId(6);
    let v_acc = VirtualRegisterId(7);
    let v_next = VirtualRegisterId(8);
    let q0 = VirtualRegisterId(9);
    let q1 = VirtualRegisterId(10);
    let q2 = VirtualRegisterId(11);
    let q3 = VirtualRegisterId(12);
    let p_acc_exit = VirtualRegisterId(13);
    let e0 = VirtualRegisterId(14);

    let scratch = |id: VirtualRegisterId,
                   class: RegisterClassId,
                   scalar_type: ScalarType,
                   inst: u32,
                   operand: u16| VirtualRegister {
        id,
        class,
        scalar_type,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: SelectedInstructionId(inst),
            operand,
        },
        definition_site: None,
        entry_fixed_view: None,
    };

    let vregs = vec![
        VirtualRegister {
            id: init_ptr,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: cond,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(2).unwrap(),
                parameter_index: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: out_ptr,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(3).unwrap(),
                parameter_index: 2,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        scratch(p_acc_entry, gpr_class, i64_ty(), 0, 0),
        scratch(v_init, vec256_class, u256_ty, 1, 1),
        scratch(p_acc_body, gpr_class, i64_ty(), 10, 0),
        scratch(p_next_body, gpr_class, i64_ty(), 11, 0),
        scratch(v_acc, vec256_class, u256_ty, 12, 1),
        scratch(v_next, vec256_class, u256_ty, 13, 3),
        scratch(q0, gpr_class, i64_ty(), 15, 1),
        scratch(q1, gpr_class, i64_ty(), 17, 1),
        scratch(q2, gpr_class, i64_ty(), 19, 1),
        scratch(q3, gpr_class, i64_ty(), 21, 1),
        scratch(p_acc_exit, gpr_class, i64_ty(), 30, 0),
        scratch(e0, gpr_class, i64_ty(), 31, 1),
    ];

    let mk = |id: u32,
              kind: SelectedInstructionKind,
              constraint: register_model::RegisterConstraintKey,
              row: &RegisterInstructionConstraint,
              ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint,
        operands: ops
            .iter()
            .enumerate()
            .map(|(i, &v)| op_from(row, i, v))
            .collect(),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let mk_jump = |id: u32, target: u32, src_blk: u64, edge: u64| SelectedTerminator::Jump {
        instruction: SelectedInstruction {
            id: SelectedInstructionId(id),
            kind: SelectedInstructionKind::Jump,
            constraint: jump_key,
            operands: vec![],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        successor: SelectedSuccessor {
            block: SelectedBlockId(target),
            role: SelectedSuccessorRole::Semantic,
            source_target: BlockId::new(src_blk).unwrap(),
            psi_edge: Some(EdgeId::new(edge).unwrap()),
            structural_case: None,
            bindings: vec![],
            structural_bindings: vec![],
            work: vec![],
        },
    };

    let mut func = base_function(
        vec![
            SelectedLocalStorageSlot {
                id: acc_slot,
                byte_size: 32,
                alignment: 32,
            },
            SelectedLocalStorageSlot {
                id: next_slot,
                byte_size: 32,
                alignment: 32,
            },
        ],
        vregs,
        vec![],
        SelectedInstructionId(99),
        ret_key,
    );
    func.blocks = SelectedBlocks::from(vec![
        // Block 0 (entry): load init -> store acc_slot -> jump header (Block 1)
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![
                mk(
                    0,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(acc_slot),
                        byte_offset: 0,
                    },
                    fa_key,
                    fa_row,
                    &[p_acc_entry],
                ),
                mk(
                    1,
                    SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
                    load256_key,
                    load256_row,
                    &[init_ptr, v_init],
                ),
                mk(
                    2,
                    SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
                    store256_key,
                    store256_row,
                    &[p_acc_entry, v_init],
                ),
            ],
            terminator: mk_jump(3, 1, 2, 1),
        },
        // Block 1 (loop header): branch cond -> body (Block 2) or exit (Block 3)
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(4),
                    kind: SelectedInstructionKind::ConditionalBranchNonZero,
                    constraint: br_key,
                    operands: vec![],
                    implicit_uses: br_row.implicit_uses.clone(),
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                when_nonzero: SelectedSuccessor {
                    block: SelectedBlockId(2),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(3).unwrap(),
                    psi_edge: Some(EdgeId::new(2).unwrap()),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
                when_zero: SelectedSuccessor {
                    block: SelectedBlockId(3),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(4).unwrap(),
                    psi_edge: Some(EdgeId::new(3).unwrap()),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
            },
        },
        // Block 2 (body): fma(acc_slot, acc_slot, acc_slot) -> next_slot,
        //                 4x8-byte copy next_slot -> acc_slot, jump header (Block 1)
        SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: vec![
                mk(
                    10,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(acc_slot),
                        byte_offset: 0,
                    },
                    fa_key,
                    fa_row,
                    &[p_acc_body],
                ),
                mk(
                    11,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(next_slot),
                        byte_offset: 0,
                    },
                    fa_key,
                    fa_row,
                    &[p_next_body],
                ),
                mk(
                    12,
                    SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
                    load256_key,
                    load256_row,
                    &[p_acc_body, v_acc],
                ),
                mk(
                    13,
                    SelectedInstructionKind::PackedFmaF32x8Reg,
                    fma_key,
                    fma_row,
                    &[v_acc, v_acc, v_acc, v_next],
                ),
                mk(
                    14,
                    SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
                    store256_key,
                    store256_row,
                    &[p_next_body, v_next],
                ),
                mk(
                    15,
                    SelectedInstructionKind::Load64 { byte_offset: 0 },
                    load64_key,
                    load64_row,
                    &[p_next_body, q0],
                ),
                mk(
                    16,
                    SelectedInstructionKind::Store {
                        byte_offset: 0,
                        byte_size: 8,
                    },
                    store_key,
                    store_row,
                    &[p_acc_body, q0],
                ),
                mk(
                    17,
                    SelectedInstructionKind::Load64 { byte_offset: 8 },
                    load64_key,
                    load64_row,
                    &[p_next_body, q1],
                ),
                mk(
                    18,
                    SelectedInstructionKind::Store {
                        byte_offset: 8,
                        byte_size: 8,
                    },
                    store_key,
                    store_row,
                    &[p_acc_body, q1],
                ),
                mk(
                    19,
                    SelectedInstructionKind::Load64 { byte_offset: 16 },
                    load64_key,
                    load64_row,
                    &[p_next_body, q2],
                ),
                mk(
                    20,
                    SelectedInstructionKind::Store {
                        byte_offset: 16,
                        byte_size: 8,
                    },
                    store_key,
                    store_row,
                    &[p_acc_body, q2],
                ),
                mk(
                    21,
                    SelectedInstructionKind::Load64 { byte_offset: 24 },
                    load64_key,
                    load64_row,
                    &[p_next_body, q3],
                ),
                mk(
                    22,
                    SelectedInstructionKind::Store {
                        byte_offset: 24,
                        byte_size: 8,
                    },
                    store_key,
                    store_row,
                    &[p_acc_body, q3],
                ),
            ],
            terminator: mk_jump(23, 1, 2, 4),
        },
        // Block 3 (exit): read first qword of acc_slot and store to out_ptr
        SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
            instructions: vec![
                mk(
                    30,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(acc_slot),
                        byte_offset: 0,
                    },
                    fa_key,
                    fa_row,
                    &[p_acc_exit],
                ),
                mk(
                    31,
                    SelectedInstructionKind::Load64 { byte_offset: 0 },
                    load64_key,
                    load64_row,
                    &[p_acc_exit, e0],
                ),
                mk(
                    32,
                    SelectedInstructionKind::Store {
                        byte_offset: 0,
                        byte_size: 8,
                    },
                    store_key,
                    store_row,
                    &[out_ptr, e0],
                ),
            ],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(33),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: ret_key,
                    operands: vec![],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(9).unwrap(),
            },
        },
    ]);

    promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

    // Header (Block 1) must receive a VECTOR256 BlockParameter with u256 scalar type.
    let header_vec256_params: Vec<_> = func
        .virtual_registers
        .iter()
        .filter(|r| {
            r.class == vec256_class
                && r.scalar_type == u256_ty
                && matches!(
                    r.origin,
                    VirtualRegisterOrigin::BlockParameter { block, .. }
                        if block == SelectedBlockId(1)
                )
        })
        .collect();
    assert_eq!(
        header_vec256_params.len(),
        1,
        "expected 1 VECTOR256 BlockParameter on loop header"
    );

    // Loop body (Block 2) must have ZERO loads and ZERO stores — only PackedFmaF32x8Reg!
    let body_kinds: Vec<SelectedInstructionKind> =
        func.blocks[2].instructions.iter().map(|i| i.kind).collect();
    assert!(
        body_kinds.contains(&SelectedInstructionKind::PackedFmaF32x8Reg),
        "body must retain PackedFmaF32x8Reg: {body_kinds:?}"
    );
    assert!(
        !body_kinds.iter().any(|k| matches!(
            k,
            SelectedInstructionKind::PackedLoad256 { .. }
                | SelectedInstructionKind::PackedStore256 { .. }
                | SelectedInstructionKind::Load64 { .. }
                | SelectedInstructionKind::Store { .. }
        )),
        "expected zero memory ops in promoted loop body, got {body_kinds:?}"
    );

    // Exit block (Block 3) must flush acc_slot via PackedStore256 before its Load64.
    let exit_kinds: Vec<SelectedInstructionKind> =
        func.blocks[3].instructions.iter().map(|i| i.kind).collect();
    let flush_pos = exit_kinds
        .iter()
        .position(|k| matches!(k, SelectedInstructionKind::PackedStore256 { .. }))
        .expect("exit block must flush acc_slot before raw Load64");
    let load_pos = exit_kinds
        .iter()
        .position(|k| matches!(k, SelectedInstructionKind::Load64 { .. }))
        .expect("exit block must keep Load64");
    assert!(
        flush_pos < load_pos,
        "flush must precede Load64 in exit block"
    );
}

#[test]
fn aarch64_float_bits_stay_float64_while_scalar_ops_bridge_via_packed_gpr_transfers() {
    use selected_instructions::{IeeeFloatArithmeticForm, IeeeFloatArithmeticOperation};
    use semantic_vocabulary::IeeeFloatFormat;

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let float_bin_key = keys.ieee_float_arithmetic.unwrap();
    let bits_to_f64_key = keys.bits_to_float64.unwrap();
    let ret_key = keys.return_float.first().copied().unwrap();
    let float_bin_row = env.constraint(float_bin_key).unwrap();
    let bits_to_f64_row = env.constraint(bits_to_f64_key).unwrap();
    let ret_row = env.constraint(ret_key).unwrap();

    let gpr_class = float_bin_row.operands[0].class;
    let f64_class = bits_to_f64_row.operands[1].class;
    let f64_ty = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);

    let a = VirtualRegisterId(0);
    let b = VirtualRegisterId(1);
    let prod = VirtualRegisterId(2);
    let sum = VirtualRegisterId(3);
    let ret_f64 = VirtualRegisterId(4);

    let mk_param = |id: VirtualRegisterId, idx: usize| VirtualRegister {
        id,
        scalar_type: f64_ty,
        class: gpr_class,
        origin: VirtualRegisterOrigin::EntryParameter {
            parameter_index: idx,
            source_value: ValueId::new((idx as u64) + 1).unwrap(),
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let mk_res = |id: VirtualRegisterId, class, inst: u32, sv: u64| VirtualRegister {
        id,
        scalar_type: f64_ty,
        class,
        origin: VirtualRegisterOrigin::InstructionResult {
            instruction: SelectedInstructionId(inst),
            source_value: ValueId::new(sv).unwrap(),
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let vregs = vec![
        mk_param(a, 0),
        mk_param(b, 1),
        mk_res(prod, gpr_class, 0, 3),
        mk_res(sum, gpr_class, 1, 4),
        mk_res(ret_f64, f64_class, 2, 5),
    ];

    let mk = |id: u32,
              kind: SelectedInstructionKind,
              constraint: register_model::RegisterConstraintKey,
              row: &RegisterInstructionConstraint,
              ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint,
        operands: ops
            .iter()
            .enumerate()
            .map(|(i, &v)| op_from(row, i, v))
            .collect(),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let mul_form = IeeeFloatArithmeticForm {
        format: IeeeFloatFormat::Binary64,
        operation: IeeeFloatArithmeticOperation::Multiply,
    };
    let add_form = IeeeFloatArithmeticForm {
        format: IeeeFloatFormat::Binary64,
        operation: IeeeFloatArithmeticOperation::Add,
    };

    let insts = vec![
        mk(
            0,
            SelectedInstructionKind::NearestIeeeFloatArithmetic { form: mul_form },
            float_bin_key,
            float_bin_row,
            &[a, b, prod],
        ),
        mk(
            1,
            SelectedInstructionKind::NearestIeeeFloatArithmetic { form: add_form },
            float_bin_key,
            float_bin_row,
            &[prod, b, sum],
        ),
        mk(
            2,
            SelectedInstructionKind::BitsToFloat64,
            bits_to_f64_key,
            bits_to_f64_row,
            &[sum, ret_f64],
        ),
    ];

    let mut func = base_function(vec![], vregs, insts, SelectedInstructionId(3), ret_key);
    let mut ret_ops = make_test_return_operands(ret_row, ret_f64);
    if let SelectedTerminator::Return { instruction, .. } = &mut func.blocks[0].terminator {
        instruction.kind = SelectedInstructionKind::ReturnScalar;
        instruction.operands = std::mem::take(&mut ret_ops);
        instruction.implicit_uses = ret_row.implicit_uses.clone();
        instruction.implicit_defs = ret_row.implicit_defs.clone();
        instruction.clobbers = ret_row.clobbers.clone();
    }

    promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

    let kinds: Vec<SelectedInstructionKind> =
        func.blocks[0].instructions.iter().map(|i| i.kind).collect();
    let binary_count = kinds
        .iter()
        .filter(|k| matches!(k, SelectedInstructionKind::ScalarFloatBinaryReg { .. }))
        .count();
    assert_eq!(binary_count, 2, "both float ops must promote: {kinds:?}");
    // Only the final `sum` needs `PackedToGpr64` for `BitsToFloat64`; `prod` stays in VECTOR128.
    let to_gpr_count = kinds
        .iter()
        .filter(|k| matches!(k, SelectedInstructionKind::PackedToGpr64))
        .count();
    assert_eq!(
        to_gpr_count, 1,
        "expected 1 PackedToGpr64 at exit: {kinds:?}"
    );
    assert!(
        kinds.contains(&SelectedInstructionKind::BitsToFloat64),
        "BitsToFloat64 must stay on FLOAT64: {kinds:?}"
    );
}

fn make_test_return_operands(
    ret_row: &RegisterInstructionConstraint,
    ret_vreg: VirtualRegisterId,
) -> Vec<SelectedOperand> {
    ret_row
        .operands
        .iter()
        .map(|c| SelectedOperand {
            operand: c.operand,
            virtual_register: ret_vreg,
            access: c.access,
            class: c.class,
            fixed_view: c.fixed_view,
            tied_to: c.tied_to,
            early_clobber: c.early_clobber,
        })
        .collect()
}

#[test]
fn aarch64_scalar_f64_loop_promotes_to_neon_hoists_constants_and_lowers_constant_codec_store() {
    use super::{ValueBinding, ValueDefinitionSite};
    use selected_instructions::{
        IeeeFloatArithmeticForm, IeeeFloatArithmeticOperation, SelectedInstructionProvenanceData,
        SelectedLocalStorageSlot, SelectedSuccessor, SelectedSuccessorRole, SelectedValueBinding,
        SelectedValueTransport,
    };
    use semantic_vocabulary::{IeeeFloatFormat, OperationId, PlaceId};

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let mat_key = keys.materialize_i64;
    let load64_key = keys.load64.unwrap();
    let store_key = keys.store.unwrap();
    let fa_key = keys.frame_address.unwrap();
    let store_encoded_key = keys.store_encoded_scalar.unwrap();
    let float_bin_key = keys.ieee_float_arithmetic.unwrap();
    let cmp0_key = keys.compare_i64_zero;
    let br_nz_key = keys.conditional_branch;
    let jump_key = keys.jump;
    let ret_key = keys.return_unit;

    let mat_row = env.constraint(mat_key).unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let fa_row = env.constraint(fa_key).unwrap();
    let store_encoded_row = env.constraint(store_encoded_key).unwrap();
    let float_bin_row = env.constraint(float_bin_key).unwrap();
    let cmp0_row = env.constraint(cmp0_key).unwrap();
    let br_nz_row = env.constraint(br_nz_key).unwrap();
    let ret_row = env.constraint(ret_key).unwrap();

    let gpr_class = mat_row.operands[0].class;
    let f64_ty = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);

    let ref_slot = LocalStorageSlotId::StructuralBlockParameter {
        block: BlockId::new(3).unwrap(),
        place: PlaceId::new(1).unwrap(),
    };
    let slots = vec![SelectedLocalStorageSlot {
        id: ref_slot,
        byte_size: 16,
        alignment: 8,
    }];

    let x_ptr = VirtualRegisterId(0);
    let y_ptr = VirtualRegisterId(1);
    let cond = VirtualRegisterId(2);
    let out_ptr = VirtualRegisterId(3);
    let acc_init = VirtualRegisterId(4);
    let acc_param = VirtualRegisterId(5);
    let v_gpr = VirtualRegisterId(6);
    let c_half = VirtualRegisterId(7);
    let prod = VirtualRegisterId(8);
    let next_acc = VirtualRegisterId(9);
    let codec_val = VirtualRegisterId(10);
    let ref_fa = VirtualRegisterId(11);
    let ref_addr = VirtualRegisterId(12);
    let ref_codec = VirtualRegisterId(13);
    let sc0 = VirtualRegisterId(14);
    let sc1 = VirtualRegisterId(15);
    let sc2 = VirtualRegisterId(16);
    let ref_fa_b2 = VirtualRegisterId(17);

    let entry_param = |id, idx, ty, sv| VirtualRegister {
        id,
        scalar_type: ty,
        class: gpr_class,
        origin: VirtualRegisterOrigin::EntryParameter {
            parameter_index: idx,
            source_value: ValueId::new(sv).unwrap(),
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let scratch = |id, ty, inst, op| VirtualRegister {
        id,
        scalar_type: ty,
        class: gpr_class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: SelectedInstructionId(inst),
            operand: op,
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let res = |id, ty, inst, sv| VirtualRegister {
        id,
        scalar_type: ty,
        class: gpr_class,
        origin: VirtualRegisterOrigin::InstructionResult {
            instruction: SelectedInstructionId(inst),
            source_value: ValueId::new(sv).unwrap(),
        },
        definition_site: None,
        entry_fixed_view: None,
    };

    let vregs = vec![
        entry_param(x_ptr, 0, i64_ty(), 1),
        entry_param(y_ptr, 1, i64_ty(), 2),
        entry_param(cond, 2, i64_ty(), 3),
        entry_param(out_ptr, 3, i64_ty(), 4),
        res(acc_init, f64_ty, 0, 5),
        VirtualRegister {
            id: acc_param,
            scalar_type: f64_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::BlockParameter {
                source_value: ValueId::new(6).unwrap(),
                block: SelectedBlockId(1),
                parameter_index: 0,
            },
            definition_site: Some(ValueDefinitionSite::BlockParameter {
                block: BlockId::new(2).unwrap(),
                position: 0,
            }),
            entry_fixed_view: None,
        },
        res(v_gpr, f64_ty, 10, 7),
        res(c_half, f64_ty, 11, 8),
        res(prod, f64_ty, 12, 9),
        res(next_acc, f64_ty, 13, 10),
        res(codec_val, i64_ty(), 14, 11),
        scratch(ref_fa, i64_ty(), 20, 0),
        scratch(ref_addr, i64_ty(), 21, 1),
        scratch(ref_codec, i64_ty(), 22, 1),
        scratch(sc0, i64_ty(), 23, 3),
        scratch(sc1, i64_ty(), 23, 4),
        scratch(sc2, i64_ty(), 23, 5),
        scratch(ref_fa_b2, i64_ty(), 15, 0),
    ];

    let mk = |id: u32,
              kind: SelectedInstructionKind,
              constraint: register_model::RegisterConstraintKey,
              row: &RegisterInstructionConstraint,
              ops: &[VirtualRegisterId],
              prov: SelectedInstructionProvenance| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint,
        operands: ops
            .iter()
            .enumerate()
            .map(|(i, &v)| op_from(row, i, v))
            .collect(),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance: prov,
    };

    let mul_form = IeeeFloatArithmeticForm {
        format: IeeeFloatFormat::Binary64,
        operation: IeeeFloatArithmeticOperation::Multiply,
    };
    let add_form = IeeeFloatArithmeticForm {
        format: IeeeFloatFormat::Binary64,
        operation: IeeeFloatArithmeticOperation::Add,
    };

    let op_prov = |op_id: u64| {
        SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
            operations: vec![OperationId::new(op_id).unwrap()],
            ..Default::default()
        })
    };

    let jump_to =
        |id: u32, target: u32, src_blk: u64, edge: u64, role: SelectedSuccessorRole, bindings| {
            SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(id),
                    kind: SelectedInstructionKind::Jump,
                    constraint: jump_key,
                    operands: vec![],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                successor: SelectedSuccessor {
                    block: SelectedBlockId(target),
                    role,
                    source_target: BlockId::new(src_blk).unwrap(),
                    psi_edge: Some(EdgeId::new(edge).unwrap()),
                    structural_case: None,
                    bindings,
                    structural_bindings: vec![],
                    work: vec![],
                },
            }
        };

    let binding = |arg, sv| SelectedValueBinding {
        semantic: ValueBinding {
            argument: ValueId::new(sv).unwrap(),
            parameter: ValueId::new(6).unwrap(),
            scalar_type: f64_ty,
        },
        transport: SelectedValueTransport::Registers {
            argument: arg,
            parameter: acc_param,
        },
    };

    let mut func = base_function(slots, vregs, vec![], SelectedInstructionId(99), ret_key);
    func.blocks = vec![
        // Block 0 (entry/preheader): materialize acc_init = 0.0 -> jump header(Block 1)
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![mk(
                0,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(0),
                },
                mat_key,
                mat_row,
                &[acc_init],
                SelectedInstructionProvenance::default(),
            )],
            terminator: jump_to(
                1,
                1,
                2,
                1,
                SelectedSuccessorRole::Semantic,
                vec![binding(acc_init, 5)],
            ),
        },
        // Block 1 (header): cmp0 cond, cond ? Block 2 : Block 4
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![mk(
                2,
                SelectedInstructionKind::CompareI64Zero,
                cmp0_key,
                cmp0_row,
                &[cond],
                SelectedInstructionProvenance::default(),
            )],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::ConditionalBranchNonZero,
                    constraint: br_nz_key,
                    operands: vec![],
                    implicit_uses: br_nz_row.implicit_uses.clone(),
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                when_nonzero: SelectedSuccessor {
                    block: SelectedBlockId(2),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(3).unwrap(),
                    psi_edge: Some(EdgeId::new(2).unwrap()),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
                when_zero: SelectedSuccessor {
                    block: SelectedBlockId(4),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(5).unwrap(),
                    psi_edge: Some(EdgeId::new(3).unwrap()),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
            },
        },
        // Block 2 (body + EdgeTransfer): load x[i] (with operation provenance), multiply 0.5,
        // add acc, store (y_ptr, 0x208) into StructuralBlockParameter slot, jump Block 3.
        SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::EdgeTransfer {
                edge: EdgeId::new(4).unwrap(),
                target: BlockId::new(4).unwrap(),
            },
            instructions: vec![
                mk(
                    10,
                    SelectedInstructionKind::Load64 { byte_offset: 0 },
                    load64_key,
                    load64_row,
                    &[x_ptr, v_gpr],
                    op_prov(10),
                ),
                mk(
                    11,
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(0x3fe0_0000_0000_0000),
                    },
                    mat_key,
                    mat_row,
                    &[c_half],
                    SelectedInstructionProvenance::default(),
                ),
                mk(
                    12,
                    SelectedInstructionKind::NearestIeeeFloatArithmetic { form: mul_form },
                    float_bin_key,
                    float_bin_row,
                    &[v_gpr, c_half, prod],
                    SelectedInstructionProvenance::default(),
                ),
                mk(
                    13,
                    SelectedInstructionKind::NearestIeeeFloatArithmetic { form: add_form },
                    float_bin_key,
                    float_bin_row,
                    &[prod, acc_param, next_acc],
                    SelectedInstructionProvenance::default(),
                ),
                mk(
                    14,
                    SelectedInstructionKind::MaterializeI64 {
                        value: IntegerValue::Unsigned(0x208),
                    },
                    mat_key,
                    mat_row,
                    &[codec_val],
                    SelectedInstructionProvenance::default(),
                ),
                mk(
                    15,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(ref_slot),
                        byte_offset: 0,
                    },
                    fa_key,
                    fa_row,
                    &[ref_fa_b2],
                    SelectedInstructionProvenance::default(),
                ),
                mk(
                    16,
                    SelectedInstructionKind::Store {
                        byte_offset: 0,
                        byte_size: 8,
                    },
                    store_key,
                    store_row,
                    &[ref_fa_b2, y_ptr],
                    SelectedInstructionProvenance::default(),
                ),
                mk(
                    17,
                    SelectedInstructionKind::Store {
                        byte_offset: 8,
                        byte_size: 8,
                    },
                    store_key,
                    store_row,
                    &[ref_fa_b2, codec_val],
                    SelectedInstructionProvenance::default(),
                ),
            ],
            terminator: jump_to(
                18,
                3,
                4,
                4,
                SelectedSuccessorRole::EdgeTransferContinuation,
                vec![],
            ),
        },
        // Block 3 (body store): load (addr, codec) from StructuralBlockParameter slot,
        // execute StoreEncodedScalar, loop back to Block 1.
        SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
            instructions: vec![
                mk(
                    20,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(ref_slot),
                        byte_offset: 0,
                    },
                    fa_key,
                    fa_row,
                    &[ref_fa],
                    SelectedInstructionProvenance::default(),
                ),
                mk(
                    21,
                    SelectedInstructionKind::Load64 { byte_offset: 0 },
                    load64_key,
                    load64_row,
                    &[ref_fa, ref_addr],
                    op_prov(21),
                ),
                mk(
                    22,
                    SelectedInstructionKind::Load64 { byte_offset: 8 },
                    load64_key,
                    load64_row,
                    &[ref_fa, ref_codec],
                    op_prov(22),
                ),
                mk(
                    23,
                    SelectedInstructionKind::StoreEncodedScalar,
                    store_encoded_key,
                    store_encoded_row,
                    &[ref_addr, ref_codec, next_acc, sc0, sc1, sc2],
                    op_prov(23),
                ),
            ],
            terminator: jump_to(
                24,
                1,
                2,
                5,
                SelectedSuccessorRole::Semantic,
                vec![binding(next_acc, 10)],
            ),
        },
        // Block 4 (exit): store final acc_param and return
        SelectedBlock {
            id: SelectedBlockId(4),
            origin: SelectedBlockOrigin::Source(BlockId::new(5).unwrap()),
            instructions: vec![mk(
                30,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                keys.store.unwrap(),
                env.constraint(keys.store.unwrap()).unwrap(),
                &[out_ptr, acc_param],
                SelectedInstructionProvenance::default(),
            )],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(31),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: ret_key,
                    operands: vec![],
                    implicit_uses: ret_row.implicit_uses.clone(),
                    implicit_defs: ret_row.implicit_defs.clone(),
                    clobbers: ret_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(9).unwrap(),
            },
        },
    ]
    .into();

    promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

    // 1. Preheader (Block 0) must receive hoisted `0.5` MaterializeI64 + PackedFromGpr64ZeroExtend.
    let preheader_kinds: Vec<SelectedInstructionKind> =
        func.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert!(
        preheader_kinds.contains(&SelectedInstructionKind::PackedFromGpr64ZeroExtend),
        "expected PackedFromGpr64ZeroExtend hoisted to preheader: {preheader_kinds:?}"
    );
    assert!(
        func.blocks[0].instructions.iter().any(|i| matches!(
            i.kind,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(0x3fe0_0000_0000_0000)
            }
        )),
        "expected 0.5 constant hoisted to preheader: {preheader_kinds:?}"
    );

    // 2. Loop body (Blocks 2 & 3) must use PackedLoad64ZeroExtend + ScalarFloatBinaryReg + PackedStore64,
    //    with zero StoreEncodedScalar and zero PackedToGpr64 in the loop body!
    let body2_kinds: Vec<SelectedInstructionKind> =
        func.blocks[2].instructions.iter().map(|i| i.kind).collect();
    let body3_kinds: Vec<SelectedInstructionKind> =
        func.blocks[3].instructions.iter().map(|i| i.kind).collect();
    assert!(
        body2_kinds
            .iter()
            .any(|k| matches!(k, SelectedInstructionKind::PackedLoad64ZeroExtend { .. })),
        "expected PackedLoad64ZeroExtend for x[i] in block 2: {body2_kinds:?}"
    );
    assert!(
        body3_kinds
            .iter()
            .any(|k| matches!(k, SelectedInstructionKind::PackedStore64 { .. })),
        "expected StoreEncodedScalar(0x208) lowered to PackedStore64 in block 3: {body3_kinds:?}"
    );
    assert!(
        !body2_kinds
            .iter()
            .chain(body3_kinds.iter())
            .any(|k| matches!(
                k,
                SelectedInstructionKind::StoreEncodedScalar
                    | SelectedInstructionKind::PackedToGpr64
            )),
        "loop body must contain neither StoreEncodedScalar nor PackedToGpr64: b2={body2_kinds:?}, b3={body3_kinds:?}"
    );
    assert!(
        !body2_kinds.iter().any(|k| matches!(
            k,
            SelectedInstructionKind::Store64 { .. } | SelectedInstructionKind::Store { .. }
        )),
        "dead StructuralBlockParameter stores must be eliminated in block 2: {body2_kinds:?}"
    );
}

#[test]
fn cross_block_linear_jump_folds_external_load64_pair_into_packed_load128() {
    use selected_instructions::{
        SelectedLocalStorageSlot, SelectedSuccessor, SelectedSuccessorRole,
    };
    use semantic_vocabulary::{OperationId, PlaceId};

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let load64_key = keys.load64.unwrap();
    let store_key = keys.store.unwrap();
    let add_f32_key = keys.packed_add_f32x4.unwrap();
    let jump_key = keys.jump;
    let ret_key = keys.return_unit;

    let fa_row = env.constraint(fa_key).unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let add_f32_row = env.constraint(add_f32_key).unwrap();

    let gpr_class = fa_row.operands[0].class;
    let u128_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());
    let slot_a = LocalStorageSlotId::Structural {
        operation: OperationId::new(1).unwrap(),
        place: PlaceId::new(1).unwrap(),
    };
    let slot_b = LocalStorageSlotId::Structural {
        operation: OperationId::new(2).unwrap(),
        place: PlaceId::new(2).unwrap(),
    };
    let slot_out = LocalStorageSlotId::Structural {
        operation: OperationId::new(3).unwrap(),
        place: PlaceId::new(3).unwrap(),
    };
    let mk_slot = |id| SelectedLocalStorageSlot {
        id,
        byte_size: 16,
        alignment: 8,
    };
    let slots = vec![mk_slot(slot_a), mk_slot(slot_b), mk_slot(slot_out)];

    let ext_a = VirtualRegisterId(0);
    let ext_b = VirtualRegisterId(1);
    let ext_out = VirtualRegisterId(2);
    let a0 = VirtualRegisterId(3);
    let a1 = VirtualRegisterId(4);
    let b0 = VirtualRegisterId(5);
    let b1 = VirtualRegisterId(6);
    let pa = VirtualRegisterId(7);
    let pb = VirtualRegisterId(8);
    let pout = VirtualRegisterId(9);
    let o0 = VirtualRegisterId(10);
    let o1 = VirtualRegisterId(11);

    let entry = |id, idx, sv| VirtualRegister {
        id,
        scalar_type: i64_ty(),
        class: gpr_class,
        origin: VirtualRegisterOrigin::EntryParameter {
            parameter_index: idx,
            source_value: ValueId::new(sv).unwrap(),
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let scratch = |id, inst, op| VirtualRegister {
        id,
        scalar_type: i64_ty(),
        class: gpr_class,
        origin: VirtualRegisterOrigin::InstructionScratch {
            instruction: SelectedInstructionId(inst),
            operand: op,
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let _ = u128_ty;
    let vregs = vec![
        entry(ext_a, 0, 1),
        entry(ext_b, 1, 2),
        entry(ext_out, 2, 3),
        scratch(a0, 0, 1),
        scratch(a1, 1, 1),
        scratch(b0, 2, 1),
        scratch(b1, 3, 1),
        scratch(pa, 4, 0),
        scratch(pb, 7, 0),
        scratch(pout, 11, 0),
        scratch(o0, 13, 1),
        scratch(o1, 15, 1),
    ];

    let mk = |id: u32,
              kind: SelectedInstructionKind,
              constraint: register_model::RegisterConstraintKey,
              row: &RegisterInstructionConstraint,
              ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint,
        operands: ops
            .iter()
            .enumerate()
            .map(|(i, &v)| op_from(row, i, v))
            .collect(),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let mut func = base_function(slots, vregs, vec![], SelectedInstructionId(99), ret_key);
    func.blocks = vec![
        // Block 0: Load64 halves from ext_a, ext_b then Jump to Block 1.
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![
                mk(
                    0,
                    SelectedInstructionKind::Load64 { byte_offset: 0 },
                    load64_key,
                    load64_row,
                    &[ext_a, a0],
                ),
                mk(
                    1,
                    SelectedInstructionKind::Load64 { byte_offset: 8 },
                    load64_key,
                    load64_row,
                    &[ext_a, a1],
                ),
                mk(
                    2,
                    SelectedInstructionKind::Load64 { byte_offset: 0 },
                    load64_key,
                    load64_row,
                    &[ext_b, b0],
                ),
                mk(
                    3,
                    SelectedInstructionKind::Load64 { byte_offset: 8 },
                    load64_key,
                    load64_row,
                    &[ext_b, b1],
                ),
            ],
            terminator: SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(100),
                    kind: SelectedInstructionKind::Jump,
                    constraint: jump_key,
                    operands: vec![],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                successor: SelectedSuccessor {
                    block: SelectedBlockId(1),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(2).unwrap(),
                    psi_edge: Some(EdgeId::new(1).unwrap()),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
            },
        },
        // Block 1: store halves into local slots, add_f32x4, write ext_out.
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![
                mk(
                    4,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot_a),
                        byte_offset: 0,
                    },
                    fa_key,
                    fa_row,
                    &[pa],
                ),
                mk(
                    5,
                    SelectedInstructionKind::Store {
                        byte_offset: 0,
                        byte_size: 8,
                    },
                    store_key,
                    store_row,
                    &[pa, a0],
                ),
                mk(
                    6,
                    SelectedInstructionKind::Store {
                        byte_offset: 8,
                        byte_size: 8,
                    },
                    store_key,
                    store_row,
                    &[pa, a1],
                ),
                mk(
                    7,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot_b),
                        byte_offset: 0,
                    },
                    fa_key,
                    fa_row,
                    &[pb],
                ),
                mk(
                    8,
                    SelectedInstructionKind::Store {
                        byte_offset: 0,
                        byte_size: 8,
                    },
                    store_key,
                    store_row,
                    &[pb, b0],
                ),
                mk(
                    9,
                    SelectedInstructionKind::Store {
                        byte_offset: 8,
                        byte_size: 8,
                    },
                    store_key,
                    store_row,
                    &[pb, b1],
                ),
                mk(
                    11,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot_out),
                        byte_offset: 0,
                    },
                    fa_key,
                    fa_row,
                    &[pout],
                ),
                mk(
                    12,
                    SelectedInstructionKind::PackedAddF32x4,
                    add_f32_key,
                    add_f32_row,
                    &[pa, pb, pout],
                ),
                mk(
                    13,
                    SelectedInstructionKind::Load64 { byte_offset: 0 },
                    load64_key,
                    load64_row,
                    &[pout, o0],
                ),
                mk(
                    14,
                    SelectedInstructionKind::Store {
                        byte_offset: 0,
                        byte_size: 8,
                    },
                    store_key,
                    store_row,
                    &[ext_out, o0],
                ),
                mk(
                    15,
                    SelectedInstructionKind::Load64 { byte_offset: 8 },
                    load64_key,
                    load64_row,
                    &[pout, o1],
                ),
                mk(
                    16,
                    SelectedInstructionKind::Store {
                        byte_offset: 8,
                        byte_size: 8,
                    },
                    store_key,
                    store_row,
                    &[ext_out, o1],
                ),
            ],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(17),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: ret_key,
                    operands: vec![],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(2).unwrap(),
            },
        },
    ]
    .into();

    promote_and_simplify(std::slice::from_mut(&mut func), &env).unwrap();

    let all_kinds: Vec<SelectedInstructionKind> = func
        .blocks
        .iter()
        .flat_map(|b| b.instructions.iter().map(|i| i.kind))
        .collect();
    let load128_count = all_kinds
        .iter()
        .filter(|k| matches!(k, SelectedInstructionKind::PackedLoad128 { .. }))
        .count();
    assert_eq!(
        load128_count, 2,
        "cross-block Load64 pairs must fold into 2 PackedLoad128 ops: {all_kinds:?}"
    );
    assert!(
        !all_kinds.contains(&SelectedInstructionKind::PackedFromGpr64Pair),
        "must not fall back to PackedFromGpr64Pair across Jump: {all_kinds:?}"
    );
}

#[test]
fn licm_preserves_edge_transfer_and_tied_definitions_inside_loop() {
    use crate::selected_rewrites::vector_promotion::ValueBinding;
    use selected_instructions::{
        SelectedBlocks, SelectedSuccessor, SelectedSuccessorRole, SelectedValueBinding,
        SelectedValueTransport,
    };
    use std::collections::HashSet;

    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let mat_key = keys.materialize_i64;
    let jump_key = keys.jump;
    let br_key = keys.conditional_branch;
    let ret_key = keys.return_unit;

    let mat_row = env.constraint(mat_key).unwrap();
    let br_row = env.constraint(br_key).unwrap();
    let gpr_class = mat_row.operands[0].class;

    let cond = VirtualRegisterId(0);
    let p_merge = VirtualRegisterId(1);
    let edge_arg = VirtualRegisterId(2);
    let back_arg = VirtualRegisterId(3);
    let hoisted_const = VirtualRegisterId(4);

    let vregs = vec![
        VirtualRegister {
            id: cond,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: p_merge,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::BlockParameter {
                block: SelectedBlockId(4),
                parameter_index: 0,
                source_value: ValueId::new(2).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: edge_arg,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(10),
                source_value: ValueId::new(3).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: back_arg,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(11),
                source_value: ValueId::new(4).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: hoisted_const,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(12),
                source_value: ValueId::new(5).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];

    let mk_mat = |id: u32, dst: VirtualRegisterId, val: i64| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind: SelectedInstructionKind::MaterializeI64 {
            value: IntegerValue::for_sign(IntegerSign::Signed, val as i128).unwrap(),
        },
        constraint: mat_key,
        operands: vec![op_from(mat_row, 0, dst)],
        implicit_uses: mat_row.implicit_uses.clone(),
        implicit_defs: mat_row.implicit_defs.clone(),
        clobbers: mat_row.clobbers.clone(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let mk_jump =
        |id: u32, target: u32, src_blk: u64, edge: u64, bindings: Vec<SelectedValueBinding>| {
            SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(id),
                    kind: SelectedInstructionKind::Jump,
                    constraint: jump_key,
                    operands: vec![],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                successor: SelectedSuccessor {
                    block: SelectedBlockId(target),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(src_blk).unwrap(),
                    psi_edge: Some(EdgeId::new(edge).unwrap()),
                    structural_case: None,
                    bindings,
                    structural_bindings: vec![],
                    work: vec![],
                },
            }
        };
    let binding = |arg: VirtualRegisterId, arg_sv: u64| SelectedValueBinding {
        semantic: ValueBinding {
            argument: ValueId::new(arg_sv).unwrap(),
            parameter: ValueId::new(2).unwrap(),
            scalar_type: i64_ty(),
        },
        transport: SelectedValueTransport::Registers {
            argument: arg,
            parameter: p_merge,
        },
    };

    let mut func = base_function(vec![], vregs, vec![], SelectedInstructionId(99), ret_key);
    func.blocks = SelectedBlocks::from(vec![
        // Block 0 (preheader) -> Block 1 (loop header)
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![],
            terminator: mk_jump(1, 1, 2, 1, vec![]),
        },
        // Block 1 (loop header): branch -> Block 2 (const branch) or Block 3 (alt branch)
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::ConditionalBranchNonZero,
                    constraint: br_key,
                    operands: vec![],
                    implicit_uses: br_row.implicit_uses.clone(),
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                when_nonzero: SelectedSuccessor {
                    block: SelectedBlockId(2),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(3).unwrap(),
                    psi_edge: Some(EdgeId::new(2).unwrap()),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
                when_zero: SelectedSuccessor {
                    block: SelectedBlockId(3),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(4).unwrap(),
                    psi_edge: Some(EdgeId::new(3).unwrap()),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
            },
        },
        // Block 2: defines `edge_arg` (edge-transfer arg) and `hoisted_const` (plain loop-invariant)
        SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: vec![mk_mat(10, edge_arg, 7), mk_mat(12, hoisted_const, 42)],
            terminator: mk_jump(13, 4, 5, 4, vec![binding(edge_arg, 3)]),
        },
        // Block 3: defines `back_arg` -> Block 4
        SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
            instructions: vec![mk_mat(11, back_arg, 9)],
            terminator: mk_jump(14, 4, 5, 5, vec![binding(back_arg, 4)]),
        },
        // Block 4 (merge inside loop): backedge to Block 1 or exit Block 5
        SelectedBlock {
            id: SelectedBlockId(4),
            origin: SelectedBlockOrigin::Source(BlockId::new(5).unwrap()),
            instructions: vec![],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(15),
                    kind: SelectedInstructionKind::ConditionalBranchNonZero,
                    constraint: br_key,
                    operands: vec![],
                    implicit_uses: br_row.implicit_uses.clone(),
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                when_nonzero: SelectedSuccessor {
                    block: SelectedBlockId(1),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(2).unwrap(),
                    psi_edge: Some(EdgeId::new(6).unwrap()),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
                when_zero: SelectedSuccessor {
                    block: SelectedBlockId(5),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(6).unwrap(),
                    psi_edge: Some(EdgeId::new(7).unwrap()),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
            },
        },
        // Block 5 (exit)
        SelectedBlock {
            id: SelectedBlockId(5),
            origin: SelectedBlockOrigin::Source(BlockId::new(6).unwrap()),
            instructions: vec![],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(16),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: ret_key,
                    operands: vec![],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(8).unwrap(),
            },
        },
    ]);

    let vec128_class = env
        .constraint(keys.packed_add_i16x8_reg.unwrap())
        .unwrap()
        .operands[2]
        .class;
    super::licm::hoist_loop_invariants(
        &mut func,
        &env,
        vec128_class,
        &std::collections::HashMap::new(),
        &HashSet::new(),
    );

    // Plain `hoisted_const` moves to preheader Block 0, whereas `edge_arg` must
    // stay inside Block 2 so its live range never overlaps `p_merge` in Block 4.
    let preheader_ids: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.id).collect();
    let block2_ids: Vec<_> = func.blocks[2].instructions.iter().map(|i| i.id).collect();
    assert_eq!(preheader_ids, vec![SelectedInstructionId(12)]);
    assert_eq!(block2_ids, vec![SelectedInstructionId(10)]);
}

#[test]
fn folds_boolean_branches_for_immediate_one_not_chain_and_less_or_equal() {
    use selected_instructions::{SelectedSuccessor, SelectedSuccessorRole};

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let cmp_key = keys.compare_i64;
    let cmpz_key = keys.compare_i64_zero;
    let cmp_imm_key = keys.compare_i64_immediate;
    let mat_key = keys.materialize_boolean;
    let br_key = keys.conditional_branch;
    let ret_key = keys.return_unit;

    let cmp_row = env.constraint(cmp_key).unwrap();
    let cmpz_row = env.constraint(cmpz_key).unwrap();
    let cmp_imm_row = env.constraint(cmp_imm_key).unwrap();
    let mat_row = env.constraint(mat_key).unwrap();
    let br_row = env.constraint(br_key).unwrap();
    let gpr_class = cmp_row.operands[0].class;

    let v_lhs = VirtualRegisterId(0);
    let v_rhs = VirtualRegisterId(1);
    let v_cmp = VirtualRegisterId(2);
    let v_not = VirtualRegisterId(3);
    let mk_vreg = |id: VirtualRegisterId, origin: VirtualRegisterOrigin| VirtualRegister {
        id,
        class: gpr_class,
        scalar_type: i64_ty(),
        origin,
        definition_site: None,
        entry_fixed_view: None,
    };
    let make_vregs = || {
        vec![
            mk_vreg(
                v_lhs,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
            ),
            mk_vreg(
                v_rhs,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(2).unwrap(),
                    parameter_index: 1,
                },
            ),
            mk_vreg(
                v_cmp,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(1),
                    source_value: ValueId::new(3).unwrap(),
                },
            ),
            mk_vreg(
                v_not,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(3),
                    source_value: ValueId::new(4).unwrap(),
                },
            ),
        ]
    };
    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   key: register_model::RegisterConstraintKey,
                   row: &RegisterInstructionConstraint,
                   ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: ops
            .iter()
            .enumerate()
            .map(|(i, &v)| op_from(row, i, v))
            .collect(),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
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
    let ret_block = |blk: u32, src: u64, id: u32, edge: u64| SelectedBlock {
        id: SelectedBlockId(blk),
        origin: SelectedBlockOrigin::Source(BlockId::new(src).unwrap()),
        instructions: vec![],
        terminator: SelectedTerminator::Return {
            instruction: SelectedInstruction {
                id: SelectedInstructionId(id),
                kind: SelectedInstructionKind::ReturnUnit,
                constraint: ret_key,
                operands: vec![],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            psi_return_edge: EdgeId::new(edge).unwrap(),
        },
    };

    // Case 1: CompareI64 + MaterializeBooleanI64LessOrEqual -> BooleanNot -> CompareI64Immediate(1)
    // Double inversion cancels out: `true_is_when_zero` becomes false, yielding direct
    // `ConditionalBranchI64LessThan` with swapped operands `(v_rhs, v_lhs)`.
    let mut func_swap = base_function(
        vec![],
        make_vregs(),
        vec![],
        SelectedInstructionId(20),
        ret_key,
    );
    func_swap.blocks = vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![
                mk_inst(
                    0,
                    SelectedInstructionKind::CompareI64,
                    cmp_key,
                    cmp_row,
                    &[v_lhs, v_rhs],
                ),
                mk_inst(
                    1,
                    SelectedInstructionKind::MaterializeBooleanI64LessOrEqual,
                    mat_key,
                    mat_row,
                    &[v_cmp],
                ),
                mk_inst(
                    2,
                    SelectedInstructionKind::CompareI64Zero,
                    cmpz_key,
                    cmpz_row,
                    &[v_cmp],
                ),
                mk_inst(
                    3,
                    SelectedInstructionKind::MaterializeBooleanEqual,
                    mat_key,
                    mat_row,
                    &[v_not],
                ),
                mk_inst(
                    4,
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(1),
                    },
                    cmp_imm_key,
                    cmp_imm_row,
                    &[v_not],
                ),
            ],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(5),
                    kind: SelectedInstructionKind::ConditionalBranchNonZero,
                    constraint: br_key,
                    operands: vec![],
                    implicit_uses: br_row.implicit_uses.clone(),
                    implicit_defs: vec![],
                    clobbers: br_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                when_nonzero: succ(1, 2, 1),
                when_zero: succ(2, 3, 2),
            },
        },
        ret_block(1, 2, 10, 3),
        ret_block(2, 3, 11, 4),
    ]
    .into();
    assert!(super::cleanup::fold_boolean_branches(
        &mut func_swap,
        &env,
        &std::collections::HashSet::new()
    ));
    assert_eq!(func_swap.blocks[0].instructions.len(), 1);
    assert_eq!(
        func_swap.blocks[0].instructions[0].kind,
        SelectedInstructionKind::CompareI64
    );
    assert_eq!(
        func_swap.blocks[0].instructions[0].operands[0].virtual_register,
        v_rhs
    );
    assert_eq!(
        func_swap.blocks[0].instructions[0].operands[1].virtual_register,
        v_lhs
    );
    assert_eq!(
        func_swap.blocks[0].instructions[0].operands[0].operand,
        cmp_row.operands[0].operand
    );
    assert_eq!(
        func_swap.blocks[0].instructions[0].operands[1].operand,
        cmp_row.operands[1].operand
    );
    assert!(matches!(
        func_swap.blocks[0].terminator,
        SelectedTerminator::ConditionalBranchI64LessThan {
            when_less: SelectedSuccessor {
                block: SelectedBlockId(2),
                ..
            },
            when_not_less: SelectedSuccessor {
                block: SelectedBlockId(1),
                ..
            },
            ..
        }
    ));

    // Case 2: CompareI64Immediate(15) + MaterializeBooleanU64LessOrEqual -> CompareI64Immediate(1)
    // Safe fallthrough inversion swaps `when_nonzero` and `when_zero`, bumping immediate to `16`.
    let mut func_bump = base_function(
        vec![],
        make_vregs(),
        vec![],
        SelectedInstructionId(20),
        ret_key,
    );
    func_bump.blocks = vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![
                mk_inst(
                    0,
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(15),
                    },
                    cmp_imm_key,
                    cmp_imm_row,
                    &[v_lhs],
                ),
                mk_inst(
                    1,
                    SelectedInstructionKind::MaterializeBooleanU64LessOrEqual,
                    mat_key,
                    mat_row,
                    &[v_cmp],
                ),
                mk_inst(
                    2,
                    SelectedInstructionKind::CompareI64Immediate {
                        immediate: IntegerValue::Unsigned(1),
                    },
                    cmp_imm_key,
                    cmp_imm_row,
                    &[v_cmp],
                ),
            ],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(5),
                    kind: SelectedInstructionKind::ConditionalBranchNonZero,
                    constraint: br_key,
                    operands: vec![],
                    implicit_uses: br_row.implicit_uses.clone(),
                    implicit_defs: vec![],
                    clobbers: br_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                when_nonzero: succ(1, 2, 1),
                when_zero: succ(2, 3, 2),
            },
        },
        ret_block(1, 2, 10, 3),
        ret_block(2, 3, 11, 4),
    ]
    .into();
    assert!(super::cleanup::fold_boolean_branches(
        &mut func_bump,
        &env,
        &std::collections::HashSet::new()
    ));
    assert_eq!(func_bump.blocks[0].instructions.len(), 1);
    assert_eq!(
        func_bump.blocks[0].instructions[0].kind,
        SelectedInstructionKind::CompareI64Immediate {
            immediate: IntegerValue::Unsigned(16),
        }
    );
    assert!(matches!(
        func_bump.blocks[0].terminator,
        SelectedTerminator::ConditionalBranchU64LessThan {
            when_less: SelectedSuccessor {
                block: SelectedBlockId(2),
                ..
            },
            when_not_less: SelectedSuccessor {
                block: SelectedBlockId(1),
                ..
            },
            ..
        }
    ));
}

#[test]
fn scalar_unsigned_immediate_limit_queries_target_architecture() {
    let aarch64 =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let x86_64 =
        register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
            .unwrap();

    assert!(aarch64.admits_scalar_unsigned_immediate(4095));
    assert!(!aarch64.admits_scalar_unsigned_immediate(4096));

    assert!(x86_64.admits_scalar_unsigned_immediate(4096));
    assert!(x86_64.admits_scalar_unsigned_immediate(i32::MAX as u64));
    assert!(!x86_64.admits_scalar_unsigned_immediate(i32::MAX as u64 + 1));
}

/// `ScalarFloatCompareFlags` has no explicit `Def` operand (only implicit `nzcv`),
/// so `dce_and_copy_prop` must never delete it or the float arithmetic feeding it.
/// Regression test for `#10009` miscompiling sequential AArch64 `fcmp` + `b.lo`
/// branches (e.g. `sin_f64_unchecked::reduce`).
#[test]
fn dce_preserves_scalar_float_compare_flags_before_conditional_branches() {
    use selected_instructions::{
        IeeeFloatArithmeticForm, IeeeFloatArithmeticOperation, SelectedSuccessor,
        SelectedSuccessorRole,
    };
    use semantic_vocabulary::{IeeeFloatFormat, ScalarType};

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let fcmp_flags_key = keys.scalar_float_compare_flags.unwrap();
    let fbin_key = keys.scalar_float_binary_reg.unwrap();
    let br_key = keys.conditional_branch;
    let ret_key = keys.return_unit;

    let fcmp_row = env.constraint(fcmp_flags_key).unwrap();
    let fbin_row = env.constraint(fbin_key).unwrap();
    let br_row = env.constraint(br_key).unwrap();
    let vec_class = fcmp_row.operands[0].class;

    let v_x = VirtualRegisterId(0);
    let v_k = VirtualRegisterId(1);
    let v_pi = VirtualRegisterId(2);
    let v_one = VirtualRegisterId(3);
    let v_hi = VirtualRegisterId(4);
    let v_dead = VirtualRegisterId(5);
    let f64_ty = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
    let mk_vreg = |id: VirtualRegisterId, origin: VirtualRegisterOrigin| VirtualRegister {
        id,
        class: vec_class,
        scalar_type: f64_ty,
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
        operands: ops
            .iter()
            .enumerate()
            .map(|(i, &v)| op_from(row, i, v))
            .collect(),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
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
    let br_lt =
        |id: u32, less: u32, not_less: u32| SelectedTerminator::ConditionalBranchU64LessThan {
            instruction: SelectedInstruction {
                id: SelectedInstructionId(id),
                kind: SelectedInstructionKind::ConditionalBranchU64LessThan,
                constraint: br_key,
                operands: vec![],
                implicit_uses: br_row.implicit_uses.clone(),
                implicit_defs: vec![],
                clobbers: br_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            when_less: succ(less, (less + 1) as u64, (id * 2) as u64),
            when_not_less: succ(not_less, (not_less + 1) as u64, (id * 2 + 1) as u64),
        };

    // Block 0: hi = pi * k; dead = x * pi; fcmp(k, 1.0); b.lo -> Block 2 else Block 1
    // Block 1: fcmp(hi, x); b.lo -> Block 0 (loop) else Block 2
    // Block 2: return
    let mut func = base_function(
        vec![],
        vec![
            mk_vreg(
                v_x,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
            ),
            mk_vreg(
                v_k,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(2).unwrap(),
                    parameter_index: 1,
                },
            ),
            mk_vreg(
                v_pi,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(3).unwrap(),
                    parameter_index: 2,
                },
            ),
            mk_vreg(
                v_one,
                VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(4).unwrap(),
                    parameter_index: 3,
                },
            ),
            mk_vreg(
                v_hi,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(0),
                    source_value: ValueId::new(5).unwrap(),
                },
            ),
            mk_vreg(
                v_dead,
                VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(1),
                    source_value: ValueId::new(6).unwrap(),
                },
            ),
        ],
        vec![],
        SelectedInstructionId(20),
        ret_key,
    );
    func.blocks = vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![
                mk_inst(
                    0,
                    SelectedInstructionKind::ScalarFloatBinaryReg {
                        form: IeeeFloatArithmeticForm {
                            operation: IeeeFloatArithmeticOperation::Multiply,
                            format: IeeeFloatFormat::Binary64,
                        },
                    },
                    fbin_key,
                    fbin_row,
                    &[v_pi, v_k, v_hi],
                ),
                mk_inst(
                    1,
                    SelectedInstructionKind::ScalarFloatBinaryReg {
                        form: IeeeFloatArithmeticForm {
                            operation: IeeeFloatArithmeticOperation::Multiply,
                            format: IeeeFloatFormat::Binary64,
                        },
                    },
                    fbin_key,
                    fbin_row,
                    &[v_x, v_pi, v_dead],
                ),
                mk_inst(
                    2,
                    SelectedInstructionKind::ScalarFloatCompareFlags {
                        format: IeeeFloatFormat::Binary64,
                    },
                    fcmp_flags_key,
                    fcmp_row,
                    &[v_k, v_one],
                ),
            ],
            terminator: br_lt(10, 2, 1),
        },
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![mk_inst(
                3,
                SelectedInstructionKind::ScalarFloatCompareFlags {
                    format: IeeeFloatFormat::Binary64,
                },
                fcmp_flags_key,
                fcmp_row,
                &[v_hi, v_x],
            )],
            terminator: br_lt(11, 0, 2),
        },
        SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: vec![],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(12),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: ret_key,
                    operands: vec![],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(30).unwrap(),
            },
        },
    ]
    .into();

    super::cleanup::dce_and_copy_prop(
        &mut func,
        &std::collections::HashMap::new(),
        &std::collections::HashSet::new(),
        &std::collections::HashMap::new(),
        &std::collections::HashSet::new(),
        &std::collections::HashSet::new(),
    );

    // Block 0 must keep `hi = pi * k` and `fcmp(k, 1.0)`, while dropping `dead = x * pi`.
    assert_eq!(func.blocks[0].instructions.len(), 2);
    assert_eq!(func.blocks[0].instructions[0].id, SelectedInstructionId(0));
    assert_eq!(
        func.blocks[0].instructions[1].kind,
        SelectedInstructionKind::ScalarFloatCompareFlags {
            format: IeeeFloatFormat::Binary64,
        }
    );
    // Block 1 must keep `fcmp(hi, x)`.
    assert_eq!(func.blocks[1].instructions.len(), 1);
    assert_eq!(
        func.blocks[1].instructions[0].kind,
        SelectedInstructionKind::ScalarFloatCompareFlags {
            format: IeeeFloatFormat::Binary64,
        }
    );
}

#[test]
fn dce_eliminates_dead_frame_address_and_edge_copy_by_transferring_provenance_to_block_host() {
    use operation_evidence::provenance::{PsiProvenance, WorkSettlement};
    use selected_instructions::{
        SelectedInstructionProvenanceData, SelectedSuccessor, SelectedSuccessorRole,
    };
    use semantic_vocabulary::OperationId;

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let copy_key = keys.copy_i64;
    let load128_key = keys.packed_load_128.unwrap();
    let add_reg_key = keys.packed_add_i16x8_reg.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let jump_key = keys.jump;
    let ret_key = keys.return_unit;

    let fa_row = env.constraint(fa_key).unwrap();
    let copy_row = env.constraint(copy_key).unwrap();
    let load128_row = env.constraint(load128_key).unwrap();
    let add_reg_row = env.constraint(add_reg_key).unwrap();
    let store128_row = env.constraint(store128_key).unwrap();

    let gp_class = copy_row.operands[0].class;
    let vec_class = add_reg_row.operands[2].class;
    let u128_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());

    let slot = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let op_fa = OperationId::new(10).unwrap();
    let op_cont = OperationId::new(11).unwrap();
    let folded_edge = EdgeId::new(7).unwrap();
    let ret_edge = EdgeId::new(8).unwrap();
    let b0_src = BlockId::new(1).unwrap();

    let ext_in = VirtualRegisterId(0);
    let ext_out = VirtualRegisterId(1);
    let dead_fa_ptr = VirtualRegisterId(2);
    let dead_edge_copy = VirtualRegisterId(3);
    let v_in = VirtualRegisterId(4);
    let v_sum = VirtualRegisterId(5);

    let vregs = vec![
        VirtualRegister {
            id: ext_in,
            scalar_type: i64_ty(),
            class: gp_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                parameter_index: 0,
                source_value: ValueId::new(1).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: ext_out,
            scalar_type: i64_ty(),
            class: gp_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                parameter_index: 1,
                source_value: ValueId::new(2).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: dead_fa_ptr,
            scalar_type: i64_ty(),
            class: gp_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(0),
                source_value: ValueId::new(3).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: dead_edge_copy,
            scalar_type: i64_ty(),
            class: gp_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(1),
                source_value: ValueId::new(4).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v_in,
            scalar_type: u128_ty,
            class: vec_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(2),
                source_value: ValueId::new(5).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v_sum,
            scalar_type: u128_ty,
            class: vec_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(3),
                source_value: ValueId::new(6).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];

    let mut func = base_function(
        vec![SelectedLocalStorageSlot {
            id: slot,
            byte_size: 16,
            alignment: 16,
        }],
        vregs,
        vec![],
        SelectedInstructionId(99),
        ret_key,
    );
    func.blocks = vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(b0_src),
            instructions: vec![
                // Dead FrameAddress carrying work provenance, read only by dead_edge_copy.
                SelectedInstruction {
                    id: SelectedInstructionId(0),
                    kind: SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: 0,
                    },
                    constraint: fa_key,
                    operands: vec![op_from(fa_row, 0, dead_fa_ptr)],
                    implicit_uses: fa_row.implicit_uses.clone(),
                    implicit_defs: fa_row.implicit_defs.clone(),
                    clobbers: fa_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::from_data(
                        SelectedInstructionProvenanceData {
                            operations: vec![op_fa],
                            work: vec![WorkSettlement {
                                site: PsiProvenance::Operation(op_fa),
                                units: 1,
                            }],
                            ..Default::default()
                        },
                    ),
                },
                // Dead CopyI64 carrying edge provenance (as emitted by EdgeTransfer folding).
                SelectedInstruction {
                    id: SelectedInstructionId(1),
                    kind: SelectedInstructionKind::CopyI64,
                    constraint: copy_key,
                    operands: vec![
                        op_from(copy_row, 0, dead_fa_ptr),
                        op_from(copy_row, 1, dead_edge_copy),
                    ],
                    implicit_uses: copy_row.implicit_uses.clone(),
                    implicit_defs: copy_row.implicit_defs.clone(),
                    clobbers: copy_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::from_data(
                        SelectedInstructionProvenanceData {
                            edges: vec![folded_edge],
                            ..Default::default()
                        },
                    ),
                },
                // Live promoted NEON instructions that serve as the block provenance host.
                SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                    constraint: load128_key,
                    operands: vec![
                        op_from(load128_row, 0, ext_in),
                        op_from(load128_row, 1, v_in),
                    ],
                    implicit_uses: load128_row.implicit_uses.clone(),
                    implicit_defs: load128_row.implicit_defs.clone(),
                    clobbers: load128_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(3),
                    kind: SelectedInstructionKind::PackedAddI16x8Reg,
                    constraint: add_reg_key,
                    operands: vec![
                        op_from(add_reg_row, 0, v_in),
                        op_from(add_reg_row, 1, v_in),
                        op_from(add_reg_row, 2, v_sum),
                    ],
                    implicit_uses: add_reg_row.implicit_uses.clone(),
                    implicit_defs: add_reg_row.implicit_defs.clone(),
                    clobbers: add_reg_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                SelectedInstruction {
                    id: SelectedInstructionId(4),
                    kind: SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                    constraint: store128_key,
                    operands: vec![
                        op_from(store128_row, 0, ext_out),
                        op_from(store128_row, 1, v_sum),
                    ],
                    implicit_uses: store128_row.implicit_uses.clone(),
                    implicit_defs: store128_row.implicit_defs.clone(),
                    clobbers: store128_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
            ],
            // OperationContinuation terminator forbids attaching work/edges to the terminator.
            terminator: SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(5),
                    kind: SelectedInstructionKind::Jump,
                    constraint: jump_key,
                    operands: vec![],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::from_data(
                        SelectedInstructionProvenanceData {
                            operations: vec![op_cont],
                            ..Default::default()
                        },
                    ),
                },
                successor: SelectedSuccessor {
                    block: SelectedBlockId(1),
                    role: SelectedSuccessorRole::OperationContinuation { operation: op_cont },
                    source_target: b0_src,
                    psi_edge: None,
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Operation {
                source: b0_src,
                operation: op_cont,
            },
            instructions: vec![],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(6),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: ret_key,
                    operands: vec![],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: ret_edge,
            },
        },
    ]
    .into();

    super::cleanup::dce_and_copy_prop(
        &mut func,
        &std::collections::HashMap::new(),
        &std::collections::HashSet::new(),
        &std::collections::HashMap::new(),
        &std::collections::HashSet::new(),
        &std::collections::HashSet::new(),
    );

    assert!(
        func.blocks[0].instructions.iter().all(|i| !matches!(
            i.kind,
            SelectedInstructionKind::FrameAddress { .. } | SelectedInstructionKind::CopyI64
        )),
        "both dead CopyI64 (edge provenance) and dead FrameAddress (work provenance) must be eliminated"
    );
    // Terminator must remain clean (empty work and edges) for OperationContinuation validity.
    let SelectedTerminator::Jump {
        instruction: term_inst,
        ..
    } = &func.blocks[0].terminator
    else {
        panic!("expected Jump terminator");
    };
    assert!(term_inst.provenance.work.is_empty());
    assert!(term_inst.provenance.edges.is_empty());
    // Surviving host instruction must carry both the transferred work and folded edge.
    let host = func.blocks[0].instructions.last().unwrap();
    assert!(host.provenance.edges.contains(&folded_edge));
    assert!(host.provenance.operations.contains(&op_fa));
    assert_eq!(host.provenance.work.len(), 1);
}

#[test]
fn eliminates_inlined_gpr_pair_return_round_trips_between_packed_ops_on_aarch64() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let store_key = keys.store.unwrap();
    let load128_key = keys.packed_load_128.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let tbl_reg_key = keys.packed_tbl_u8x16_reg.unwrap();
    let or_reg_key = keys.packed_bit_or_u8x16_reg.unwrap();
    let add_reg_key = keys.packed_add_u8x16_reg.unwrap();
    let to_lo_key = keys.packed_to_gpr64.unwrap();
    let to_hi_key = keys.packed_high_to_gpr64.unwrap();
    let from_pair_key = keys.packed_from_gpr64_pair.unwrap();
    let ret_key = keys.return_unit;

    let fa_row = env.constraint(fa_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let load128_row = env.constraint(load128_key).unwrap();
    let store128_row = env.constraint(store128_key).unwrap();
    let tbl_reg_row = env.constraint(tbl_reg_key).unwrap();
    let or_reg_row = env.constraint(or_reg_key).unwrap();
    let add_reg_row = env.constraint(add_reg_key).unwrap();
    let to_lo_row = env.constraint(to_lo_key).unwrap();
    let to_hi_row = env.constraint(to_hi_key).unwrap();
    let from_pair_row = env.constraint(from_pair_key).unwrap();

    let gp_class = fa_row.operands[0].class;
    let vec_class = tbl_reg_row.operands[2].class;
    let u128_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());
    let slot = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };

    let ext_in = VirtualRegisterId(0);
    let ext_mask = VirtualRegisterId(1);
    let ext_or = VirtualRegisterId(2);
    let ext_out = VirtualRegisterId(3);
    let v_in = VirtualRegisterId(4);
    let v_mask = VirtualRegisterId(5);
    let v_tbl = VirtualRegisterId(6);
    let g_lo_a = VirtualRegisterId(7);
    let g_hi_a = VirtualRegisterId(8);
    let slot_ptr = VirtualRegisterId(9);
    let v_reloaded = VirtualRegisterId(10);
    let v_or_rhs = VirtualRegisterId(11);
    let v_or = VirtualRegisterId(12);
    let g_lo_b = VirtualRegisterId(13);
    let g_hi_b = VirtualRegisterId(14);
    let v_repacked = VirtualRegisterId(15);
    let v_final = VirtualRegisterId(16);

    let mk_param = |id: VirtualRegisterId, parameter_index: usize, val: u64| VirtualRegister {
        id,
        scalar_type: i64_ty(),
        class: gp_class,
        origin: VirtualRegisterOrigin::EntryParameter {
            parameter_index,
            source_value: ValueId::new(val).unwrap(),
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let mk_res = |id: VirtualRegisterId, inst: u32, val: u64, is_vec: bool| VirtualRegister {
        id,
        scalar_type: if is_vec { u128_ty } else { i64_ty() },
        class: if is_vec { vec_class } else { gp_class },
        origin: VirtualRegisterOrigin::InstructionResult {
            instruction: SelectedInstructionId(inst),
            source_value: ValueId::new(val).unwrap(),
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   key: register_model::RegisterConstraintKey,
                   row: &RegisterInstructionConstraint,
                   vregs: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: vregs
            .iter()
            .enumerate()
            .map(|(i, &r)| op_from(row, i, r))
            .collect(),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let vregs = vec![
        mk_param(ext_in, 0, 1),
        mk_param(ext_mask, 1, 2),
        mk_param(ext_or, 2, 3),
        mk_param(ext_out, 3, 4),
        mk_res(v_in, 0, 5, true),
        mk_res(v_mask, 1, 6, true),
        mk_res(v_tbl, 2, 7, true),
        mk_res(g_lo_a, 3, 8, false),
        mk_res(g_hi_a, 4, 9, false),
        mk_res(slot_ptr, 5, 10, false),
        mk_res(v_reloaded, 8, 11, true),
        mk_res(v_or_rhs, 9, 12, true),
        mk_res(v_or, 10, 13, true),
        mk_res(g_lo_b, 11, 14, false),
        mk_res(g_hi_b, 12, 15, false),
        mk_res(v_repacked, 13, 16, true),
        mk_res(v_final, 14, 17, true),
    ];

    // Exercises both #10103 inlined return patterns back-to-back:
    // Case A: PackedTblU8x16Reg -> PackedToGpr64/PackedHighToGpr64 -> Store(slot+0/+8) -> PackedLoad128(slot) -> PackedBitOrU8x16Reg
    // Case B: PackedBitOrU8x16Reg -> PackedToGpr64/PackedHighToGpr64 -> PackedFromGpr64Pair -> PackedAddU8x16Reg
    let insts = vec![
        mk_inst(
            0,
            SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
            load128_key,
            load128_row,
            &[ext_in, v_in],
        ),
        mk_inst(
            1,
            SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
            load128_key,
            load128_row,
            &[ext_mask, v_mask],
        ),
        mk_inst(
            2,
            SelectedInstructionKind::PackedTblU8x16Reg,
            tbl_reg_key,
            tbl_reg_row,
            &[v_in, v_mask, v_tbl],
        ),
        mk_inst(
            3,
            SelectedInstructionKind::PackedToGpr64,
            to_lo_key,
            to_lo_row,
            &[v_tbl, g_lo_a],
        ),
        mk_inst(
            4,
            SelectedInstructionKind::PackedHighToGpr64,
            to_hi_key,
            to_hi_row,
            &[v_tbl, g_hi_a],
        ),
        mk_inst(
            5,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            fa_key,
            fa_row,
            &[slot_ptr],
        ),
        mk_inst(
            6,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            store_key,
            store_row,
            &[slot_ptr, g_lo_a],
        ),
        mk_inst(
            7,
            SelectedInstructionKind::Store {
                byte_offset: 8,
                byte_size: 8,
            },
            store_key,
            store_row,
            &[slot_ptr, g_hi_a],
        ),
        mk_inst(
            8,
            SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
            load128_key,
            load128_row,
            &[slot_ptr, v_reloaded],
        ),
        mk_inst(
            9,
            SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
            load128_key,
            load128_row,
            &[ext_or, v_or_rhs],
        ),
        mk_inst(
            10,
            SelectedInstructionKind::PackedBitOrU8x16Reg,
            or_reg_key,
            or_reg_row,
            &[v_reloaded, v_or_rhs, v_or],
        ),
        mk_inst(
            11,
            SelectedInstructionKind::PackedToGpr64,
            to_lo_key,
            to_lo_row,
            &[v_or, g_lo_b],
        ),
        mk_inst(
            12,
            SelectedInstructionKind::PackedHighToGpr64,
            to_hi_key,
            to_hi_row,
            &[v_or, g_hi_b],
        ),
        mk_inst(
            13,
            SelectedInstructionKind::PackedFromGpr64Pair,
            from_pair_key,
            from_pair_row,
            &[g_lo_b, g_hi_b, v_repacked],
        ),
        mk_inst(
            14,
            SelectedInstructionKind::PackedAddU8x16Reg,
            add_reg_key,
            add_reg_row,
            &[v_repacked, v_or_rhs, v_final],
        ),
        mk_inst(
            15,
            SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
            store128_key,
            store128_row,
            &[ext_out, v_final],
        ),
    ];

    let mut funcs = vec![base_function(
        vec![SelectedLocalStorageSlot {
            id: slot,
            byte_size: 16,
            alignment: 16,
        }],
        vregs,
        insts,
        SelectedInstructionId(16),
        ret_key,
    )];

    promote_and_simplify(&mut funcs, &env).unwrap();

    let kinds: Vec<_> = funcs[0].blocks[0]
        .instructions
        .iter()
        .map(|i| i.kind)
        .collect();
    assert!(
        kinds.iter().all(|k| !matches!(
            k,
            SelectedInstructionKind::PackedToGpr64
                | SelectedInstructionKind::PackedHighToGpr64
                | SelectedInstructionKind::PackedFromGpr64Pair
                | SelectedInstructionKind::PackedCopy128Reg
                | SelectedInstructionKind::FrameAddress { .. }
                | SelectedInstructionKind::Store { .. }
                | SelectedInstructionKind::Store64 { .. }
        )),
        "expected zero GPR-pair round-trips, stack stores, or copies between consecutive packed ops, got {kinds:?}"
    );
    assert_eq!(
        kinds
            .iter()
            .filter(|k| matches!(k, SelectedInstructionKind::PackedLoad128 { .. }))
            .count(),
        3,
        "only the 3 external PackedLoad128 instructions should remain (local reload eliminated)"
    );
    assert!(
        funcs[0].local_storage_slots.is_empty(),
        "promoted inlined 16B stack slot should be pruned"
    );
}

#[test]
fn gpr_pair_vec_lane_provenance_cleared_across_call_prevents_vector_live_across_call() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let load128_key = keys.packed_load_128.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let to_lo_key = keys.packed_to_gpr64.unwrap();
    let to_hi_key = keys.packed_high_to_gpr64.unwrap();
    let from_pair_key = keys.packed_from_gpr64_pair.unwrap();
    let call_key = keys.call_unit[0];
    let ret_key = keys.return_unit;

    let load128_row = env.constraint(load128_key).unwrap();
    let store128_row = env.constraint(store128_key).unwrap();
    let to_lo_row = env.constraint(to_lo_key).unwrap();
    let to_hi_row = env.constraint(to_hi_key).unwrap();
    let from_pair_row = env.constraint(from_pair_key).unwrap();
    let call_row = env.constraint(call_key).unwrap();

    let gp_class = to_lo_row.operands[1].class;
    let vec_class = load128_row.operands[1].class;
    let u128_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());

    let ext_in = VirtualRegisterId(0);
    let ext_out = VirtualRegisterId(1);
    let v_in = VirtualRegisterId(2);
    let g_lo = VirtualRegisterId(3);
    let g_hi = VirtualRegisterId(4);
    let v_after = VirtualRegisterId(5);

    let mk_param = |id: VirtualRegisterId, parameter_index: usize, val: u64| VirtualRegister {
        id,
        scalar_type: i64_ty(),
        class: gp_class,
        origin: VirtualRegisterOrigin::EntryParameter {
            parameter_index,
            source_value: ValueId::new(val).unwrap(),
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let mk_res = |id: VirtualRegisterId, inst: u32, val: u64, is_vec: bool| VirtualRegister {
        id,
        scalar_type: if is_vec { u128_ty } else { i64_ty() },
        class: if is_vec { vec_class } else { gp_class },
        origin: VirtualRegisterOrigin::InstructionResult {
            instruction: SelectedInstructionId(inst),
            source_value: ValueId::new(val).unwrap(),
        },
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
        operands: ops
            .iter()
            .enumerate()
            .map(|(i, &vr)| op_from(row, i, vr))
            .collect(),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let vregs = vec![
        mk_param(ext_in, 0, 1),
        mk_param(ext_out, 1, 2),
        mk_res(v_in, 0, 3, true),
        mk_res(g_lo, 1, 4, false),
        mk_res(g_hi, 2, 5, false),
        mk_res(v_after, 4, 6, true),
    ];

    let insts = vec![
        mk_inst(
            0,
            SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
            load128_key,
            load128_row,
            &[ext_in, v_in],
        ),
        mk_inst(
            1,
            SelectedInstructionKind::PackedToGpr64,
            to_lo_key,
            to_lo_row,
            &[v_in, g_lo],
        ),
        mk_inst(
            2,
            SelectedInstructionKind::PackedHighToGpr64,
            to_hi_key,
            to_hi_row,
            &[v_in, g_hi],
        ),
        mk_inst(
            3,
            SelectedInstructionKind::CallUnit {
                target: selected_instructions::SelectedCallTarget::Machine(
                    MachineId::new(2).unwrap(),
                ),
            },
            call_key,
            call_row,
            &[],
        ),
        mk_inst(
            4,
            SelectedInstructionKind::PackedFromGpr64Pair,
            from_pair_key,
            from_pair_row,
            &[g_lo, g_hi, v_after],
        ),
        mk_inst(
            5,
            SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
            store128_key,
            store128_row,
            &[ext_out, v_after],
        ),
    ];

    let mut funcs = vec![base_function(
        vec![],
        vregs,
        insts,
        SelectedInstructionId(6),
        ret_key,
    )];

    promote_and_simplify(&mut funcs, &env).unwrap();

    let kinds: Vec<_> = funcs[0].blocks[0]
        .instructions
        .iter()
        .map(|i| i.kind)
        .collect();
    assert!(
        kinds
            .iter()
            .any(|k| matches!(k, SelectedInstructionKind::PackedFromGpr64Pair)),
        "PackedFromGpr64Pair after CallUnit must not be folded back to pre-call VECTOR128 register: {kinds:?}"
    );
}

#[test]
fn multi_successor_promoted_chunk_shares_single_edge_copy() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let load128_key = keys.packed_load_128.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let tbl_reg_key = keys.packed_tbl_u8x16_reg.unwrap();
    let add_reg_key = keys.packed_add_u8x16_reg.unwrap();
    let or_reg_key = keys.packed_bit_or_u8x16_reg.unwrap();
    let br_key = keys.conditional_branch;
    let jmp_key = keys.jump;
    let ret_key = keys.return_unit;

    let fa_row = env.constraint(fa_key).unwrap();
    let load128_row = env.constraint(load128_key).unwrap();
    let store128_row = env.constraint(store128_key).unwrap();
    let tbl_reg_row = env.constraint(tbl_reg_key).unwrap();
    let add_reg_row = env.constraint(add_reg_key).unwrap();
    let or_reg_row = env.constraint(or_reg_key).unwrap();
    let br_row = env.constraint(br_key).unwrap();
    let jmp_row = env.constraint(jmp_key).unwrap();

    let gp_class = fa_row.operands[0].class;
    let vec_class = tbl_reg_row.operands[2].class;
    let u128_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap());

    let slot = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let ext_in = VirtualRegisterId(0);
    let ext_mask = VirtualRegisterId(1);
    let ext_out = VirtualRegisterId(2);
    let v_in = VirtualRegisterId(3);
    let v_mask = VirtualRegisterId(4);
    let v_tbl = VirtualRegisterId(5);
    let p_b0 = VirtualRegisterId(6);
    let p_b1 = VirtualRegisterId(7);
    let v_b1_in = VirtualRegisterId(8);
    let v_b1_out = VirtualRegisterId(9);
    let p_b2 = VirtualRegisterId(10);
    let v_b2_in = VirtualRegisterId(11);
    let v_b2_out = VirtualRegisterId(12);
    let p_b3 = VirtualRegisterId(13);
    let v_b3_in = VirtualRegisterId(14);

    let mk_param = |id: VirtualRegisterId, parameter_index: usize, val: u64| VirtualRegister {
        id,
        scalar_type: i64_ty(),
        class: gp_class,
        origin: VirtualRegisterOrigin::EntryParameter {
            parameter_index,
            source_value: ValueId::new(val).unwrap(),
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let mk_res = |id: VirtualRegisterId, inst: u32, val: u64, is_vec: bool| VirtualRegister {
        id,
        scalar_type: if is_vec { u128_ty } else { i64_ty() },
        class: if is_vec { vec_class } else { gp_class },
        origin: VirtualRegisterOrigin::InstructionResult {
            instruction: SelectedInstructionId(inst),
            source_value: ValueId::new(val).unwrap(),
        },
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
        operands: ops
            .iter()
            .enumerate()
            .map(|(i, &vr)| op_from(row, i, vr))
            .collect(),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance: SelectedInstructionProvenance::default(),
    };

    // Mark v_tbl def as early_clobber so B0 must insert PackedCopy128Reg for the outgoing edge
    // bindings to B1 and B2; both outgoing edges must share the single copy.
    let mut tbl_inst = mk_inst(
        2,
        SelectedInstructionKind::PackedTblU8x16Reg,
        tbl_reg_key,
        tbl_reg_row,
        &[v_in, v_mask, v_tbl],
    );
    tbl_inst.operands[2].early_clobber = true;

    let mut func = base_function(
        vec![SelectedLocalStorageSlot {
            id: slot,
            byte_size: 16,
            alignment: 16,
        }],
        vec![
            mk_param(ext_in, 0, 1),
            mk_param(ext_mask, 1, 2),
            mk_param(ext_out, 2, 3),
            mk_res(v_in, 0, 4, true),
            mk_res(v_mask, 1, 5, true),
            mk_res(v_tbl, 2, 6, true),
            mk_res(p_b0, 3, 7, false),
            mk_res(p_b1, 6, 8, false),
            mk_res(v_b1_in, 7, 9, true),
            mk_res(v_b1_out, 8, 10, true),
            mk_res(p_b2, 11, 11, false),
            mk_res(v_b2_in, 12, 12, true),
            mk_res(v_b2_out, 13, 13, true),
            mk_res(p_b3, 16, 14, false),
            mk_res(v_b3_in, 17, 15, true),
        ],
        vec![],
        SelectedInstructionId(19),
        ret_key,
    );

    func.blocks = vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![
                mk_inst(
                    0,
                    SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                    load128_key,
                    load128_row,
                    &[ext_in, v_in],
                ),
                mk_inst(
                    1,
                    SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                    load128_key,
                    load128_row,
                    &[ext_mask, v_mask],
                ),
                tbl_inst,
                mk_inst(
                    3,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: 0,
                    },
                    fa_key,
                    fa_row,
                    &[p_b0],
                ),
                mk_inst(
                    4,
                    SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                    store128_key,
                    store128_row,
                    &[p_b0, v_tbl],
                ),
            ],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(5),
                    kind: SelectedInstructionKind::ConditionalBranchNonZero,
                    constraint: br_key,
                    operands: vec![],
                    implicit_uses: br_row.implicit_uses.clone(),
                    implicit_defs: vec![],
                    clobbers: br_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                when_nonzero: selected_instructions::SelectedSuccessor {
                    block: SelectedBlockId(1),
                    role: selected_instructions::SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(2).unwrap(),
                    psi_edge: Some(EdgeId::new(1).unwrap()),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
                when_zero: selected_instructions::SelectedSuccessor {
                    block: SelectedBlockId(2),
                    role: selected_instructions::SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(3).unwrap(),
                    psi_edge: Some(EdgeId::new(2).unwrap()),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![
                mk_inst(
                    6,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: 0,
                    },
                    fa_key,
                    fa_row,
                    &[p_b1],
                ),
                mk_inst(
                    7,
                    SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                    load128_key,
                    load128_row,
                    &[p_b1, v_b1_in],
                ),
                mk_inst(
                    8,
                    SelectedInstructionKind::PackedAddU8x16Reg,
                    add_reg_key,
                    add_reg_row,
                    &[v_b1_in, v_b1_in, v_b1_out],
                ),
                mk_inst(
                    9,
                    SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                    store128_key,
                    store128_row,
                    &[p_b1, v_b1_out],
                ),
            ],
            terminator: SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(10),
                    kind: SelectedInstructionKind::Jump,
                    constraint: jmp_key,
                    operands: vec![],
                    implicit_uses: jmp_row.implicit_uses.clone(),
                    implicit_defs: vec![],
                    clobbers: jmp_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                successor: selected_instructions::SelectedSuccessor {
                    block: SelectedBlockId(3),
                    role: selected_instructions::SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(4).unwrap(),
                    psi_edge: Some(EdgeId::new(3).unwrap()),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: vec![
                mk_inst(
                    11,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: 0,
                    },
                    fa_key,
                    fa_row,
                    &[p_b2],
                ),
                mk_inst(
                    12,
                    SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                    load128_key,
                    load128_row,
                    &[p_b2, v_b2_in],
                ),
                mk_inst(
                    13,
                    SelectedInstructionKind::PackedBitOrU8x16Reg,
                    or_reg_key,
                    or_reg_row,
                    &[v_b2_in, v_b2_in, v_b2_out],
                ),
                mk_inst(
                    14,
                    SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                    store128_key,
                    store128_row,
                    &[p_b2, v_b2_out],
                ),
            ],
            terminator: SelectedTerminator::Jump {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(15),
                    kind: SelectedInstructionKind::Jump,
                    constraint: jmp_key,
                    operands: vec![],
                    implicit_uses: jmp_row.implicit_uses.clone(),
                    implicit_defs: vec![],
                    clobbers: jmp_row.clobbers.clone(),
                    provenance: SelectedInstructionProvenance::default(),
                },
                successor: selected_instructions::SelectedSuccessor {
                    block: SelectedBlockId(3),
                    role: selected_instructions::SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(4).unwrap(),
                    psi_edge: Some(EdgeId::new(4).unwrap()),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
            instructions: vec![
                mk_inst(
                    16,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: 0,
                    },
                    fa_key,
                    fa_row,
                    &[p_b3],
                ),
                mk_inst(
                    17,
                    SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                    load128_key,
                    load128_row,
                    &[p_b3, v_b3_in],
                ),
                mk_inst(
                    18,
                    SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                    store128_key,
                    store128_row,
                    &[ext_out, v_b3_in],
                ),
            ],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(19),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: ret_key,
                    operands: vec![],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(5).unwrap(),
            },
        },
    ]
    .into();

    let mut funcs = vec![func];
    promote_and_simplify(&mut funcs, &env).unwrap();

    let copy_count = funcs[0].blocks[0]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::PackedCopy128Reg))
        .count();
    assert_eq!(
        copy_count, 1,
        "multi-successor block must emit at most one PackedCopy128Reg per promoted chunk, got {copy_count}"
    );
    let SelectedTerminator::ConditionalBranch {
        when_nonzero,
        when_zero,
        ..
    } = &funcs[0].blocks[0].terminator
    else {
        panic!("expected ConditionalBranch on block 0");
    };
    assert_eq!(when_nonzero.bindings.len(), 1);
    assert_eq!(when_zero.bindings.len(), 1);
    let selected_instructions::SelectedValueTransport::Registers {
        argument: arg_nz, ..
    } = when_nonzero.bindings[0].transport
    else {
        panic!("expected register transport on when_nonzero");
    };
    let selected_instructions::SelectedValueTransport::Registers {
        argument: arg_z, ..
    } = when_zero.bindings[0].transport
    else {
        panic!("expected register transport on when_zero");
    };
    assert_eq!(
        arg_nz, arg_z,
        "both outgoing edges for the same promoted chunk must share one argument vreg"
    );
}

#[test]
fn licm_hoists_packed_load128_from_shared_borrow_parameter_across_unrelated_stores() {
    use calling_conventions::{ValueClass, ValuePlacement, ValueShape};
    use selected_instructions::{SelectedBlocks, SelectedSuccessor, SelectedSuccessorRole};
    use semantic_vocabulary::{PlaceId, StructuralTypeId};
    use std::collections::{HashMap, HashSet};
    use target_vocabulary::{
        LegalizedCallUnitParameter, LegalizedStructuralContract, TargetStructuralParameter,
    };
    use terminal_psi::{StructuralAccess, StructuralMultiplicity, StructuralParameterDeclaration};

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let load128_key = keys.packed_load_128.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let add_key = keys.packed_add_i16x8_reg.unwrap();
    let ao_key = keys.address_offset.unwrap();
    let jump_key = keys.jump;
    let br_key = keys.conditional_branch;
    let ret_key = keys.return_unit;

    let load128_row = env.constraint(load128_key).unwrap();
    let store128_row = env.constraint(store128_key).unwrap();
    let add_row = env.constraint(add_key).unwrap();
    let ao_row = env.constraint(ao_key).unwrap();
    let br_row = env.constraint(br_key).unwrap();

    let gpr_class = load128_row.operands[0].class;
    let vec_class = load128_row.operands[1].class;

    let place_k = PlaceId::new(1).unwrap();
    let place_dst = PlaceId::new(2).unwrap();
    let ty_id = StructuralTypeId::new(1).unwrap();

    let mk_param = |place: PlaceId, position: u32, access: StructuralAccess| {
        let shape = ValueShape {
            class: ValueClass::Integer,
            byte_size: 8,
            alignment: 8,
        };
        LegalizedCallUnitParameter {
            semantic: StructuralParameterDeclaration {
                place,
                position,
                structural_type: ty_id,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access,
                qualifications: vec![],
                projected_qualifications: vec![],
                additional_input_qualifications: vec![],
            },
            target: TargetStructuralParameter {
                place,
                structural_type: ty_id,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access,
                projected_qualifications: vec![],
                shape,
                placement: ValuePlacement {
                    shape,
                    locations: vec![],
                },
            },
        }
    };

    let k_ptr = VirtualRegisterId(0);
    let dst_ptr = VirtualRegisterId(1);
    let k80 = VirtualRegisterId(2);
    let v_c1 = VirtualRegisterId(3);
    let v_c2 = VirtualRegisterId(4);
    let v_c1_dup = VirtualRegisterId(5);
    let v_sum = VirtualRegisterId(6);

    let vregs = vec![
        VirtualRegister {
            id: k_ptr,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::StructuralParameter {
                place: place_k,
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: dst_ptr,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::StructuralParameter {
                place: place_dst,
                parameter_index: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: k80,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(10),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v_c1,
            class: vec_class,
            scalar_type: super::packed_vector_scalar_type(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(11),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v_c2,
            class: vec_class,
            scalar_type: super::packed_vector_scalar_type(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(12),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v_c1_dup,
            class: vec_class,
            scalar_type: super::packed_vector_scalar_type(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(13),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v_sum,
            class: vec_class,
            scalar_type: super::packed_vector_scalar_type(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(14),
                operand: 2,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];

    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   key: register_model::RegisterConstraintKey,
                   row: &RegisterInstructionConstraint,
                   ops: &[VirtualRegisterId]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: ops
            .iter()
            .enumerate()
            .map(|(i, &v)| op_from(row, i, v))
            .collect(),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let mk_jump = |id: u32, target: u32, src_blk: u64, edge: u64| SelectedTerminator::Jump {
        instruction: SelectedInstruction {
            id: SelectedInstructionId(id),
            kind: SelectedInstructionKind::Jump,
            constraint: jump_key,
            operands: vec![],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        successor: SelectedSuccessor {
            block: SelectedBlockId(target),
            role: SelectedSuccessorRole::Semantic,
            source_target: BlockId::new(src_blk).unwrap(),
            psi_edge: Some(EdgeId::new(edge).unwrap()),
            structural_case: None,
            bindings: vec![],
            structural_bindings: vec![],
            work: vec![],
        },
    };

    let mut func = base_function(vec![], vregs, vec![], SelectedInstructionId(99), ret_key);
    Arc::make_mut(&mut func.contracts).structural = Some(LegalizedStructuralContract {
        result: None,
        structural_types: Default::default(),
        parameters: vec![
            mk_param(place_k, 0, StructuralAccess::SharedBorrow),
            mk_param(place_dst, 1, StructuralAccess::MutableBorrow),
        ],
        structural_places: vec![],
        entry_claims: vec![],
        published_service_ceiling: vec![],
    });
    func.blocks = SelectedBlocks::from(vec![
        // Block 0: preheader -> Block 1
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![],
            terminator: mk_jump(1, 1, 2, 1),
        },
        // Block 1: loop header -> Block 2 (body) or Block 3 (exit)
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::ConditionalBranchNonZero,
                    constraint: br_key,
                    operands: vec![],
                    implicit_uses: br_row.implicit_uses.clone(),
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                when_nonzero: SelectedSuccessor {
                    block: SelectedBlockId(2),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(3).unwrap(),
                    psi_edge: Some(EdgeId::new(2).unwrap()),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
                when_zero: SelectedSuccessor {
                    block: SelectedBlockId(3),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(4).unwrap(),
                    psi_edge: Some(EdgeId::new(3).unwrap()),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
            },
        },
        // Block 2: loop body with SharedBorrow loads + duplicate + unrelated MutableBorrow store
        SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: vec![
                mk_inst(
                    11,
                    SelectedInstructionKind::PackedLoad128 { byte_offset: 16 },
                    load128_key,
                    load128_row,
                    &[k_ptr, v_c1],
                ),
                mk_inst(
                    10,
                    SelectedInstructionKind::AddressOffset { byte_offset: 80 },
                    ao_key,
                    ao_row,
                    &[k_ptr, k80],
                ),
                mk_inst(
                    12,
                    SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                    load128_key,
                    load128_row,
                    &[k80, v_c2],
                ),
                mk_inst(
                    13,
                    SelectedInstructionKind::PackedLoad128 { byte_offset: 16 },
                    load128_key,
                    load128_row,
                    &[k_ptr, v_c1_dup],
                ),
                mk_inst(
                    14,
                    SelectedInstructionKind::PackedAddI16x8Reg,
                    add_key,
                    add_row,
                    &[v_c1_dup, v_c2, v_sum],
                ),
                mk_inst(
                    15,
                    SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                    store128_key,
                    store128_row,
                    &[dst_ptr, v_sum],
                ),
            ],
            terminator: mk_jump(16, 1, 2, 4),
        },
        // Block 3: exit
        SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
            instructions: vec![],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(17),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: ret_key,
                    operands: vec![],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(5).unwrap(),
            },
        },
    ]);

    let changed = super::licm::hoist_loop_invariants(
        &mut func,
        &env,
        vec_class,
        &HashMap::new(),
        &HashSet::new(),
    );
    assert!(changed);

    // Preheader must contain: PackedLoad128(k, 16) [11], AddressOffset(k, 80) [10], PackedLoad128(k80, 0) [12].
    // Duplicate PackedLoad128(k, 16) [13] must be CSE'd away.
    let preheader_ids: Vec<_> = func.blocks[0].instructions.iter().map(|i| i.id).collect();
    assert_eq!(
        preheader_ids,
        vec![
            SelectedInstructionId(11),
            SelectedInstructionId(10),
            SelectedInstructionId(12),
        ]
    );

    // Loop body must have ZERO PackedLoad128 left; only PackedAddI16x8Reg [14] and PackedStore128 [15].
    let body_ids: Vec<_> = func.blocks[2].instructions.iter().map(|i| i.id).collect();
    assert_eq!(
        body_ids,
        vec![SelectedInstructionId(14), SelectedInstructionId(15)]
    );
    // And PackedAddI16x8Reg must now use `v_c1` (CSE'd from `v_c1_dup`).
    assert_eq!(
        func.blocks[2].instructions[0].operands[0].virtual_register,
        v_c1
    );
    assert_eq!(
        func.blocks[2].instructions[0].operands[1].virtual_register,
        v_c2
    );
}

#[test]
fn licm_hoists_packed_load128_from_non_escaping_local_slot_and_refuses_when_written() {
    use selected_instructions::{SelectedBlocks, SelectedSuccessor, SelectedSuccessorRole};
    use std::collections::{HashMap, HashSet};

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::linux_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let load128_key = keys.packed_load_128.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let jump_key = keys.jump;
    let br_key = keys.conditional_branch;
    let ret_key = keys.return_unit;

    let fa_row = env.constraint(fa_key).unwrap();
    let load128_row = env.constraint(load128_key).unwrap();
    let store128_row = env.constraint(store128_key).unwrap();
    let br_row = env.constraint(br_key).unwrap();

    let gpr_class = load128_row.operands[0].class;
    let vec_class = load128_row.operands[1].class;

    let slot = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };
    let dst_ptr = VirtualRegisterId(0);
    let local_ptr = VirtualRegisterId(1);
    let v_loaded = VirtualRegisterId(2);

    let build_func = |with_aliasing_local_store: bool| {
        let vregs = vec![
            VirtualRegister {
                id: dst_ptr,
                class: gpr_class,
                scalar_type: i64_ty(),
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1).unwrap(),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: local_ptr,
                class: gpr_class,
                scalar_type: i64_ty(),
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(10),
                    operand: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: v_loaded,
                class: vec_class,
                scalar_type: super::packed_vector_scalar_type(),
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: SelectedInstructionId(11),
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
        ];
        let mut body_insts = vec![
            SelectedInstruction {
                id: SelectedInstructionId(10),
                kind: SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                constraint: fa_key,
                operands: vec![op_from(fa_row, 0, local_ptr)],
                implicit_uses: fa_row.implicit_uses.clone(),
                implicit_defs: fa_row.implicit_defs.clone(),
                clobbers: fa_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(11),
                kind: SelectedInstructionKind::PackedLoad128 { byte_offset: 16 },
                constraint: load128_key,
                operands: vec![
                    op_from(load128_row, 0, local_ptr),
                    op_from(load128_row, 1, v_loaded),
                ],
                implicit_uses: load128_row.implicit_uses.clone(),
                implicit_defs: load128_row.implicit_defs.clone(),
                clobbers: load128_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(12),
                kind: SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                constraint: store128_key,
                operands: vec![
                    op_from(store128_row, 0, dst_ptr),
                    op_from(store128_row, 1, v_loaded),
                ],
                implicit_uses: store128_row.implicit_uses.clone(),
                implicit_defs: store128_row.implicit_defs.clone(),
                clobbers: store128_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
        ];
        if with_aliasing_local_store {
            body_insts.push(SelectedInstruction {
                id: SelectedInstructionId(13),
                kind: SelectedInstructionKind::PackedStore128 { byte_offset: 16 },
                constraint: store128_key,
                operands: vec![
                    op_from(store128_row, 0, local_ptr),
                    op_from(store128_row, 1, v_loaded),
                ],
                implicit_uses: store128_row.implicit_uses.clone(),
                implicit_defs: store128_row.implicit_defs.clone(),
                clobbers: store128_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            });
        }
        let mk_jump = |id: u32, target: u32, src_blk: u64, edge: u64| SelectedTerminator::Jump {
            instruction: SelectedInstruction {
                id: SelectedInstructionId(id),
                kind: SelectedInstructionKind::Jump,
                constraint: jump_key,
                operands: vec![],
                implicit_uses: vec![],
                implicit_defs: vec![],
                clobbers: vec![],
                provenance: SelectedInstructionProvenance::default(),
            },
            successor: SelectedSuccessor {
                block: SelectedBlockId(target),
                role: SelectedSuccessorRole::Semantic,
                source_target: BlockId::new(src_blk).unwrap(),
                psi_edge: Some(EdgeId::new(edge).unwrap()),
                structural_case: None,
                bindings: vec![],
                structural_bindings: vec![],
                work: vec![],
            },
        };
        let mut func = base_function(
            vec![SelectedLocalStorageSlot {
                id: slot,
                byte_size: 32,
                alignment: 16,
            }],
            vregs,
            vec![],
            SelectedInstructionId(99),
            ret_key,
        );
        func.blocks = SelectedBlocks::from(vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![],
                terminator: mk_jump(1, 1, 2, 1),
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: vec![],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::ConditionalBranchNonZero,
                        constraint: br_key,
                        operands: vec![],
                        implicit_uses: br_row.implicit_uses.clone(),
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    when_nonzero: SelectedSuccessor {
                        block: SelectedBlockId(2),
                        role: SelectedSuccessorRole::Semantic,
                        source_target: BlockId::new(3).unwrap(),
                        psi_edge: Some(EdgeId::new(2).unwrap()),
                        structural_case: None,
                        bindings: vec![],
                        structural_bindings: vec![],
                        work: vec![],
                    },
                    when_zero: SelectedSuccessor {
                        block: SelectedBlockId(3),
                        role: SelectedSuccessorRole::Semantic,
                        source_target: BlockId::new(4).unwrap(),
                        psi_edge: Some(EdgeId::new(3).unwrap()),
                        structural_case: None,
                        bindings: vec![],
                        structural_bindings: vec![],
                        work: vec![],
                    },
                },
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                instructions: body_insts,
                terminator: mk_jump(14, 1, 2, 4),
            },
            SelectedBlock {
                id: SelectedBlockId(3),
                origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                instructions: vec![],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(15),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: ret_key,
                        operands: vec![],
                        implicit_uses: vec![],
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(5).unwrap(),
                },
            },
        ]);
        func
    };

    let mut slot_sizes = HashMap::new();
    slot_sizes.insert(slot, 32usize);

    // Part A: read-only local slot -> both FrameAddress [10] and PackedLoad128 [11] hoist.
    let mut func_clean = build_func(false);
    super::licm::hoist_loop_invariants(
        &mut func_clean,
        &env,
        vec_class,
        &slot_sizes,
        &HashSet::new(),
    );
    let preheader_clean: Vec<_> = func_clean.blocks[0]
        .instructions
        .iter()
        .map(|i| i.id)
        .collect();
    assert_eq!(
        preheader_clean,
        vec![SelectedInstructionId(10), SelectedInstructionId(11)]
    );

    // Part B: aliasing store to local slot inside loop -> FrameAddress [10] hoists, PackedLoad128 [11] stays.
    let mut func_written = build_func(true);
    super::licm::hoist_loop_invariants(
        &mut func_written,
        &env,
        vec_class,
        &slot_sizes,
        &HashSet::new(),
    );
    let preheader_written: Vec<_> = func_written.blocks[0]
        .instructions
        .iter()
        .map(|i| i.id)
        .collect();
    assert_eq!(preheader_written, vec![SelectedInstructionId(10)]);
    assert!(
        func_written.blocks[2]
            .instructions
            .iter()
            .any(|i| i.id == SelectedInstructionId(11)),
        "PackedLoad128 must not be hoisted when the local slot is written in the loop"
    );
}

#[test]
fn licm_refuses_packed_load128_when_mutable_borrow_or_call_or_pressure_cap() {
    use calling_conventions::{ValueClass, ValuePlacement, ValueShape};
    use selected_instructions::{SelectedBlocks, SelectedSuccessor, SelectedSuccessorRole};
    use semantic_vocabulary::{PlaceId, StructuralTypeId};
    use std::collections::{HashMap, HashSet};
    use target_vocabulary::{
        LegalizedCallUnitParameter, LegalizedStructuralContract, TargetStructuralParameter,
    };
    use terminal_psi::{StructuralAccess, StructuralMultiplicity, StructuralParameterDeclaration};

    let env = register_environment::baseline_target_register_environment(NativeTarget::linux_x64())
        .unwrap();
    let keys = env.selected_keys();
    let load128_key = keys.packed_load_128.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let add_key = keys.packed_add_i16x8_reg.unwrap();
    let call_key = keys.call_unit[0];
    let jump_key = keys.jump;
    let br_key = keys.conditional_branch;
    let ret_key = keys.return_unit;

    let load128_row = env.constraint(load128_key).unwrap();
    let store128_row = env.constraint(store128_key).unwrap();
    let add_row = env.constraint(add_key).unwrap();
    let call_row = env.constraint(call_key).unwrap();
    let br_row = env.constraint(br_key).unwrap();

    let gpr_class = load128_row.operands[0].class;
    let vec_class = load128_row.operands[1].class;

    let place_k = PlaceId::new(1).unwrap();
    let place_dst = PlaceId::new(2).unwrap();
    let ty_id = StructuralTypeId::new(1).unwrap();
    let mk_param = |place: PlaceId, position: u32, access: StructuralAccess| {
        let shape = ValueShape {
            class: ValueClass::Integer,
            byte_size: 8,
            alignment: 8,
        };
        LegalizedCallUnitParameter {
            semantic: StructuralParameterDeclaration {
                place,
                position,
                structural_type: ty_id,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access,
                qualifications: vec![],
                projected_qualifications: vec![],
                additional_input_qualifications: vec![],
            },
            target: TargetStructuralParameter {
                place,
                structural_type: ty_id,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access,
                projected_qualifications: vec![],
                shape,
                placement: ValuePlacement {
                    shape,
                    locations: vec![],
                },
            },
        }
    };
    let mk_jump = |id: u32, target: u32, src_blk: u64, edge: u64| SelectedTerminator::Jump {
        instruction: SelectedInstruction {
            id: SelectedInstructionId(id),
            kind: SelectedInstructionKind::Jump,
            constraint: jump_key,
            operands: vec![],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        successor: SelectedSuccessor {
            block: SelectedBlockId(target),
            role: SelectedSuccessorRole::Semantic,
            source_target: BlockId::new(src_blk).unwrap(),
            psi_edge: Some(EdgeId::new(edge).unwrap()),
            structural_case: None,
            bindings: vec![],
            structural_bindings: vec![],
            work: vec![],
        },
    };
    let wrap_loop = |vregs: Vec<VirtualRegister>,
                     params: Vec<LegalizedCallUnitParameter>,
                     body_insts: Vec<SelectedInstruction>| {
        let mut func = base_function(vec![], vregs, vec![], SelectedInstructionId(99), ret_key);
        Arc::make_mut(&mut func.contracts).structural = Some(LegalizedStructuralContract {
            result: None,
            structural_types: Default::default(),
            parameters: params,
            structural_places: vec![],
            entry_claims: vec![],
            published_service_ceiling: vec![],
        });
        func.blocks = SelectedBlocks::from(vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![],
                terminator: mk_jump(1, 1, 2, 1),
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: vec![],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(2),
                        kind: SelectedInstructionKind::ConditionalBranchNonZero,
                        constraint: br_key,
                        operands: vec![],
                        implicit_uses: br_row.implicit_uses.clone(),
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    when_nonzero: SelectedSuccessor {
                        block: SelectedBlockId(2),
                        role: SelectedSuccessorRole::Semantic,
                        source_target: BlockId::new(3).unwrap(),
                        psi_edge: Some(EdgeId::new(2).unwrap()),
                        structural_case: None,
                        bindings: vec![],
                        structural_bindings: vec![],
                        work: vec![],
                    },
                    when_zero: SelectedSuccessor {
                        block: SelectedBlockId(3),
                        role: SelectedSuccessorRole::Semantic,
                        source_target: BlockId::new(4).unwrap(),
                        psi_edge: Some(EdgeId::new(3).unwrap()),
                        structural_case: None,
                        bindings: vec![],
                        structural_bindings: vec![],
                        work: vec![],
                    },
                },
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                instructions: body_insts,
                terminator: mk_jump(90, 1, 2, 4),
            },
            SelectedBlock {
                id: SelectedBlockId(3),
                origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                instructions: vec![],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: SelectedInstructionId(91),
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: ret_key,
                        operands: vec![],
                        implicit_uses: vec![],
                        implicit_defs: vec![],
                        clobbers: vec![],
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(5).unwrap(),
                },
            },
        ]);
        func
    };

    // Part A: MutableBorrow parameter + store in loop -> must NOT hoist.
    let k_ptr = VirtualRegisterId(0);
    let dst_ptr = VirtualRegisterId(1);
    let v_load = VirtualRegisterId(2);
    let base_vregs = vec![
        VirtualRegister {
            id: k_ptr,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::StructuralParameter {
                place: place_k,
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: dst_ptr,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::StructuralParameter {
                place: place_dst,
                parameter_index: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: v_load,
            class: vec_class,
            scalar_type: super::packed_vector_scalar_type(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(10),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];
    let mut func_mut = wrap_loop(
        base_vregs.clone(),
        vec![
            mk_param(place_k, 0, StructuralAccess::MutableBorrow),
            mk_param(place_dst, 1, StructuralAccess::MutableBorrow),
        ],
        vec![
            SelectedInstruction {
                id: SelectedInstructionId(10),
                kind: SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                constraint: load128_key,
                operands: vec![
                    op_from(load128_row, 0, k_ptr),
                    op_from(load128_row, 1, v_load),
                ],
                implicit_uses: load128_row.implicit_uses.clone(),
                implicit_defs: load128_row.implicit_defs.clone(),
                clobbers: load128_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(11),
                kind: SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                constraint: store128_key,
                operands: vec![
                    op_from(store128_row, 0, dst_ptr),
                    op_from(store128_row, 1, v_load),
                ],
                implicit_uses: store128_row.implicit_uses.clone(),
                implicit_defs: store128_row.implicit_defs.clone(),
                clobbers: store128_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
        ],
    );
    super::licm::hoist_loop_invariants(
        &mut func_mut,
        &env,
        vec_class,
        &HashMap::new(),
        &HashSet::new(),
    );
    assert!(
        func_mut.blocks[0].instructions.is_empty(),
        "MutableBorrow PackedLoad128 must not be hoisted across loop stores"
    );

    // Part B: SharedBorrow parameter, but loop contains CallUnit -> must NOT hoist.
    let mut func_call = wrap_loop(
        base_vregs,
        vec![
            mk_param(place_k, 0, StructuralAccess::SharedBorrow),
            mk_param(place_dst, 1, StructuralAccess::MutableBorrow),
        ],
        vec![
            SelectedInstruction {
                id: SelectedInstructionId(10),
                kind: SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
                constraint: load128_key,
                operands: vec![
                    op_from(load128_row, 0, k_ptr),
                    op_from(load128_row, 1, v_load),
                ],
                implicit_uses: load128_row.implicit_uses.clone(),
                implicit_defs: load128_row.implicit_defs.clone(),
                clobbers: load128_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
            SelectedInstruction {
                id: SelectedInstructionId(11),
                kind: SelectedInstructionKind::CallUnit {
                    target: selected_instructions::SelectedCallTarget::Machine(
                        MachineId::new(2).unwrap(),
                    ),
                },
                constraint: call_key,
                operands: vec![],
                implicit_uses: call_row.implicit_uses.clone(),
                implicit_defs: call_row.implicit_defs.clone(),
                clobbers: call_row.clobbers.clone(),
                provenance: SelectedInstructionProvenance::default(),
            },
        ],
    );
    super::licm::hoist_loop_invariants(
        &mut func_call,
        &env,
        vec_class,
        &HashMap::new(),
        &HashSet::new(),
    );
    assert!(
        func_call.blocks[0].instructions.is_empty(),
        "PackedLoad128 must not be hoisted out of a loop containing a call"
    );

    // Part C: Register-pressure cap on x86-64 (16 XMM regs):
    // 10 live working vectors from `dst_ptr` + 5 distinct SharedBorrow loads from `k_ptr`.
    // Reserve = 4 -> headroom <= 16 - 4 - 10 = 2, so at most 2 distinct loads hoist.
    let mut vregs_cap = vec![
        VirtualRegister {
            id: k_ptr,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::StructuralParameter {
                place: place_k,
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: dst_ptr,
            class: gpr_class,
            scalar_type: i64_ty(),
            origin: VirtualRegisterOrigin::StructuralParameter {
                place: place_dst,
                parameter_index: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];
    let mut body_cap = Vec::new();
    let mut next_v = 2u32;
    let mut next_i = 10u32;

    // 10 working vectors loaded from MutableBorrow `dst_ptr` (cannot hoist) all live at once.
    let mut work_vecs = Vec::new();
    for idx in 0..10u32 {
        let v = VirtualRegisterId(next_v);
        next_v += 1;
        let id = SelectedInstructionId(next_i);
        next_i += 1;
        vregs_cap.push(VirtualRegister {
            id: v,
            class: vec_class,
            scalar_type: super::packed_vector_scalar_type(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: id,
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        body_cap.push(SelectedInstruction {
            id,
            kind: SelectedInstructionKind::PackedLoad128 {
                byte_offset: idx * 16,
            },
            constraint: load128_key,
            operands: vec![op_from(load128_row, 0, dst_ptr), op_from(load128_row, 1, v)],
            implicit_uses: load128_row.implicit_uses.clone(),
            implicit_defs: load128_row.implicit_defs.clone(),
            clobbers: load128_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        });
        work_vecs.push(v);
    }

    // 5 distinct SharedBorrow loads from `k_ptr`, each consumed immediately with one working vector.
    for idx in 0..5u32 {
        let v_c = VirtualRegisterId(next_v);
        next_v += 1;
        let load_id = SelectedInstructionId(next_i);
        next_i += 1;
        vregs_cap.push(VirtualRegister {
            id: v_c,
            class: vec_class,
            scalar_type: super::packed_vector_scalar_type(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: load_id,
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        body_cap.push(SelectedInstruction {
            id: load_id,
            kind: SelectedInstructionKind::PackedLoad128 {
                byte_offset: idx * 16,
            },
            constraint: load128_key,
            operands: vec![op_from(load128_row, 0, k_ptr), op_from(load128_row, 1, v_c)],
            implicit_uses: load128_row.implicit_uses.clone(),
            implicit_defs: load128_row.implicit_defs.clone(),
            clobbers: load128_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        });

        let v_sum = VirtualRegisterId(next_v);
        next_v += 1;
        let add_id = SelectedInstructionId(next_i);
        next_i += 1;
        vregs_cap.push(VirtualRegister {
            id: v_sum,
            class: vec_class,
            scalar_type: super::packed_vector_scalar_type(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: add_id,
                operand: 2,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        body_cap.push(SelectedInstruction {
            id: add_id,
            kind: SelectedInstructionKind::PackedAddI16x8Reg,
            constraint: add_key,
            operands: vec![
                op_from(add_row, 0, work_vecs[idx as usize]),
                op_from(add_row, 1, v_c),
                op_from(add_row, 2, v_sum),
            ],
            implicit_uses: add_row.implicit_uses.clone(),
            implicit_defs: add_row.implicit_defs.clone(),
            clobbers: add_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        });
        let st_id = SelectedInstructionId(next_i);
        next_i += 1;
        body_cap.push(SelectedInstruction {
            id: st_id,
            kind: SelectedInstructionKind::PackedStore128 {
                byte_offset: idx * 16,
            },
            constraint: store128_key,
            operands: vec![
                op_from(store128_row, 0, dst_ptr),
                op_from(store128_row, 1, v_sum),
            ],
            implicit_uses: store128_row.implicit_uses.clone(),
            implicit_defs: store128_row.implicit_defs.clone(),
            clobbers: store128_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        });
    }
    // Keep the remaining 5 working vectors live past all 5 constant loads so peak_live >= 10.
    for (idx, &wv) in work_vecs.iter().enumerate().skip(5) {
        let st_id = SelectedInstructionId(next_i);
        next_i += 1;
        body_cap.push(SelectedInstruction {
            id: st_id,
            kind: SelectedInstructionKind::PackedStore128 {
                byte_offset: (idx as u32) * 16,
            },
            constraint: store128_key,
            operands: vec![
                op_from(store128_row, 0, dst_ptr),
                op_from(store128_row, 1, wv),
            ],
            implicit_uses: store128_row.implicit_uses.clone(),
            implicit_defs: store128_row.implicit_defs.clone(),
            clobbers: store128_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        });
    }

    let mut func_cap = wrap_loop(
        vregs_cap,
        vec![
            mk_param(place_k, 0, StructuralAccess::SharedBorrow),
            mk_param(place_dst, 1, StructuralAccess::MutableBorrow),
        ],
        body_cap,
    );
    super::licm::hoist_loop_invariants(
        &mut func_cap,
        &env,
        vec_class,
        &HashMap::new(),
        &HashSet::new(),
    );
    let hoisted_count = func_cap.blocks[0]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::PackedLoad128 { .. }))
        .count();
    assert!(
        (1..=2).contains(&hoisted_count),
        "expected pressure cap to hoist 1..=2 loads on x86-64 (16 XMM regs), got {hoisted_count}"
    );
}

#[test]
fn licm_hoists_slice_descriptor_base_pointers_and_dce_eliminates_dead_length_loads() {
    use calling_conventions::{ValueClass, ValuePlacement, ValueShape};
    use selected_instructions::{
        SelectedBlocks, SelectedMemoryAccess, SelectedMemoryAccessOrigin, SelectedMemoryAccessRole,
        SelectedSuccessor, SelectedSuccessorRole,
    };
    use semantic_vocabulary::{PlaceId, StructuralTypeId};
    use std::collections::{HashMap, HashSet};
    use target_vocabulary::{
        LegalizedCallUnitParameter, LegalizedStructuralContract, TargetStructuralParameter,
    };
    use terminal_psi::{
        ByteSequenceCarrier, StructuralAccess, StructuralMultiplicity,
        StructuralParameterDeclaration, StructuralTypeDeclaration, StructuralTypeShape,
        TerminalIdentityIndex,
    };

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let load64_key = keys.load64.unwrap();
    let copy_key = keys.copy_i64;
    let bva_key = keys.add_i64;
    let sub_key = keys.subtract_i64;
    let load128_key = keys.packed_load_128.unwrap();
    let store128_key = keys.packed_store_128.unwrap();
    let jump_key = keys.jump;
    let br_key = keys.conditional_branch;
    let ret_key = keys.return_unit;
    let u64_type = || ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let load64_row = env.constraint(load64_key).unwrap();
    let copy_row = env.constraint(copy_key).unwrap();
    let bva_row = env.constraint(bva_key).unwrap();
    let sub_row = env.constraint(sub_key).unwrap();
    let load128_row = env.constraint(load128_key).unwrap();
    let store128_row = env.constraint(store128_key).unwrap();
    let br_row = env.constraint(br_key).unwrap();

    let gpr_class = load64_row.operands[0].class;
    let vec_class = load128_row.operands[1].class;

    let place_src = PlaceId::new(1).unwrap();
    let place_dst = PlaceId::new(2).unwrap();
    let ty_src = StructuralTypeId::new(1).unwrap();
    let ty_dst = StructuralTypeId::new(2).unwrap();

    let mk_param = |place: PlaceId,
                    position: u32,
                    structural_type: StructuralTypeId,
                    access: StructuralAccess| {
        let shape = ValueShape {
            class: ValueClass::Integer,
            byte_size: 8,
            alignment: 8,
        };
        LegalizedCallUnitParameter {
            semantic: StructuralParameterDeclaration {
                place,
                position,
                structural_type,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access,
                qualifications: vec![],
                projected_qualifications: vec![],
                additional_input_qualifications: vec![],
            },
            target: TargetStructuralParameter {
                place,
                structural_type,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access,
                projected_qualifications: vec![],
                shape,
                placement: ValuePlacement {
                    shape,
                    locations: vec![],
                },
            },
        }
    };

    let src_v = VirtualRegisterId(0);
    let dst_v = VirtualRegisterId(1);
    let idx_v = VirtualRegisterId(2);
    let src_copy = VirtualRegisterId(3);
    let src_ptr1 = VirtualRegisterId(4);
    let src_ptr2 = VirtualRegisterId(5);
    let src_addr1 = VirtualRegisterId(6);
    let src_addr2 = VirtualRegisterId(7);
    let vec1 = VirtualRegisterId(8);
    let vec2 = VirtualRegisterId(9);
    let dst_ptr1 = VirtualRegisterId(10);
    let dst_len1 = VirtualRegisterId(11);
    let dead_sub = VirtualRegisterId(12);
    let dst_addr1 = VirtualRegisterId(13);
    let dst_ptr2 = VirtualRegisterId(14);
    let dst_len2 = VirtualRegisterId(15);
    let dst_addr2 = VirtualRegisterId(16);

    let vregs = vec![
        VirtualRegister {
            id: src_v,
            class: gpr_class,
            scalar_type: u64_type(),
            origin: VirtualRegisterOrigin::StructuralParameter {
                place: place_src,
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: dst_v,
            class: gpr_class,
            scalar_type: u64_type(),
            origin: VirtualRegisterOrigin::StructuralParameter {
                place: place_dst,
                parameter_index: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: idx_v,
            class: gpr_class,
            scalar_type: u64_type(),
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 2,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: src_copy,
            class: gpr_class,
            scalar_type: u64_type(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(10),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: src_ptr1,
            class: gpr_class,
            scalar_type: u64_type(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(11),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: src_ptr2,
            class: gpr_class,
            scalar_type: u64_type(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(12),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: src_addr1,
            class: gpr_class,
            scalar_type: u64_type(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(13),
                operand: 2,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: src_addr2,
            class: gpr_class,
            scalar_type: u64_type(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(14),
                operand: 2,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: vec1,
            class: vec_class,
            scalar_type: super::packed_vector_scalar_type(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(15),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: vec2,
            class: vec_class,
            scalar_type: super::packed_vector_scalar_type(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(16),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: dst_ptr1,
            class: gpr_class,
            scalar_type: u64_type(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(17),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: dst_len1,
            class: gpr_class,
            scalar_type: u64_type(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(18),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: dead_sub,
            class: gpr_class,
            scalar_type: u64_type(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(19),
                operand: 2,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: dst_addr1,
            class: gpr_class,
            scalar_type: u64_type(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(20),
                operand: 2,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: dst_ptr2,
            class: gpr_class,
            scalar_type: u64_type(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(22),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: dst_len2,
            class: gpr_class,
            scalar_type: u64_type(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(23),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: dst_addr2,
            class: gpr_class,
            scalar_type: u64_type(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(24),
                operand: 2,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];

    let body_insts = vec![
        SelectedInstruction {
            id: SelectedInstructionId(10),
            kind: SelectedInstructionKind::CopyI64,
            constraint: copy_key,
            operands: vec![op_from(copy_row, 0, src_v), op_from(copy_row, 1, src_copy)],
            implicit_uses: copy_row.implicit_uses.clone(),
            implicit_defs: copy_row.implicit_defs.clone(),
            clobbers: copy_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(11),
            kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
            constraint: load64_key,
            operands: vec![
                op_from(load64_row, 0, src_copy),
                op_from(load64_row, 1, src_ptr1),
            ],
            implicit_uses: load64_row.implicit_uses.clone(),
            implicit_defs: load64_row.implicit_defs.clone(),
            clobbers: load64_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(12),
            kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
            constraint: load64_key,
            operands: vec![
                op_from(load64_row, 0, src_copy),
                op_from(load64_row, 1, src_ptr2),
            ],
            implicit_uses: load64_row.implicit_uses.clone(),
            implicit_defs: load64_row.implicit_defs.clone(),
            clobbers: load64_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(13),
            kind: SelectedInstructionKind::ByteViewAddress,
            constraint: bva_key,
            operands: vec![
                op_from(bva_row, 0, src_ptr1),
                op_from(bva_row, 1, idx_v),
                op_from(bva_row, 2, src_addr1),
            ],
            implicit_uses: bva_row.implicit_uses.clone(),
            implicit_defs: bva_row.implicit_defs.clone(),
            clobbers: bva_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(14),
            kind: SelectedInstructionKind::ByteViewAddress,
            constraint: bva_key,
            operands: vec![
                op_from(bva_row, 0, src_ptr2),
                op_from(bva_row, 1, idx_v),
                op_from(bva_row, 2, src_addr2),
            ],
            implicit_uses: bva_row.implicit_uses.clone(),
            implicit_defs: bva_row.implicit_defs.clone(),
            clobbers: bva_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(15),
            kind: SelectedInstructionKind::PackedLoad128 { byte_offset: 0 },
            constraint: load128_key,
            operands: vec![
                op_from(load128_row, 0, src_addr1),
                op_from(load128_row, 1, vec1),
            ],
            implicit_uses: load128_row.implicit_uses.clone(),
            implicit_defs: load128_row.implicit_defs.clone(),
            clobbers: load128_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(16),
            kind: SelectedInstructionKind::PackedLoad128 { byte_offset: 16 },
            constraint: load128_key,
            operands: vec![
                op_from(load128_row, 0, src_addr2),
                op_from(load128_row, 1, vec2),
            ],
            implicit_uses: load128_row.implicit_uses.clone(),
            implicit_defs: load128_row.implicit_defs.clone(),
            clobbers: load128_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(17),
            kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
            constraint: load64_key,
            operands: vec![
                op_from(load64_row, 0, dst_v),
                op_from(load64_row, 1, dst_ptr1),
            ],
            implicit_uses: load64_row.implicit_uses.clone(),
            implicit_defs: load64_row.implicit_defs.clone(),
            clobbers: load64_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(18),
            kind: SelectedInstructionKind::Load64 { byte_offset: 8 },
            constraint: load64_key,
            operands: vec![
                op_from(load64_row, 0, dst_v),
                op_from(load64_row, 1, dst_len1),
            ],
            implicit_uses: load64_row.implicit_uses.clone(),
            implicit_defs: load64_row.implicit_defs.clone(),
            clobbers: load64_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(19),
            kind: SelectedInstructionKind::WrappingSubtractI64,
            constraint: sub_key,
            operands: vec![
                op_from(sub_row, 0, dst_len1),
                op_from(sub_row, 1, idx_v),
                op_from(sub_row, 2, dead_sub),
            ],
            implicit_uses: sub_row.implicit_uses.clone(),
            implicit_defs: sub_row.implicit_defs.clone(),
            clobbers: sub_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(20),
            kind: SelectedInstructionKind::ByteViewAddress,
            constraint: bva_key,
            operands: vec![
                op_from(bva_row, 0, dst_ptr1),
                op_from(bva_row, 1, idx_v),
                op_from(bva_row, 2, dst_addr1),
            ],
            implicit_uses: bva_row.implicit_uses.clone(),
            implicit_defs: bva_row.implicit_defs.clone(),
            clobbers: bva_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(21),
            kind: SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
            constraint: store128_key,
            operands: vec![
                op_from(store128_row, 0, dst_addr1),
                op_from(store128_row, 1, vec1),
            ],
            implicit_uses: store128_row.implicit_uses.clone(),
            implicit_defs: store128_row.implicit_defs.clone(),
            clobbers: store128_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(22),
            kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
            constraint: load64_key,
            operands: vec![
                op_from(load64_row, 0, dst_v),
                op_from(load64_row, 1, dst_ptr2),
            ],
            implicit_uses: load64_row.implicit_uses.clone(),
            implicit_defs: load64_row.implicit_defs.clone(),
            clobbers: load64_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(23),
            kind: SelectedInstructionKind::Load64 { byte_offset: 8 },
            constraint: load64_key,
            operands: vec![
                op_from(load64_row, 0, dst_v),
                op_from(load64_row, 1, dst_len2),
            ],
            implicit_uses: load64_row.implicit_uses.clone(),
            implicit_defs: load64_row.implicit_defs.clone(),
            clobbers: load64_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(24),
            kind: SelectedInstructionKind::ByteViewAddress,
            constraint: bva_key,
            operands: vec![
                op_from(bva_row, 0, dst_ptr2),
                op_from(bva_row, 1, idx_v),
                op_from(bva_row, 2, dst_addr2),
            ],
            implicit_uses: bva_row.implicit_uses.clone(),
            implicit_defs: bva_row.implicit_defs.clone(),
            clobbers: bva_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(25),
            kind: SelectedInstructionKind::PackedStore128 { byte_offset: 16 },
            constraint: store128_key,
            operands: vec![
                op_from(store128_row, 0, dst_addr2),
                op_from(store128_row, 1, vec2),
            ],
            implicit_uses: store128_row.implicit_uses.clone(),
            implicit_defs: store128_row.implicit_defs.clone(),
            clobbers: store128_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        },
    ];

    let mk_jump = |id: u32, target: u32, src_blk: u64, edge: u64| SelectedTerminator::Jump {
        instruction: SelectedInstruction {
            id: SelectedInstructionId(id),
            kind: SelectedInstructionKind::Jump,
            constraint: jump_key,
            operands: vec![],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        successor: SelectedSuccessor {
            block: SelectedBlockId(target),
            role: SelectedSuccessorRole::Semantic,
            source_target: BlockId::new(src_blk).unwrap(),
            psi_edge: Some(EdgeId::new(edge).unwrap()),
            structural_case: None,
            bindings: vec![],
            structural_bindings: vec![],
            work: vec![],
        },
    };

    let mut func = base_function(vec![], vregs, vec![], SelectedInstructionId(99), ret_key);
    Arc::make_mut(&mut func.contracts).structural = Some(LegalizedStructuralContract {
        result: None,
        structural_types: vec![
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                quotient_carrier: None,
                id: ty_src,
                identity: TerminalIdentityIndex(1),
                owns_linear_claim: false,
                no_code_affine_cleanup: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                shape: StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                    access: Some(StructuralAccess::SharedBorrow),
                }),
            },
            StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                requires: Vec::new(),
                quotient_carrier: None,
                id: ty_dst,
                identity: TerminalIdentityIndex(2),
                owns_linear_claim: false,
                no_code_affine_cleanup: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                descriptor_cleanup: false,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                scalar_restriction: None,
                shape: StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                    access: Some(StructuralAccess::MutableBorrow),
                }),
            },
        ]
        .into(),
        parameters: vec![
            mk_param(place_src, 0, ty_src, StructuralAccess::SharedBorrow),
            mk_param(place_dst, 1, ty_dst, StructuralAccess::MutableBorrow),
        ],
        structural_places: vec![],
        entry_claims: vec![],
        published_service_ceiling: vec![],
    });
    Arc::make_mut(&mut func.contracts).memory_accesses = vec![
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(11),
            origin: SelectedMemoryAccessOrigin::Block(BlockId::new(3).unwrap()),
            place: place_src,
            byte_offset: 0,
            byte_count: 8,
            role: SelectedMemoryAccessRole::ReadPlace,
        },
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(17),
            origin: SelectedMemoryAccessOrigin::Block(BlockId::new(3).unwrap()),
            place: place_dst,
            byte_offset: 0,
            byte_count: 8,
            role: SelectedMemoryAccessRole::ReadPlace,
        },
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(21),
            origin: SelectedMemoryAccessOrigin::Block(BlockId::new(3).unwrap()),
            place: place_dst,
            byte_offset: 0,
            byte_count: 16,
            role: SelectedMemoryAccessRole::WriteBacking,
        },
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(25),
            origin: SelectedMemoryAccessOrigin::Block(BlockId::new(3).unwrap()),
            place: place_dst,
            byte_offset: 16,
            byte_count: 16,
            role: SelectedMemoryAccessRole::WriteBacking,
        },
    ];
    func.blocks = SelectedBlocks::from(vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![],
            terminator: mk_jump(1, 1, 2, 1),
        },
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::ConditionalBranchNonZero,
                    constraint: br_key,
                    operands: vec![],
                    implicit_uses: br_row.implicit_uses.clone(),
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                when_nonzero: SelectedSuccessor {
                    block: SelectedBlockId(2),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(3).unwrap(),
                    psi_edge: Some(EdgeId::new(2).unwrap()),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
                when_zero: SelectedSuccessor {
                    block: SelectedBlockId(3),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(4).unwrap(),
                    psi_edge: Some(EdgeId::new(3).unwrap()),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: body_insts,
            terminator: mk_jump(90, 1, 2, 4),
        },
        SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
            instructions: vec![],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(91),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: ret_key,
                    operands: vec![],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(5).unwrap(),
            },
        },
    ]);

    let empty_slots = HashMap::new();
    let empty_non_escaping = HashSet::new();
    let empty_edge_reads = HashMap::new();
    let empty_multi_def = HashSet::new();
    let empty_folded = HashSet::new();

    super::cleanup::dce_and_copy_prop(
        &mut func,
        &empty_slots,
        &empty_non_escaping,
        &empty_edge_reads,
        &empty_multi_def,
        &empty_folded,
    );
    let hoisted = super::licm::hoist_loop_invariants(
        &mut func,
        &env,
        vec_class,
        &empty_slots,
        &empty_multi_def,
    );
    assert!(
        hoisted,
        "expected src.ptr and dst.ptr to hoist to preheader"
    );
    super::cleanup::dce_and_copy_prop(
        &mut func,
        &empty_slots,
        &empty_non_escaping,
        &empty_edge_reads,
        &empty_multi_def,
        &empty_folded,
    );

    let preheader_load64s = func.blocks[0]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { byte_offset: 0 }))
        .count();
    let loop_load64s = func.blocks[2]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
        .count();
    let any_len_load = func.blocks.iter().any(|b| {
        b.instructions
            .iter()
            .any(|i| matches!(i.kind, SelectedInstructionKind::Load64 { byte_offset: 8 }))
    });
    let any_dead_sub = func.blocks.iter().any(|b| {
        b.instructions
            .iter()
            .any(|i| matches!(i.kind, SelectedInstructionKind::WrappingSubtractI64))
    });
    let loop_bvas = func.blocks[2]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::ByteViewAddress))
        .count();

    assert_eq!(
        preheader_load64s, 2,
        "expected exactly 2 hoisted Load64(0) in preheader (src.ptr + dst.ptr)"
    );
    assert_eq!(loop_load64s, 0, "expected 0 Load64 remaining in loop body");
    assert!(!any_len_load, "expected dead .len Load64(8) to be deleted");
    assert!(
        !any_dead_sub,
        "expected dead sub consuming .len to be deleted"
    );
    assert_eq!(
        loop_bvas, 2,
        "expected CSE to merge duplicate src and dst ByteViewAddress into 1 each"
    );
}

#[test]
fn licm_and_dce_refuse_mutable_non_view_and_written_descriptor_load64() {
    use calling_conventions::{ValueClass, ValuePlacement, ValueShape};
    use selected_instructions::{
        SelectedBlocks, SelectedMemoryAccess, SelectedMemoryAccessOrigin, SelectedMemoryAccessRole,
        SelectedSuccessor, SelectedSuccessorRole,
    };
    use semantic_vocabulary::{PlaceId, StructuralTypeId};
    use std::collections::{HashMap, HashSet};
    use target_vocabulary::{
        LegalizedCallUnitParameter, LegalizedStructuralContract, TargetStructuralParameter,
    };
    use terminal_psi::{
        ByteSequenceCarrier, StructuralAccess, StructuralMultiplicity,
        StructuralParameterDeclaration, StructuralTypeDeclaration, StructuralTypeShape,
        TerminalIdentityIndex,
    };

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let load64_key = keys.load64.unwrap();
    let store_key = keys.store.unwrap();
    let jump_key = keys.jump;
    let br_key = keys.conditional_branch;
    let ret_key = keys.return_unit;
    let u64_type = || ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

    let load64_row = env.constraint(load64_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let br_row = env.constraint(br_key).unwrap();

    let gpr_class = load64_row.operands[0].class;
    let vec_class = env
        .constraint(keys.packed_load_128.unwrap())
        .unwrap()
        .operands[1]
        .class;

    let place_mut = PlaceId::new(1).unwrap();
    let place_view = PlaceId::new(2).unwrap();
    let ty_non_view = StructuralTypeId::new(1).unwrap();
    let ty_view = StructuralTypeId::new(2).unwrap();

    let mk_param = |place: PlaceId,
                    position: u32,
                    structural_type: StructuralTypeId,
                    access: StructuralAccess| {
        let shape = ValueShape {
            class: ValueClass::Integer,
            byte_size: 8,
            alignment: 8,
        };
        LegalizedCallUnitParameter {
            semantic: StructuralParameterDeclaration {
                place,
                position,
                structural_type,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access,
                qualifications: vec![],
                projected_qualifications: vec![],
                additional_input_qualifications: vec![],
            },
            target: TargetStructuralParameter {
                place,
                structural_type,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access,
                projected_qualifications: vec![],
                shape,
                placement: ValuePlacement {
                    shape,
                    locations: vec![],
                },
            },
        }
    };

    let mut_ptr = VirtualRegisterId(0);
    let view_ptr = VirtualRegisterId(1);
    let val_a = VirtualRegisterId(2);
    let val_b = VirtualRegisterId(3);

    let vregs = vec![
        VirtualRegister {
            id: mut_ptr,
            class: gpr_class,
            scalar_type: u64_type(),
            origin: VirtualRegisterOrigin::StructuralParameter {
                place: place_mut,
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: view_ptr,
            class: gpr_class,
            scalar_type: u64_type(),
            origin: VirtualRegisterOrigin::StructuralParameter {
                place: place_view,
                parameter_index: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: val_a,
            class: gpr_class,
            scalar_type: u64_type(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(10),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: val_b,
            class: gpr_class,
            scalar_type: u64_type(),
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: SelectedInstructionId(11),
                operand: 1,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];

    // Both Load64s must stay inside the loop:
    // - `mut_ptr` is a non-view MutableBorrow whose backing memory can be mutated.
    // - `view_ptr` is a view descriptor whose own place has a `WritePlace` inside the loop.
    let body_insts = vec![
        SelectedInstruction {
            id: SelectedInstructionId(10),
            kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
            constraint: load64_key,
            operands: vec![
                op_from(load64_row, 0, mut_ptr),
                op_from(load64_row, 1, val_a),
            ],
            implicit_uses: load64_row.implicit_uses.clone(),
            implicit_defs: load64_row.implicit_defs.clone(),
            clobbers: load64_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(11),
            kind: SelectedInstructionKind::Load64 { byte_offset: 0 },
            constraint: load64_key,
            operands: vec![
                op_from(load64_row, 0, view_ptr),
                op_from(load64_row, 1, val_b),
            ],
            implicit_uses: load64_row.implicit_uses.clone(),
            implicit_defs: load64_row.implicit_defs.clone(),
            clobbers: load64_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        },
        SelectedInstruction {
            id: SelectedInstructionId(12),
            kind: SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            constraint: store_key,
            operands: vec![
                op_from(store_row, 0, view_ptr),
                op_from(store_row, 1, val_b),
            ],
            implicit_uses: store_row.implicit_uses.clone(),
            implicit_defs: store_row.implicit_defs.clone(),
            clobbers: store_row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        },
    ];

    let mk_jump = |id: u32, target: u32, src_blk: u64, edge: u64| SelectedTerminator::Jump {
        instruction: SelectedInstruction {
            id: SelectedInstructionId(id),
            kind: SelectedInstructionKind::Jump,
            constraint: jump_key,
            operands: vec![],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: SelectedInstructionProvenance::default(),
        },
        successor: SelectedSuccessor {
            block: SelectedBlockId(target),
            role: SelectedSuccessorRole::Semantic,
            source_target: BlockId::new(src_blk).unwrap(),
            psi_edge: Some(EdgeId::new(edge).unwrap()),
            structural_case: None,
            bindings: vec![],
            structural_bindings: vec![],
            work: vec![],
        },
    };

    let mut func = base_function(vec![], vregs, vec![], SelectedInstructionId(99), ret_key);
    Arc::make_mut(&mut func.contracts).structural = Some(LegalizedStructuralContract {
        result: None,
        structural_types: vec![StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            quotient_carrier: None,
            id: ty_view,
            identity: TerminalIdentityIndex(1),
            owns_linear_claim: false,
            no_code_affine_cleanup: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            scalar_restriction: None,
            shape: StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(StructuralAccess::MutableBorrow),
            }),
        }]
        .into(),
        parameters: vec![
            mk_param(place_mut, 0, ty_non_view, StructuralAccess::MutableBorrow),
            mk_param(place_view, 1, ty_view, StructuralAccess::MutableBorrow),
        ],
        structural_places: vec![],
        entry_claims: vec![],
        published_service_ceiling: vec![],
    });
    Arc::make_mut(&mut func.contracts).memory_accesses = vec![SelectedMemoryAccess {
        instruction: SelectedInstructionId(12),
        origin: SelectedMemoryAccessOrigin::Block(BlockId::new(3).unwrap()),
        place: place_view,
        byte_offset: 0,
        byte_count: 8,
        role: SelectedMemoryAccessRole::WritePlace,
    }];
    func.blocks = SelectedBlocks::from(vec![
        SelectedBlock {
            id: SelectedBlockId(0),
            origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
            instructions: vec![],
            terminator: mk_jump(1, 1, 2, 1),
        },
        SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![],
            terminator: SelectedTerminator::ConditionalBranch {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(2),
                    kind: SelectedInstructionKind::ConditionalBranchNonZero,
                    constraint: br_key,
                    operands: vec![],
                    implicit_uses: br_row.implicit_uses.clone(),
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                when_nonzero: SelectedSuccessor {
                    block: SelectedBlockId(2),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(3).unwrap(),
                    psi_edge: Some(EdgeId::new(2).unwrap()),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
                when_zero: SelectedSuccessor {
                    block: SelectedBlockId(3),
                    role: SelectedSuccessorRole::Semantic,
                    source_target: BlockId::new(4).unwrap(),
                    psi_edge: Some(EdgeId::new(3).unwrap()),
                    structural_case: None,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                },
            },
        },
        SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: body_insts,
            terminator: mk_jump(90, 1, 2, 4),
        },
        SelectedBlock {
            id: SelectedBlockId(3),
            origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
            instructions: vec![],
            terminator: SelectedTerminator::Return {
                instruction: SelectedInstruction {
                    id: SelectedInstructionId(91),
                    kind: SelectedInstructionKind::ReturnUnit,
                    constraint: ret_key,
                    operands: vec![],
                    implicit_uses: vec![],
                    implicit_defs: vec![],
                    clobbers: vec![],
                    provenance: SelectedInstructionProvenance::default(),
                },
                psi_return_edge: EdgeId::new(5).unwrap(),
            },
        },
    ]);

    let empty_slots = HashMap::new();
    let empty_non_escaping = HashSet::new();
    let empty_edge_reads = HashMap::new();
    let empty_multi_def = HashSet::new();
    let empty_folded = HashSet::new();

    super::cleanup::dce_and_copy_prop(
        &mut func,
        &empty_slots,
        &empty_non_escaping,
        &empty_edge_reads,
        &empty_multi_def,
        &empty_folded,
    );
    let hoisted = super::licm::hoist_loop_invariants(
        &mut func,
        &env,
        vec_class,
        &empty_slots,
        &empty_multi_def,
    );
    assert!(
        !hoisted,
        "must not hoist Load64 from non-view MutableBorrow or written view descriptor"
    );
    let loop_load64s = func.blocks[2]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
        .count();
    assert_eq!(
        loop_load64s, 2,
        "both non-view MutableBorrow and written descriptor Load64 must stay in loop body"
    );
}

#[test]
fn aarch64_scalar_float_load_add_store_folds_to_packed_load_and_store_without_fmov_roundtrip() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let load32_key = keys.load32.unwrap();
    let load32_idx_key = keys.scaled_indexed_load.unwrap();
    let b2f32_key = keys.bits_to_float32.unwrap();
    let f322b_key = keys.float32_to_bits.unwrap();
    let bin_key = keys.scalar_float_binary_reg.unwrap();
    let store_key = keys.store.unwrap();
    let ret_key = keys.return_unit;

    let load32_row = env.constraint(load32_key).unwrap();
    let load32_idx_row = env.constraint(load32_idx_key).unwrap();
    let b2f32_row = env.constraint(b2f32_key).unwrap();
    let f322b_row = env.constraint(f322b_key).unwrap();
    let bin_row = env.constraint(bin_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();

    let gp_class = load32_row.operands[0].class;
    let f64_class = bin_row.operands[0].class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let f32_ty = ScalarType::IeeeFloat(semantic_vocabulary::IeeeFloatFormat::Binary32);

    let mk_entry = |id: u32, param_idx: usize| VirtualRegister {
        id: VirtualRegisterId(id),
        scalar_type: u64_ty,
        class: gp_class,
        origin: VirtualRegisterOrigin::EntryParameter {
            source_value: ValueId::new(u64::from(id) + 1).unwrap(),
            parameter_index: param_idx,
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let mk_res = |id: u32, inst: u32, is_fp: bool| VirtualRegister {
        id: VirtualRegisterId(id),
        scalar_type: if is_fp { f32_ty } else { u64_ty },
        class: if is_fp { f64_class } else { gp_class },
        origin: VirtualRegisterOrigin::InstructionResult {
            source_value: ValueId::new(u64::from(id) + 1).unwrap(),
            instruction: SelectedInstructionId(inst),
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   key: register_model::RegisterConstraintKey,
                   row: &register_model::RegisterInstructionConstraint,
                   ops: &[u32]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: row
            .operands
            .iter()
            .zip(ops)
            .map(|(c, &v)| SelectedOperand {
                operand: c.operand,
                virtual_register: VirtualRegisterId(v),
                access: c.access,
                class: c.class,
                fixed_view: c.fixed_view,
                tied_to: c.tied_to,
                early_clobber: c.early_clobber,
            })
            .collect(),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance: SelectedInstructionProvenance::default(),
    };

    let form = selected_instructions::IeeeFloatArithmeticForm {
        format: semantic_vocabulary::IeeeFloatFormat::Binary32,
        operation: selected_instructions::IeeeFloatArithmeticOperation::Add,
    };

    // out_ptr (0), fv_ptr (1), idx (2)
    // 0: g0 = Load32 [out_ptr + 0]
    // 1: g1 = Load32Indexed [fv_ptr, idx]
    // 2: f0 = BitsToFloat32(g0)
    // 3: f1 = BitsToFloat32(g1)
    // 4: f2 = ScalarFloatBinaryReg(Add, f0, f1)
    // 5: g2 = Float32ToBits(f2)
    // 6: Store(4) [out_ptr + 0] = g2
    let vregs = vec![
        mk_entry(0, 0),
        mk_entry(1, 1),
        mk_entry(2, 2),
        mk_res(3, 0, false),
        mk_res(4, 1, false),
        mk_res(5, 2, true),
        mk_res(6, 3, true),
        mk_res(7, 4, true),
        mk_res(8, 5, false),
    ];
    let insts = vec![
        mk_inst(
            0,
            SelectedInstructionKind::Load32 { byte_offset: 0 },
            load32_key,
            load32_row,
            &[0, 3],
        ),
        mk_inst(
            1,
            SelectedInstructionKind::Load32Indexed,
            load32_idx_key,
            load32_idx_row,
            &[1, 2, 4],
        ),
        mk_inst(
            2,
            SelectedInstructionKind::BitsToFloat32,
            b2f32_key,
            b2f32_row,
            &[3, 5],
        ),
        mk_inst(
            3,
            SelectedInstructionKind::BitsToFloat32,
            b2f32_key,
            b2f32_row,
            &[4, 6],
        ),
        mk_inst(
            4,
            SelectedInstructionKind::ScalarFloatBinaryReg { form },
            bin_key,
            bin_row,
            &[5, 6, 7],
        ),
        mk_inst(
            5,
            SelectedInstructionKind::Float32ToBits,
            f322b_key,
            f322b_row,
            &[7, 8],
        ),
        mk_inst(
            6,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 4,
            },
            store_key,
            store_row,
            &[0, 8],
        ),
    ];

    let mut funcs = vec![base_function(
        vec![],
        vregs,
        insts,
        SelectedInstructionId(7),
        ret_key,
    )];
    promote_and_simplify(&mut funcs, &env).unwrap();

    let kinds: Vec<_> = funcs[0].blocks[0]
        .instructions
        .iter()
        .map(|i| i.kind)
        .collect();
    assert_eq!(
        kinds
            .iter()
            .filter(|k| matches!(k, SelectedInstructionKind::PackedLoad32ZeroExtend { .. }))
            .count(),
        2,
        "both Load32 and Load32Indexed feeding BitsToFloat32 must fold to PackedLoad32ZeroExtend: {kinds:?}"
    );
    assert_eq!(
        kinds
            .iter()
            .filter(|k| matches!(k, SelectedInstructionKind::PackedStore32 { .. }))
            .count(),
        1,
        "Float32ToBits feeding 4-byte Store must fold to PackedStore32: {kinds:?}"
    );
    assert!(
        !kinds.iter().any(|k| matches!(
            k,
            SelectedInstructionKind::BitsToFloat32
                | SelectedInstructionKind::Float32ToBits
                | SelectedInstructionKind::Load32 { .. }
                | SelectedInstructionKind::Load32Indexed
                | SelectedInstructionKind::Store { byte_size: 4, .. }
        )),
        "no cross-domain BitsToFloat32/Float32ToBits or integer Load32/Store(4) should remain: {kinds:?}"
    );
}

#[test]
fn four_arbitrary_u32_local_stores_pack_via_gpr64_pair_without_stack_load() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let store_key = keys.store.unwrap();
    let add_f32_key = keys.packed_add_f32x4.unwrap();
    let ret_key = keys.return_unit;

    let fa_row = env.constraint(fa_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();
    let add_f32_row = env.constraint(add_f32_key).unwrap();

    let gp_class = fa_row.operands[0].class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let slot = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };

    let mk_entry = |id: u32, param_idx: usize| VirtualRegister {
        id: VirtualRegisterId(id),
        scalar_type: u64_ty,
        class: gp_class,
        origin: VirtualRegisterOrigin::EntryParameter {
            source_value: ValueId::new(u64::from(id) + 1).unwrap(),
            parameter_index: param_idx,
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let mk_res = |id: u32, inst: u32| VirtualRegister {
        id: VirtualRegisterId(id),
        scalar_type: u64_ty,
        class: gp_class,
        origin: VirtualRegisterOrigin::InstructionResult {
            source_value: ValueId::new(u64::from(id) + 1).unwrap(),
            instruction: SelectedInstructionId(inst),
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   key: register_model::RegisterConstraintKey,
                   row: &register_model::RegisterInstructionConstraint,
                   ops: &[u32]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: row
            .operands
            .iter()
            .zip(ops)
            .map(|(c, &v)| SelectedOperand {
                operand: c.operand,
                virtual_register: VirtualRegisterId(v),
                access: c.access,
                class: c.class,
                fixed_view: c.fixed_view,
                tied_to: c.tied_to,
                early_clobber: c.early_clobber,
            })
            .collect(),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance: SelectedInstructionProvenance::default(),
    };

    // Entry params: 0..3 = four distinct 32-bit lanes, 4 = rhs_ext, 5 = out_ext
    // 0: p = FrameAddress(slot, 0)
    // 1..4: Store(4) [p + 0/4/8/12] = g0..g3
    // 5: PackedAddF32x4(p, rhs_ext, out_ext)
    let vregs = vec![
        mk_entry(0, 0),
        mk_entry(1, 1),
        mk_entry(2, 2),
        mk_entry(3, 3),
        mk_entry(4, 4),
        mk_entry(5, 5),
        mk_res(6, 0),
    ];
    let insts = vec![
        mk_inst(
            0,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            fa_key,
            fa_row,
            &[6],
        ),
        mk_inst(
            1,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 4,
            },
            store_key,
            store_row,
            &[6, 0],
        ),
        mk_inst(
            2,
            SelectedInstructionKind::Store {
                byte_offset: 4,
                byte_size: 4,
            },
            store_key,
            store_row,
            &[6, 1],
        ),
        mk_inst(
            3,
            SelectedInstructionKind::Store {
                byte_offset: 8,
                byte_size: 4,
            },
            store_key,
            store_row,
            &[6, 2],
        ),
        mk_inst(
            4,
            SelectedInstructionKind::Store {
                byte_offset: 12,
                byte_size: 4,
            },
            store_key,
            store_row,
            &[6, 3],
        ),
        mk_inst(
            5,
            SelectedInstructionKind::PackedAddF32x4,
            add_f32_key,
            add_f32_row,
            &[6, 4, 5],
        ),
    ];

    let slots = vec![SelectedLocalStorageSlot {
        id: slot,
        byte_size: 16,
        alignment: 16,
    }];
    let mut funcs = vec![base_function(
        slots,
        vregs,
        insts,
        SelectedInstructionId(6),
        ret_key,
    )];
    promote_and_simplify(&mut funcs, &env).unwrap();

    let kinds: Vec<_> = funcs[0].blocks[0]
        .instructions
        .iter()
        .map(|i| i.kind)
        .collect();
    assert!(
        kinds
            .iter()
            .any(|k| matches!(k, SelectedInstructionKind::PackedFromGpr64Pair)),
        "4 distinct 32-bit local stores must pack via PackedFromGpr64Pair: {kinds:?}"
    );
    assert!(
        !kinds
            .iter()
            .any(|k| matches!(k, SelectedInstructionKind::Store { byte_size: 4, .. })),
        "local 4-byte stack stores must be eliminated once packed in registers: {kinds:?}"
    );
}

#[test]
fn local_slot_load64_after_vec_store_forwards_to_packed_extract_without_flush() {
    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = env.selected_keys();
    let fa_key = keys.frame_address.unwrap();
    let add_f32_key = keys.packed_add_f32x4.unwrap();
    let load64_key = keys.load64.unwrap();
    let store_key = keys.store.unwrap();
    let ret_key = keys.return_unit;

    let fa_row = env.constraint(fa_key).unwrap();
    let add_f32_row = env.constraint(add_f32_key).unwrap();
    let load64_row = env.constraint(load64_key).unwrap();
    let store_row = env.constraint(store_key).unwrap();

    let gp_class = fa_row.operands[0].class;
    let u64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let slot = LocalStorageSlotId::Inlined {
        call_site: 0,
        slot_index: 0,
    };

    let mk_entry = |id: u32, param_idx: usize| VirtualRegister {
        id: VirtualRegisterId(id),
        scalar_type: u64_ty,
        class: gp_class,
        origin: VirtualRegisterOrigin::EntryParameter {
            source_value: ValueId::new(u64::from(id) + 1).unwrap(),
            parameter_index: param_idx,
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let mk_res = |id: u32, inst: u32| VirtualRegister {
        id: VirtualRegisterId(id),
        scalar_type: u64_ty,
        class: gp_class,
        origin: VirtualRegisterOrigin::InstructionResult {
            source_value: ValueId::new(u64::from(id) + 1).unwrap(),
            instruction: SelectedInstructionId(inst),
        },
        definition_site: None,
        entry_fixed_view: None,
    };
    let mk_inst = |id: u32,
                   kind: SelectedInstructionKind,
                   key: register_model::RegisterConstraintKey,
                   row: &register_model::RegisterInstructionConstraint,
                   ops: &[u32]| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: key,
        operands: row
            .operands
            .iter()
            .zip(ops)
            .map(|(c, &v)| SelectedOperand {
                operand: c.operand,
                virtual_register: VirtualRegisterId(v),
                access: c.access,
                class: c.class,
                fixed_view: c.fixed_view,
                tied_to: c.tied_to,
                early_clobber: c.early_clobber,
            })
            .collect(),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance: SelectedInstructionProvenance::default(),
    };

    // Entry params: 0 = lhs_ext, 1 = rhs_ext, 2 = out_ext
    // 0: p = FrameAddress(slot, 0)
    // 1: PackedAddF32x4(lhs_ext, rhs_ext, p) -> writes 16-byte vector to slot
    // 2: lo = Load64 [p + 0]
    // 3: hi = Load64 [p + 8]
    // 4: sum = WrappingAddI64(lo, hi) -> genuinely consumes both GPR halves
    // 5: Store(8) [out_ext + 0] = sum
    let add_i64_key = keys.add_i64;
    let add_i64_row = env.constraint(add_i64_key).unwrap();
    let vregs = vec![
        mk_entry(0, 0),
        mk_entry(1, 1),
        mk_entry(2, 2),
        mk_res(3, 0),
        mk_res(4, 2),
        mk_res(5, 3),
        mk_res(6, 4),
    ];
    let insts = vec![
        mk_inst(
            0,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            fa_key,
            fa_row,
            &[3],
        ),
        mk_inst(
            1,
            SelectedInstructionKind::PackedAddF32x4,
            add_f32_key,
            add_f32_row,
            &[0, 1, 3],
        ),
        mk_inst(
            2,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            load64_key,
            load64_row,
            &[3, 4],
        ),
        mk_inst(
            3,
            SelectedInstructionKind::Load64 { byte_offset: 8 },
            load64_key,
            load64_row,
            &[3, 5],
        ),
        mk_inst(
            4,
            SelectedInstructionKind::WrappingAddI64,
            add_i64_key,
            add_i64_row,
            &[4, 5, 6],
        ),
        mk_inst(
            5,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            store_key,
            store_row,
            &[2, 6],
        ),
    ];

    let slots = vec![SelectedLocalStorageSlot {
        id: slot,
        byte_size: 16,
        alignment: 16,
    }];
    let mut funcs = vec![base_function(
        slots,
        vregs,
        insts,
        SelectedInstructionId(6),
        ret_key,
    )];
    promote_and_simplify(&mut funcs, &env).unwrap();

    let kinds: Vec<_> = funcs[0].blocks[0]
        .instructions
        .iter()
        .map(|i| i.kind)
        .collect();
    assert!(
        kinds
            .iter()
            .any(|k| matches!(k, SelectedInstructionKind::PackedToGpr64)),
        "low-half Load64 from vector local slot must forward to PackedToGpr64: {kinds:?}"
    );
    assert!(
        kinds
            .iter()
            .any(|k| matches!(k, SelectedInstructionKind::PackedHighToGpr64)),
        "high-half Load64 from vector local slot must forward to PackedHighToGpr64: {kinds:?}"
    );
    assert!(
        !kinds
            .iter()
            .any(|k| matches!(k, SelectedInstructionKind::Load64 { .. })),
        "local slot Load64s must be eliminated once forwarded to vector extracts: {kinds:?}"
    );
}

#[test]
fn dce_eliminates_dead_pure_alu_and_frame_address_chains_with_obligations() {
    use std::collections::{HashMap, HashSet};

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
            operands: vec![
                op_from(add_imm_row, 0, base),
                op_from(add_imm_row, 1, end_a),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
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
            operands: vec![
                op_from(add_imm_row, 0, base),
                op_from(add_imm_row, 1, end_b),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: mk_prov(ob2),
        },
        SelectedInstruction {
            id: SelectedInstructionId(2),
            kind: SelectedInstructionKind::ExactSubtractI64 {
                obligation: ob3,
                accepted_fact: ob_fact,
            },
            constraint: keys.subtract_i64,
            operands: vec![
                op_from(sub_row, 0, end_b),
                op_from(sub_row, 1, end_a),
                op_from(sub_row, 2, dead_len),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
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
            operands: vec![op_from(fa_row, 0, dead_fa)],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
            provenance: mk_prov(ob1),
        },
        SelectedInstruction {
            id: SelectedInstructionId(4),
            kind: SelectedInstructionKind::CopyI64,
            constraint: keys.copy_i64,
            operands: vec![
                op_from(copy_row, 0, dead_fa),
                op_from(copy_row, 1, dead_copy),
            ],
            implicit_uses: vec![],
            implicit_defs: vec![],
            clobbers: vec![],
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
        &HashMap::new(),
        &HashSet::new(),
        &HashMap::new(),
        &HashSet::new(),
        &HashSet::new(),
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
fn fuse_neon_reg_ops_fuses_sshr_i16x8_and_sqxtun_into_sqshrun() {
    use std::collections::HashSet;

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
        operands: vec![
            op_from(sshr_row, 0, VirtualRegisterId(src)),
            op_from(sshr_row, 1, VirtualRegisterId(dst)),
        ],
        implicit_uses: vec![],
        implicit_defs: vec![],
        clobbers: vec![],
        provenance: SelectedInstructionProvenance::default(),
    };
    let mk_narrow_pair = |id: u32, lo: u32, hi: u32, dst: u32| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind: SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16SaturatingReg,
        constraint: narrow_pair_key,
        operands: vec![
            op_from(narrow_pair_row, 0, VirtualRegisterId(lo)),
            op_from(narrow_pair_row, 1, VirtualRegisterId(hi)),
            op_from(narrow_pair_row, 2, VirtualRegisterId(dst)),
        ],
        implicit_uses: vec![],
        implicit_defs: vec![],
        clobbers: narrow_pair_row.clobbers.clone(),
        provenance: SelectedInstructionProvenance::default(),
    };
    let mk_narrow_u8x8 = |id: u32, src: u32, dst: u32| SelectedInstruction {
        id: SelectedInstructionId(id),
        kind: SelectedInstructionKind::PackedNarrowI16x8ToU8x8SaturatingReg,
        constraint: narrow_u8x8_key,
        operands: vec![
            op_from(narrow_u8x8_row, 0, VirtualRegisterId(src)),
            op_from(narrow_u8x8_row, 1, VirtualRegisterId(dst)),
        ],
        implicit_uses: vec![],
        implicit_defs: vec![],
        clobbers: vec![],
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

    let changed = super::cleanup::fuse_neon_reg_ops(&mut func, &env, &packed_keys, &HashSet::new());
    assert!(
        changed,
        "fuse_neon_reg_ops should fuse pair and unary sqshrun"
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
fn if_convert_diamond_emits_select_i64_and_removes_conditional_branch() {
    use operation_operands::values::ValueBinding;
    use selected_instructions::compaction::prune_dead_metadata;
    use selected_instructions::{
        SelectI64Condition, SelectedBlocks, SelectedSuccessor, SelectedSuccessorRole,
        SelectedValueBinding, SelectedValueTransport,
    };

    let env =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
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
        operands: ops
            .iter()
            .enumerate()
            .map(|(i, &v)| op_from(row, i, v))
            .collect(),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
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

    let changed = super::if_convert::if_convert_diamonds(&mut func, &env, &keys, gpr_class);
    assert!(changed, "pure diamond must be if-converted to SelectI64");
    prune_dead_metadata(&mut func);
    crate::selected_rewrites::call_inlining::merge_single_predecessor_blocks(&mut func);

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
fn if_convert_refuses_memory_load_and_store_arms() {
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
        operands: ops
            .iter()
            .enumerate()
            .map(|(i, &v)| op_from(row, i, v))
            .collect(),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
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

    for (label, impure_inst) in [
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
                instructions: vec![impure_inst],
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
        operands: ops
            .iter()
            .enumerate()
            .map(|(i, &v)| op_from(row, i, v))
            .collect(),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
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

    let empty_slots = std::collections::HashMap::new();
    let empty_multi_def = std::collections::HashSet::new();

    // Positive: low GPR pressure (3 live GPRs) -> AddressOffset hoists to preheader.
    let mut low_pressure = build_loop_func(3);
    let hoisted_low = super::licm::hoist_loop_invariants(
        &mut low_pressure,
        &env,
        vec_class,
        &empty_slots,
        &empty_multi_def,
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
        &empty_slots,
        &empty_multi_def,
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
