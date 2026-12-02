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
    let ob_prov = SelectedInstructionProvenance {
        obligations: vec![ob],
        ..Default::default()
    };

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
        optimization_core::Optimization::SelectedPackedVectorPromotionV1,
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
fn hoists_packed_literal_construction_but_keeps_loads_inside_the_loop() {
    use selected_instruction_analyses::rewriting::instruction;
    use selected_instructions::{SelectedSuccessor, SelectedSuccessorRole};

    for target in [NativeTarget::linux_arm64(), NativeTarget::linux_x64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let literal = VirtualRegisterId(0);
        let vector = VirtualRegisterId(1);
        let loaded = VirtualRegisterId(2);
        let row = |key| env.constraint(key).unwrap();
        let literal_inst = instruction(
            SelectedInstructionId(0),
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(0x00ff_00ff),
            },
            row(keys.materialize_i64),
            &[literal],
        );
        let vector_inst = instruction(
            SelectedInstructionId(1),
            SelectedInstructionKind::PackedFromGpr64ZeroExtend,
            row(keys.packed_from_gpr64_zero_extend.unwrap()),
            &[literal, vector],
        );
        let load_inst = instruction(
            SelectedInstructionId(2),
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            row(keys.load64.unwrap()),
            &[literal, loaded],
        );

        let registers = [&literal_inst, &vector_inst, &load_inst]
            .into_iter()
            .map(|inst| {
                let def = inst.operands.last().unwrap();
                VirtualRegister {
                    id: def.virtual_register,
                    class: def.class,
                    scalar_type: if def.virtual_register == vector {
                        super::packed_vector_scalar_type()
                    } else {
                        i64_ty()
                    },
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: inst.id,
                        operand: def.operand,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                }
            })
            .collect();
        let mut function = base_function(
            Vec::new(),
            registers,
            Vec::new(),
            SelectedInstructionId(3),
            keys.return_unit,
        );
        let jump = |id| SelectedTerminator::Jump {
            instruction: instruction(
                SelectedInstructionId(id),
                SelectedInstructionKind::Jump,
                row(keys.jump),
                &[],
            ),
            successor: SelectedSuccessor {
                role: SelectedSuccessorRole::Semantic,
                psi_edge: Some(EdgeId::new(u64::from(id)).unwrap()),
                block: SelectedBlockId(1),
                source_target: BlockId::new(2).unwrap(),
                bindings: Vec::new(),
                structural_bindings: Vec::new(),
                structural_case: None,
                work: Vec::new(),
            },
        };
        function.blocks[0].terminator = jump(3);
        function.blocks.extend([SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: vec![literal_inst.clone(), vector_inst.clone(), load_inst.clone()],
            terminator: jump(4),
        }]);
        let cfg = super::analyze_cfg(&function);
        super::invariant_materializations::hoist(
            &mut function,
            &cfg,
            keys.packed_copy_128_reg.and_then(|k| env.constraint(k)),
        );
        assert_eq!(
            function.blocks[0].instructions,
            [literal_inst, vector_inst],
            "{target:?}"
        );
        assert_eq!(function.blocks[1].instructions, [load_inst], "{target:?}");
    }
}

#[test]
fn repeated_address_join_forwards_only_an_unchanged_pointer() {
    use selected_instruction_analyses::rewriting::instruction;
    use selected_instructions::{
        SelectedAddressBase, SelectedStructuralBinding, SelectedStructuralTransport,
        SelectedSuccessor, SelectedSuccessorRole,
    };
    use semantic_vocabulary::PlaceId;

    for target in [NativeTarget::linux_arm64(), NativeTarget::linux_x64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let row = |key| env.constraint(key).unwrap();
        let ptr_class = row(keys.copy_i64).operands[0].class;
        let seed = VirtualRegisterId(0);
        let changed = VirtualRegisterId(1);
        let addr = VirtualRegisterId(2);
        let value = VirtualRegisterId(3);
        let place = PlaceId::new(1).unwrap();
        let target_block = BlockId::new(2).unwrap();
        let slot = LocalStorageSlotId::StructuralBlockParameter {
            block: target_block,
            place,
        };
        let store = |id, reg| {
            instruction(
                SelectedInstructionId(id),
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                row(keys.store64.unwrap()),
                &[reg],
            )
        };
        let address = instruction(
            SelectedInstructionId(4),
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            row(keys.frame_address.unwrap()),
            &[addr],
        );
        let load = instruction(
            SelectedInstructionId(5),
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            row(keys.load64.unwrap()),
            &[addr, value],
        );
        let jump = |id, target_idx, input: Option<VirtualRegisterId>| {
            let bindings = input
                .into_iter()
                .map(|reg| SelectedStructuralBinding {
                    semantic: operation_operands::values::AbstractStructuralBinding {
                        parameter: place,
                        argument: terminal_psi::StructuralArgument::whole(
                            place,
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
                })
                .collect();
            SelectedTerminator::Jump {
                instruction: instruction(
                    SelectedInstructionId(id),
                    SelectedInstructionKind::Jump,
                    row(keys.jump),
                    &[],
                ),
                successor: SelectedSuccessor {
                    role: if input.is_some() {
                        SelectedSuccessorRole::EdgeTransferContinuation
                    } else {
                        SelectedSuccessorRole::Semantic
                    },
                    psi_edge: Some(EdgeId::new(u64::from(id)).unwrap()),
                    block: SelectedBlockId(target_idx),
                    source_target: target_block,
                    bindings: Vec::new(),
                    structural_bindings: bindings,
                    structural_case: None,
                    work: Vec::new(),
                },
            }
        };
        let regs = [seed, changed, addr, value]
            .into_iter()
            .map(|r| VirtualRegister {
                id: r,
                class: ptr_class,
                scalar_type: i64_ty(),
                origin: if r.0 < 2 {
                    VirtualRegisterOrigin::EntryParameter {
                        parameter_index: r.0 as usize,
                        source_value: ValueId::new(u64::from(r.0) + 1).unwrap(),
                    }
                } else {
                    VirtualRegisterOrigin::InstructionScratch {
                        instruction: SelectedInstructionId(r.0 + 2),
                        operand: u16::from(r == value),
                    }
                },
                definition_site: None,
                entry_fixed_view: None,
            })
            .collect::<Vec<_>>();
        let bridge = |id, edge, instructions, terminator| SelectedBlock {
            id: SelectedBlockId(id),
            origin: SelectedBlockOrigin::EdgeTransfer {
                edge: EdgeId::new(edge).unwrap(),
                target: target_block,
            },
            instructions,
            terminator,
        };
        for incoming in [value, changed] {
            let mut f = base_function(
                vec![SelectedLocalStorageSlot {
                    id: slot,
                    byte_size: 8,
                    alignment: 8,
                }],
                regs.clone(),
                Vec::new(),
                SelectedInstructionId(9),
                keys.return_unit,
            );
            f.blocks[0].terminator = jump(1, 1, None);
            f.blocks.extend([
                bridge(1, 1, vec![store(2, seed)], jump(3, 2, Some(seed))),
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(target_block),
                    instructions: vec![address.clone(), load.clone()],
                    terminator: jump(6, 3, None),
                },
                bridge(3, 6, vec![store(7, incoming)], jump(8, 2, Some(incoming))),
            ]);
            let cfg = super::analyze_cfg(&f);
            super::invariant_addresses::forward(&mut f, &cfg, row(keys.copy_i64));
            if incoming == value {
                assert_eq!(
                    f.blocks[2].instructions[1].kind,
                    SelectedInstructionKind::CopyI64
                );
                assert_eq!(
                    f.blocks[2].instructions[1].operands[0].virtual_register,
                    seed
                );
                assert!(f.blocks[1].instructions.is_empty() && f.blocks[3].instructions.is_empty());
            } else {
                assert_eq!(f.blocks[2].instructions[1], load);
                assert_eq!(f.blocks[3].instructions, [store(7, changed)]);
            }
        }
    }
}

#[test]
fn hoists_only_in_bounds_packed_reads_of_shared_numeric_arrays() {
    use calling_conventions::{CallSignature, CallingPolicy, ValueShape, evaluate_call_plan};
    use selected_instruction_analyses::rewriting::instruction;
    use selected_instructions::{
        SelectedMemoryAccess, SelectedMemoryAccessOrigin, SelectedMemoryAccessRole,
        SelectedSuccessor, SelectedSuccessorRole,
    };
    use semantic_vocabulary::{PlaceId, StructuralTypeId};
    use terminal_psi::{
        ArrayExtent, StructuralAccess, StructuralMultiplicity, StructuralParameterDeclaration,
        StructuralTypeDeclaration, StructuralTypeShape,
    };

    for target in [NativeTarget::linux_arm64(), NativeTarget::linux_x64()] {
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let shape = ValueShape::borrowed_reference(16, 8);
        let plan = evaluate_call_plan(
            CallingPolicy::native_for_target(target),
            &CallSignature {
                parameters: vec![shape],
                result: None,
            },
        )
        .unwrap();
        let place = PlaceId::new(1).unwrap();
        let element = StructuralTypeId::new(1).unwrap();
        let array = StructuralTypeId::new(2).unwrap();
        let multiplicity = StructuralMultiplicity::Unrestricted;
        let ty = |id, shape| StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id,
            identity: Default::default(),
            owns_linear_claim: false,
            multiplicity,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: vec![],
        };
        let row = |key| env.constraint(key).unwrap();
        for access in [
            StructuralAccess::SharedBorrow,
            StructuralAccess::MutableBorrow,
        ] {
            let loads: Vec<_> = [0, 0, 1]
                .into_iter()
                .enumerate()
                .map(|(i, byte_offset)| {
                    instruction(
                        SelectedInstructionId(i as u32),
                        SelectedInstructionKind::PackedLoad128 { byte_offset },
                        row(keys.packed_load_128.unwrap()),
                        &[VirtualRegisterId(0), VirtualRegisterId(i as u32 + 1)],
                    )
                })
                .collect();
            let base = VirtualRegister {
                id: VirtualRegisterId(0),
                class: loads[0].operands[0].class,
                scalar_type: i64_ty(),
                origin: VirtualRegisterOrigin::StructuralParameter {
                    place,
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: None,
            };
            let mut regs = vec![base];
            regs.extend(loads.iter().map(|inst| VirtualRegister {
                id: inst.operands[1].virtual_register,
                class: inst.operands[1].class,
                scalar_type: super::packed_vector_scalar_type(),
                origin: VirtualRegisterOrigin::InstructionScratch {
                    instruction: inst.id,
                    operand: 1,
                },
                definition_site: None,
                entry_fixed_view: None,
            }));
            let mut f = base_function(
                vec![],
                regs,
                vec![],
                SelectedInstructionId(3),
                keys.return_unit,
            );
            f.structural = Some(target_vocabulary::LegalizedStructuralContract {
                result: None,
                structural_types: vec![
                    ty(element, StructuralTypeShape::PrimitiveScalar(i64_ty())),
                    ty(
                        array,
                        StructuralTypeShape::FixedArray {
                            element,
                            length: ArrayExtent::Literal(2),
                        },
                    ),
                ]
                .into(),
                parameters: vec![target_vocabulary::LegalizedCallUnitParameter {
                    semantic: StructuralParameterDeclaration {
                        place,
                        position: 0,
                        structural_type: array,
                        multiplicity,
                        access,
                        qualifications: vec![],
                        projected_qualifications: vec![],
                        additional_input_qualifications: vec![],
                    },
                    target: target_vocabulary::TargetStructuralParameter {
                        place,
                        structural_type: array,
                        multiplicity,
                        access,
                        projected_qualifications: vec![],
                        shape,
                        placement: plan.parameters[0].clone(),
                    },
                }],
                structural_places: vec![],
                entry_claims: vec![],
                published_service_ceiling: vec![],
            });
            let jump = |id| SelectedTerminator::Jump {
                instruction: instruction(
                    SelectedInstructionId(id),
                    SelectedInstructionKind::Jump,
                    row(keys.jump),
                    &[],
                ),
                successor: SelectedSuccessor {
                    role: SelectedSuccessorRole::Semantic,
                    psi_edge: Some(EdgeId::new(u64::from(id)).unwrap()),
                    block: SelectedBlockId(1),
                    source_target: BlockId::new(2).unwrap(),
                    bindings: vec![],
                    structural_bindings: vec![],
                    structural_case: None,
                    work: vec![],
                },
            };
            f.blocks[0].terminator = jump(3);
            f.blocks.extend([SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: loads.clone(),
                terminator: jump(4),
            }]);
            f.memory_accesses.push(SelectedMemoryAccess {
                instruction: loads[1].id,
                origin: SelectedMemoryAccessOrigin::Block(BlockId::new(2).unwrap()),
                place,
                byte_offset: 0,
                byte_count: 16,
                role: SelectedMemoryAccessRole::ReadPlace,
            });
            let cfg = super::analyze_cfg(&f);
            super::invariant_materializations::hoist(
                &mut f,
                &cfg,
                keys.packed_copy_128_reg.and_then(|k| env.constraint(k)),
            );
            if access == StructuralAccess::SharedBorrow {
                assert_eq!(f.blocks[0].instructions, loads[..1]);
                assert_eq!(
                    f.blocks[1].instructions[0].kind,
                    SelectedInstructionKind::PackedCopy128Reg
                );
                assert_eq!(f.blocks[1].instructions[1], loads[2]);
                assert_eq!(f.memory_accesses[0].instruction, loads[0].id);
            } else {
                assert!(f.blocks[0].instructions.is_empty());
                assert_eq!(f.blocks[1].instructions, loads);
            }
        }
    }
}
