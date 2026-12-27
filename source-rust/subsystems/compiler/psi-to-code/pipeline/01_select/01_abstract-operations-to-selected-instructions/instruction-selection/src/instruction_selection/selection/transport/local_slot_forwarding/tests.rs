// Unit tests for local-slot load forwarding and dead store elimination.

fn cleanup(function: &mut selected_instructions::SelectedFunction) {
    super::super::cleanup(function, None, None);
}
use super::super::tests::make_view_function;
use register_model::{
    RegisterClassId, RegisterConstraintKey, RegisterOperandAccess, RegisterViewId,
};
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedInstruction, SelectedInstructionId,
    SelectedInstructionKind, SelectedInstructionProvenance, SelectedMemoryAccess,
    SelectedMemoryAccessOrigin, SelectedMemoryAccessRole, SelectedOperand, SelectedTerminator,
    VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
};
use semantic_vocabulary::{
    IntegerSign, IntegerType, IntegerValue, OperationId, PlaceId, ScalarType, ValueId,
};

fn gpr_class() -> RegisterClassId {
    RegisterClassId(0)
}

fn u32_ty() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap())
}

fn i32_ty() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap())
}

fn u64_ty() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap())
}

fn op(pos: u16, reg: u32, access: RegisterOperandAccess) -> SelectedOperand {
    SelectedOperand {
        operand: pos,
        virtual_register: VirtualRegisterId(reg),
        access,
        class: gpr_class(),
        fixed_view: None,
        tied_to: None,
        early_clobber: false,
    }
}

fn inst(
    id: u32,
    kind: SelectedInstructionKind,
    operands: Vec<SelectedOperand>,
) -> SelectedInstruction {
    SelectedInstruction {
        id: SelectedInstructionId(id),
        kind,
        constraint: RegisterConstraintKey::instruction(1),
        operands: operands.into(),
        implicit_uses: Default::default(),
        implicit_defs: Default::default(),
        clobbers: Default::default(),
        provenance: SelectedInstructionProvenance::default(),
    }
}

fn vreg(id: u32, def_inst: u32, scalar_type: ScalarType) -> VirtualRegister {
    VirtualRegister {
        id: VirtualRegisterId(id),
        scalar_type,
        class: gpr_class(),
        origin: VirtualRegisterOrigin::InstructionResult {
            instruction: SelectedInstructionId(def_inst),
            source_value: ValueId::new(u64::from(id) + 1).unwrap(),
        },
        definition_site: None,
        entry_fixed_view: None,
    }
}

#[test]
fn indexed_writes_can_overwrite_a_previously_loaded_local() {
    let place = PlaceId::new(1).unwrap();
    let slot = LocalStorageSlotId::Structural {
        operation: OperationId::new(1).unwrap(),
        place,
    };
    let index = ValueId::new(2).unwrap();
    let value = ValueId::new(3).unwrap();
    let obligation = semantic_vocabulary::ObligationId::new(1).unwrap();
    let accepted_fact = optimization_core::AcceptedObligationFactIdentity::from_bytes([3; 32]);
    let length = ValueId::new(4).unwrap();
    let load = |id, dst| {
        inst(
            id,
            SelectedInstructionKind::Load8 { byte_offset: 2 },
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, dst, RegisterOperandAccess::Def),
            ],
        )
    };
    let instructions = vec![
        inst(
            0,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            vec![op(0, 0, RegisterOperandAccess::Def)],
        ),
        inst(
            1,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(2),
            },
            vec![op(0, 1, RegisterOperandAccess::Def)],
        ),
        inst(
            2,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(37),
            },
            vec![op(0, 2, RegisterOperandAccess::Def)],
        ),
        load(3, 3),
        inst(
            4,
            SelectedInstructionKind::WrappingAddI64,
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 1, RegisterOperandAccess::Use),
                op(2, 4, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            5,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 1,
            },
            vec![
                op(0, 4, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Use),
            ],
        ),
        load(6, 5),
        inst(
            7,
            SelectedInstructionKind::WrappingAddI64,
            vec![
                op(0, 3, RegisterOperandAccess::Use),
                op(1, 5, RegisterOperandAccess::Use),
                op(2, 6, RegisterOperandAccess::Def),
            ],
        ),
    ];
    let registers = vec![
        vreg(0, 0, u64_ty()),
        vreg(1, 1, u64_ty()),
        vreg(2, 2, u64_ty()),
        vreg(3, 3, u64_ty()),
        vreg(4, 4, u64_ty()),
        vreg(5, 6, u64_ty()),
        vreg(6, 7, u64_ty()),
    ];
    for role in [
        SelectedMemoryAccessRole::WriteIndexedPrimitive {
            index,
            value,
            stride: 1,
            extent: Some(4),
            obligation,
            accepted_fact,
        },
        SelectedMemoryAccessRole::WriteIndexedStructural {
            index,
            stride: 1,
            extent: Some(4),
            obligation,
            accepted_fact,
        },
        SelectedMemoryAccessRole::WriteElementView {
            index,
            length,
            obligation,
            accepted_fact,
        },
        SelectedMemoryAccessRole::WriteByteSequence {
            index,
            value,
            length,
            obligation,
            accepted_fact,
        },
    ] {
        let access = SelectedMemoryAccess {
            instruction: SelectedInstructionId(5),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(5).unwrap()),
            place,
            byte_offset: 0,
            byte_count: 1,
            role,
        };
        let mut function =
            make_view_function(instructions.clone(), registers.clone(), vec![access], 6);
        assert!(
            !super::forward_local_slot_loads(&mut function, &mut None),
            "{role:?} can write byte 2"
        );
    }
}

#[test]
fn forwards_sub64_unsigned_store_and_address_offset_while_preserving_sibling_fields() {
    let slot = LocalStorageSlotId::Structural {
        operation: OperationId::new(1).unwrap(),
        place: PlaceId::new(1).unwrap(),
    };
    let instructions = vec![
        inst(
            0,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(0x1122_3344),
            },
            vec![op(0, 0, RegisterOperandAccess::Def)],
        ),
        inst(
            1,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(0x5566_7788),
            },
            vec![op(0, 1, RegisterOperandAccess::Def)],
        ),
        inst(
            2,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            vec![op(0, 2, RegisterOperandAccess::Def)],
        ),
        inst(
            3,
            SelectedInstructionKind::AddressOffset { byte_offset: 4 },
            vec![
                op(0, 2, RegisterOperandAccess::Use),
                op(1, 3, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            4,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 4,
            },
            vec![
                op(0, 2, RegisterOperandAccess::Use),
                op(1, 0, RegisterOperandAccess::Use),
            ],
        ),
        inst(
            5,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 4,
            },
            vec![
                op(0, 3, RegisterOperandAccess::Use),
                op(1, 1, RegisterOperandAccess::Use),
            ],
        ),
        inst(
            6,
            SelectedInstructionKind::Load32 { byte_offset: 0 },
            vec![
                op(0, 2, RegisterOperandAccess::Use),
                op(1, 4, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            7,
            SelectedInstructionKind::Load32 { byte_offset: 0 },
            vec![
                op(0, 3, RegisterOperandAccess::Use),
                op(1, 5, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            8,
            SelectedInstructionKind::WrappingAddI64,
            vec![
                op(0, 4, RegisterOperandAccess::Use),
                op(1, 5, RegisterOperandAccess::Use),
                op(2, 6, RegisterOperandAccess::Def),
            ],
        ),
    ];
    let vregs = vec![
        vreg(0, 0, u32_ty()),
        vreg(1, 1, u32_ty()),
        vreg(2, 2, u64_ty()),
        vreg(3, 3, u64_ty()),
        vreg(4, 6, u32_ty()),
        vreg(5, 7, u32_ty()),
        vreg(6, 8, u32_ty()),
    ];
    let mut func = make_view_function(instructions, vregs, Vec::new(), 6);
    cleanup(&mut func);

    let load32_count = func.blocks[0]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load32 { .. }))
        .count();
    assert_eq!(
        load32_count, 0,
        "both non-overlapping u32 loads must forward"
    );
    let add = func.blocks[0]
        .instructions
        .iter()
        .find(|i| i.kind == SelectedInstructionKind::WrappingAddI64)
        .unwrap();
    assert_eq!(add.operands[0].virtual_register, VirtualRegisterId(0));
    assert_eq!(add.operands[1].virtual_register, VirtualRegisterId(1));
}

#[test]
fn rejects_signed_narrow_store_to_load_and_overlapping_stores_but_reuses_exact_loads() {
    let slot = LocalStorageSlotId::Structural {
        operation: OperationId::new(2).unwrap(),
        place: PlaceId::new(2).unwrap(),
    };
    let instructions = vec![
        inst(
            0,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Signed(-1),
            },
            vec![op(0, 0, RegisterOperandAccess::Def)],
        ),
        inst(
            1,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            vec![op(0, 1, RegisterOperandAccess::Def)],
        ),
        inst(
            2,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 4,
            },
            vec![
                op(0, 1, RegisterOperandAccess::Use),
                op(1, 0, RegisterOperandAccess::Use),
            ],
        ),
        inst(
            3,
            SelectedInstructionKind::Load32 { byte_offset: 0 },
            vec![
                op(0, 1, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            4,
            SelectedInstructionKind::Load32 { byte_offset: 0 },
            vec![
                op(0, 1, RegisterOperandAccess::Use),
                op(1, 3, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            5,
            SelectedInstructionKind::Store {
                byte_offset: 2,
                byte_size: 1,
            },
            vec![
                op(0, 1, RegisterOperandAccess::Use),
                op(1, 0, RegisterOperandAccess::Use),
            ],
        ),
        inst(
            6,
            SelectedInstructionKind::Load32 { byte_offset: 0 },
            vec![
                op(0, 1, RegisterOperandAccess::Use),
                op(1, 4, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            7,
            SelectedInstructionKind::WrappingAddI64,
            vec![
                op(0, 3, RegisterOperandAccess::Use),
                op(1, 4, RegisterOperandAccess::Use),
                op(2, 5, RegisterOperandAccess::Def),
            ],
        ),
    ];
    let vregs = vec![
        vreg(0, 0, i32_ty()),
        vreg(1, 1, u64_ty()),
        vreg(2, 3, i32_ty()),
        vreg(3, 4, i32_ty()),
        vreg(4, 6, i32_ty()),
        vreg(5, 7, i32_ty()),
    ];
    let accesses = vec![SelectedMemoryAccess {
        instruction: SelectedInstructionId(5),
        origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(3).unwrap()),
        place: PlaceId::new(2).unwrap(),
        byte_offset: 2,
        byte_count: 1,
        role: SelectedMemoryAccessRole::WriteLocal { slot },
    }];
    let mut func = make_view_function(instructions, vregs, accesses, 5);
    cleanup(&mut func);

    let load32_defs: Vec<_> = func.blocks[0]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load32 { .. }))
        .map(|i| i.operands[1].virtual_register)
        .collect();
    assert_eq!(
        load32_defs.len(),
        2,
        "first Load32 stays (signed i32), second Load32 forwards from first, third stays after overlapping byte store"
    );
    let add = func.blocks[0]
        .instructions
        .iter()
        .find(|i| i.kind == SelectedInstructionKind::WrappingAddI64)
        .unwrap();
    assert_eq!(add.operands[0].virtual_register, load32_defs[0]);
    assert_eq!(add.operands[1].virtual_register, load32_defs[1]);
}

#[test]
fn forwards_narrow_u64_constant_into_return_fixed_view_across_write_place_sibling() {
    let slot = LocalStorageSlotId::Structural {
        operation: OperationId::new(4).unwrap(),
        place: PlaceId::new(4).unwrap(),
    };
    let instructions = vec![
        inst(
            0,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(11),
            },
            vec![op(0, 0, RegisterOperandAccess::Def)],
        ),
        inst(
            1,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(99),
            },
            vec![op(0, 1, RegisterOperandAccess::Def)],
        ),
        inst(
            2,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            vec![op(0, 2, RegisterOperandAccess::Def)],
        ),
        inst(
            3,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 4,
            },
            vec![
                op(0, 2, RegisterOperandAccess::Use),
                op(1, 0, RegisterOperandAccess::Use),
            ],
        ),
        inst(
            4,
            SelectedInstructionKind::Store {
                byte_offset: 8,
                byte_size: 8,
            },
            vec![
                op(0, 2, RegisterOperandAccess::Use),
                op(1, 1, RegisterOperandAccess::Use),
            ],
        ),
        inst(
            5,
            SelectedInstructionKind::Load32 { byte_offset: 0 },
            vec![
                op(0, 2, RegisterOperandAccess::Use),
                op(1, 3, RegisterOperandAccess::Def),
            ],
        ),
    ];
    let vregs = vec![
        vreg(0, 0, u64_ty()),
        vreg(1, 1, u64_ty()),
        vreg(2, 2, u64_ty()),
        vreg(3, 5, u64_ty()),
    ];
    let accesses = vec![
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(3),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(4).unwrap()),
            place: PlaceId::new(4).unwrap(),
            byte_offset: 0,
            byte_count: 4,
            role: SelectedMemoryAccessRole::WritePlace,
        },
        SelectedMemoryAccess {
            instruction: SelectedInstructionId(4),
            origin: SelectedMemoryAccessOrigin::Operation(OperationId::new(4).unwrap()),
            place: PlaceId::new(4).unwrap(),
            byte_offset: 8,
            byte_count: 8,
            role: SelectedMemoryAccessRole::WritePlace,
        },
    ];
    let mut func = make_view_function(instructions, vregs, accesses, 3);
    func.blocks[0].instructions.pop();
    if let SelectedTerminator::Return { instruction, .. } = &mut func.blocks[0].terminator {
        instruction.kind = SelectedInstructionKind::ReturnScalar;
        let mut ret_op = op(0, 3, RegisterOperandAccess::Use);
        ret_op.fixed_view = Some(RegisterViewId(0));
        instruction.operands.push(ret_op);
    }
    cleanup(&mut func);

    let load32_count = func.blocks[0]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Load32 { .. }))
        .count();
    assert_eq!(
        load32_count, 0,
        "narrow u64 constant stored at offset 0 must forward into Return fixed-view Load32 across WritePlace sibling"
    );
    let SelectedTerminator::Return { instruction, .. } = &func.blocks[0].terminator else {
        panic!("expected Return terminator");
    };
    assert_eq!(
        instruction.operands[0].virtual_register,
        VirtualRegisterId(0)
    );
    assert_eq!(instruction.operands[0].fixed_view, Some(RegisterViewId(0)));
    // Dead Store to the non-escaping slot after forwarding must also be eliminated:
    let store_count = func.blocks[0]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Store { .. }))
        .count();
    assert_eq!(
        store_count, 0,
        "unread stores to non-escaping slot must be eliminated after forwarding"
    );
}

#[test]
fn eliminates_overwritten_and_unread_stores_while_preserving_partial_overwrite_and_escaping_slots()
{
    let slot_local = LocalStorageSlotId::Structural {
        operation: OperationId::new(10).unwrap(),
        place: PlaceId::new(10).unwrap(),
    };
    let slot_escaped = LocalStorageSlotId::Structural {
        operation: OperationId::new(11).unwrap(),
        place: PlaceId::new(11).unwrap(),
    };
    let instructions = vec![
        // v0 = 0 (only used by dead zero-init at offset 0..8 -> must become dead)
        inst(
            0,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(0),
            },
            vec![op(0, 0, RegisterOperandAccess::Def)],
        ),
        // v1 = 1, v2 = 2, v3 = 3, v4 = 0 (used by partial-overwrite zero-init at offset 16..24)
        inst(
            1,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(1),
            },
            vec![op(0, 1, RegisterOperandAccess::Def)],
        ),
        inst(
            2,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(2),
            },
            vec![op(0, 2, RegisterOperandAccess::Def)],
        ),
        inst(
            3,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(3),
            },
            vec![op(0, 3, RegisterOperandAccess::Def)],
        ),
        inst(
            4,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(0),
            },
            vec![op(0, 4, RegisterOperandAccess::Def)],
        ),
        // v5 = FrameAddress(slot_local), v6 = FrameAddress(slot_escaped)
        inst(
            5,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_local),
                byte_offset: 0,
            },
            vec![op(0, 5, RegisterOperandAccess::Def)],
        ),
        inst(
            6,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot_escaped),
                byte_offset: 0,
            },
            vec![op(0, 6, RegisterOperandAccess::Def)],
        ),
        // Dead overwritten 8-byte zero-init at [0..8), overwritten by [0..4) + [4..8):
        inst(
            7,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            vec![
                op(0, 5, RegisterOperandAccess::Use),
                op(1, 0, RegisterOperandAccess::Use),
            ],
        ),
        inst(
            8,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 4,
            },
            vec![
                op(0, 5, RegisterOperandAccess::Use),
                op(1, 1, RegisterOperandAccess::Use),
            ],
        ),
        inst(
            9,
            SelectedInstructionKind::Store {
                byte_offset: 4,
                byte_size: 4,
            },
            vec![
                op(0, 5, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Use),
            ],
        ),
        // Dead unread store at [8..16) (no Load overlaps [8..16)):
        inst(
            10,
            SelectedInstructionKind::Store {
                byte_offset: 8,
                byte_size: 8,
            },
            vec![
                op(0, 5, RegisterOperandAccess::Use),
                op(1, 3, RegisterOperandAccess::Use),
            ],
        ),
        // Live partial overwrite at [16..24): 8-byte zero + 1-byte tag, read as 8 bytes:
        inst(
            11,
            SelectedInstructionKind::Store {
                byte_offset: 16,
                byte_size: 8,
            },
            vec![
                op(0, 5, RegisterOperandAccess::Use),
                op(1, 4, RegisterOperandAccess::Use),
            ],
        ),
        inst(
            12,
            SelectedInstructionKind::Store {
                byte_offset: 16,
                byte_size: 1,
            },
            vec![
                op(0, 5, RegisterOperandAccess::Use),
                op(1, 1, RegisterOperandAccess::Use),
            ],
        ),
        // Read [0..8) and [16..24) from slot_local:
        inst(
            13,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            vec![
                op(0, 5, RegisterOperandAccess::Use),
                op(1, 7, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            14,
            SelectedInstructionKind::Load64 { byte_offset: 16 },
            vec![
                op(0, 5, RegisterOperandAccess::Use),
                op(1, 8, RegisterOperandAccess::Def),
            ],
        ),
        // Store to slot_escaped whose address escapes via WrappingAddI64:
        inst(
            15,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            vec![
                op(0, 6, RegisterOperandAccess::Use),
                op(1, 3, RegisterOperandAccess::Use),
            ],
        ),
        inst(
            16,
            SelectedInstructionKind::WrappingAddI64,
            vec![
                op(0, 7, RegisterOperandAccess::Use),
                op(1, 8, RegisterOperandAccess::Use),
                op(2, 9, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            17,
            SelectedInstructionKind::WrappingAddI64,
            vec![
                op(0, 9, RegisterOperandAccess::Use),
                op(1, 6, RegisterOperandAccess::Use),
                op(2, 10, RegisterOperandAccess::Def),
            ],
        ),
    ];
    let vregs = vec![
        vreg(0, 0, u64_ty()),
        vreg(1, 1, u64_ty()),
        vreg(2, 2, u64_ty()),
        vreg(3, 3, u64_ty()),
        vreg(4, 4, u64_ty()),
        vreg(5, 5, u64_ty()),
        vreg(6, 6, u64_ty()),
        vreg(7, 13, u64_ty()),
        vreg(8, 14, u64_ty()),
        vreg(9, 16, u64_ty()),
        vreg(10, 17, u64_ty()),
    ];
    let mut func = make_view_function(instructions, vregs, Vec::new(), 10);
    cleanup(&mut func);

    let surviving_stores: Vec<(u32, u8)> = func.blocks[0]
        .instructions
        .iter()
        .filter_map(|i| {
            if let SelectedInstructionKind::Store {
                byte_offset,
                byte_size,
            } = i.kind
            {
                Some((byte_offset, byte_size))
            } else {
                None
            }
        })
        .collect();
    // Expect: (0,4), (4,4) [for Load64(0)], (16,8), (16,1) [partial overwrite for Load64(16)],
    // and (0,8) on slot_escaped [escaping slot preserved].
    // Deleted: (0,8) overwritten on slot_local and (8,8) unread on slot_local!
    assert_eq!(
        surviving_stores,
        vec![(0, 4), (4, 4), (16, 8), (16, 1), (0, 8)]
    );
}

fn u128_ty() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).unwrap())
}

#[test]
fn elides_dead_packed128_zero_init_when_entry_block_fully_overwrites_before_escape() {
    let slot = LocalStorageSlotId::Structural {
        operation: OperationId::new(10).unwrap(),
        place: PlaceId::new(10).unwrap(),
    };
    // Zero-init 16-byte `[i32; 4]` with PackedMaterializeZero + PackedStore128,
    // overwrite all 4 elements with 4-byte Stores, then escape pointer via WrappingAddI64.
    let instructions = vec![
        inst(
            0,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            vec![op(0, 0, RegisterOperandAccess::Def)],
        ),
        inst(
            1,
            SelectedInstructionKind::PackedMaterializeZero,
            vec![op(0, 1, RegisterOperandAccess::Def)],
        ),
        inst(
            2,
            SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 1, RegisterOperandAccess::Use),
            ],
        ),
        inst(
            3,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(42),
            },
            vec![op(0, 2, RegisterOperandAccess::Def)],
        ),
        inst(
            4,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 4,
            },
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Use),
            ],
        ),
        inst(
            5,
            SelectedInstructionKind::Store {
                byte_offset: 4,
                byte_size: 4,
            },
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Use),
            ],
        ),
        inst(
            6,
            SelectedInstructionKind::Store {
                byte_offset: 8,
                byte_size: 4,
            },
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Use),
            ],
        ),
        inst(
            7,
            SelectedInstructionKind::Store {
                byte_offset: 12,
                byte_size: 4,
            },
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Use),
            ],
        ),
        // Escape pointer AFTER full overwrite:
        inst(
            8,
            SelectedInstructionKind::WrappingAddI64,
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Use),
                op(2, 3, RegisterOperandAccess::Def),
            ],
        ),
    ];
    let vregs = vec![
        vreg(0, 0, u64_ty()),
        vreg(1, 1, u128_ty()),
        vreg(2, 3, u32_ty()),
        vreg(3, 8, u64_ty()),
    ];
    let mut func = make_view_function(instructions, vregs, Vec::new(), 3);
    std::sync::Arc::make_mut(&mut func.contracts)
        .local_storage_slots
        .push(selected_instructions::SelectedLocalStorageSlot {
            id: slot,
            byte_size: 16,
            alignment: 4,
            reason: selected_instructions::StackSlotReason::for_test_slot(slot),
        });
    cleanup(&mut func);

    let kinds: Vec<SelectedInstructionKind> =
        func.blocks[0].instructions.iter().map(|i| i.kind).collect();
    assert!(
        !kinds.iter().any(|k| matches!(
            k,
            SelectedInstructionKind::PackedStore128 { .. }
                | SelectedInstructionKind::PackedMaterializeZero
        )),
        "dead PackedStore128 zero-init and PackedMaterializeZero must be elided: {kinds:?}"
    );
    let store_count = kinds
        .iter()
        .filter(|k| matches!(k, SelectedInstructionKind::Store { byte_size: 4, .. }))
        .count();
    assert_eq!(store_count, 4);
}

#[test]
fn preserves_packed128_zero_init_on_partial_overwrite_or_intervening_read_or_call() {
    let slot = LocalStorageSlotId::Structural {
        operation: OperationId::new(11).unwrap(),
        place: PlaceId::new(11).unwrap(),
    };
    // Negative twin 1: partial overwrite (only 12 of 16 bytes written) must keep zero-init.
    let add_slot = |f: &mut selected_instructions::SelectedFunction, id, byte_size, alignment| {
        std::sync::Arc::make_mut(&mut f.contracts)
            .local_storage_slots
            .push(selected_instructions::SelectedLocalStorageSlot {
                id,
                byte_size,
                alignment,
                reason: selected_instructions::StackSlotReason::for_test_slot(id),
            });
    };
    let zero_init_prefix = || {
        vec![
            inst(
                0,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                vec![op(0, 0, RegisterOperandAccess::Def)],
            ),
            inst(
                1,
                SelectedInstructionKind::PackedMaterializeZero,
                vec![op(0, 1, RegisterOperandAccess::Def)],
            ),
            inst(
                2,
                SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Use),
                ],
            ),
        ]
    };

    // Negative twin 1: only bytes [0..12) overwritten before read of [12..16).
    let mut partial_insts = zero_init_prefix();
    partial_insts.push(inst(
        3,
        SelectedInstructionKind::MaterializeI64 {
            value: IntegerValue::Unsigned(7),
        },
        vec![op(0, 2, RegisterOperandAccess::Def)],
    ));
    for (id, off) in [(4, 0), (5, 4), (6, 8)] {
        partial_insts.push(inst(
            id,
            SelectedInstructionKind::Store {
                byte_offset: off,
                byte_size: 4,
            },
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Use),
            ],
        ));
    }
    partial_insts.push(inst(
        7,
        SelectedInstructionKind::Load32 { byte_offset: 12 },
        vec![
            op(0, 0, RegisterOperandAccess::Use),
            op(1, 3, RegisterOperandAccess::Def),
        ],
    ));
    let mut func = make_view_function(
        partial_insts,
        vec![
            vreg(0, 0, u64_ty()),
            vreg(1, 1, u128_ty()),
            vreg(2, 3, u32_ty()),
            vreg(3, 7, u32_ty()),
        ],
        Vec::new(),
        3,
    );
    add_slot(&mut func, slot, 16, 4);
    cleanup(&mut func);
    assert!(
        func.blocks[0]
            .instructions
            .iter()
            .any(|i| matches!(i.kind, SelectedInstructionKind::PackedStore128 { .. })),
        "partial overwrite must preserve PackedStore128 zero-init"
    );

    // Negative twin 2: intervening Load32 before full overwrite must preserve zero-init.
    let mut read_before_overwrite = zero_init_prefix();
    read_before_overwrite.push(inst(
        3,
        SelectedInstructionKind::Load32 { byte_offset: 0 },
        vec![
            op(0, 0, RegisterOperandAccess::Use),
            op(1, 2, RegisterOperandAccess::Def),
        ],
    ));
    for (id, off) in [(4, 0), (5, 8)] {
        read_before_overwrite.push(inst(
            id,
            SelectedInstructionKind::Store {
                byte_offset: off,
                byte_size: 8,
            },
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Use),
            ],
        ));
    }
    let mut func2 = make_view_function(
        read_before_overwrite,
        vec![
            vreg(0, 0, u64_ty()),
            vreg(1, 1, u128_ty()),
            vreg(2, 3, u32_ty()),
        ],
        Vec::new(),
        2,
    );
    add_slot(&mut func2, slot, 16, 4);
    cleanup(&mut func2);
    assert!(
        func2.blocks[0]
            .instructions
            .iter()
            .any(|i| matches!(i.kind, SelectedInstructionKind::PackedStore128 { .. })),
        "intervening read before overwrite must preserve PackedStore128 zero-init"
    );
}

#[test]
fn elides_constant_size_zero_bytes_when_copy_bytes_fully_overwrites_slot() {
    let slot = LocalStorageSlotId::Structural {
        operation: OperationId::new(12).unwrap(),
        place: PlaceId::new(12).unwrap(),
    };
    let src_slot = LocalStorageSlotId::Structural {
        operation: OperationId::new(13).unwrap(),
        place: PlaceId::new(13).unwrap(),
    };
    let instructions = vec![
        inst(
            0,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            vec![op(0, 0, RegisterOperandAccess::Def)],
        ),
        inst(
            1,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(src_slot),
                byte_offset: 0,
            },
            vec![op(0, 1, RegisterOperandAccess::Def)],
        ),
        inst(
            2,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(320),
            },
            vec![op(0, 2, RegisterOperandAccess::Def)],
        ),
        inst(
            3,
            SelectedInstructionKind::ZeroBytes,
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Use),
                op(2, 3, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            4,
            SelectedInstructionKind::CopyBytes,
            vec![
                op(0, 1, RegisterOperandAccess::Use),
                op(1, 0, RegisterOperandAccess::Use),
                op(2, 2, RegisterOperandAccess::Use),
                op(3, 4, RegisterOperandAccess::Def),
                op(4, 5, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            5,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 6, RegisterOperandAccess::Def),
            ],
        ),
    ];
    let vregs = vec![
        vreg(0, 0, u64_ty()),
        vreg(1, 1, u64_ty()),
        vreg(2, 2, u64_ty()),
        vreg(3, 3, u64_ty()),
        vreg(4, 4, u64_ty()),
        vreg(5, 4, u64_ty()),
        vreg(6, 5, u64_ty()),
    ];
    let mut func = make_view_function(instructions, vregs, Vec::new(), 6);
    let slots = &mut std::sync::Arc::make_mut(&mut func.contracts).local_storage_slots;
    slots.push(selected_instructions::SelectedLocalStorageSlot {
        id: slot,
        byte_size: 320,
        alignment: 8,
        reason: selected_instructions::StackSlotReason::for_test_slot(slot),
    });
    slots.push(selected_instructions::SelectedLocalStorageSlot {
        id: src_slot,
        byte_size: 320,
        alignment: 8,
        reason: selected_instructions::StackSlotReason::for_test_slot(src_slot),
    });
    cleanup(&mut func);
    assert!(
        !func.blocks[0]
            .instructions
            .iter()
            .any(|i| i.kind == SelectedInstructionKind::ZeroBytes),
        "dead ZeroBytes before full-extent CopyBytes overwrite must be elided"
    );
}

fn make_foreign_call_record(
    call_instruction: SelectedInstructionId,
    foreign_operation: OperationId,
    boundary: semantic_vocabulary::BoundaryMachineId,
) -> selected_instructions::SelectedNormalizedForeignCall {
    let target_profile = target::TargetProfile::LinuxX64;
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
        target::ForeignLocatorCandidate::ElfVersioned {
            object: b"libc.so.6".to_vec(),
            symbol: b"memcpy".to_vec(),
            version: b"GLIBC_2.14".to_vec(),
        },
        target_profile,
    )
    .unwrap();
    selected_instructions::SelectedNormalizedForeignCall {
        transport: Default::default(),
        instruction: call_instruction,
        invocation_site: foreign_operation.into(),
        call: target_vocabulary::LegalizedNormalizedForeignCall {
            suspension_crossing: None,
            boundary,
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
                    requirement_identity: "DarwinCopy::transfer".into(),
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
}

#[test]
fn forwards_structural_abi_transport_load_for_normalized_foreign_call_and_elides_dead_store() {
    let foreign_operation = OperationId::new(17).unwrap();
    let boundary = semantic_vocabulary::BoundaryMachineId::new(3).unwrap();
    let view_place = PlaceId::new(9).unwrap();
    let slot = LocalStorageSlotId::Structural {
        operation: OperationId::new(10).unwrap(),
        place: view_place,
    };
    let foreign_provenance = SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            operations: vec![foreign_operation],
            ..Default::default()
        },
    );
    let mut load_inst = inst(
        3,
        SelectedInstructionKind::Load64 { byte_offset: 0 },
        vec![
            op(0, 1, RegisterOperandAccess::Use),
            op(1, 2, RegisterOperandAccess::Def),
        ],
    );
    load_inst.provenance = foreign_provenance.clone();
    let mut copy_inst = inst(
        4,
        SelectedInstructionKind::CopyI64,
        vec![
            op(0, 2, RegisterOperandAccess::Use),
            op(1, 3, RegisterOperandAccess::Def),
        ],
    );
    copy_inst.provenance = foreign_provenance.clone();
    let mut call_inst = inst(
        5,
        SelectedInstructionKind::NormalizedForeignCall {
            boundary,
            ordinal: 0,
        },
        vec![SelectedOperand {
            operand: 0,
            virtual_register: VirtualRegisterId(3),
            access: RegisterOperandAccess::Use,
            class: gpr_class(),
            fixed_view: Some(RegisterViewId(0)),
            tied_to: None,
            early_clobber: false,
        }],
    );
    call_inst.provenance = foreign_provenance;

    let instructions = vec![
        inst(
            0,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(0x1000),
            },
            vec![op(0, 0, RegisterOperandAccess::Def)],
        ),
        inst(
            1,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            vec![op(0, 1, RegisterOperandAccess::Def)],
        ),
        inst(
            2,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            vec![
                op(0, 1, RegisterOperandAccess::Use),
                op(1, 0, RegisterOperandAccess::Use),
            ],
        ),
        load_inst,
        copy_inst,
        call_inst,
    ];
    let vregs = vec![
        vreg(0, 0, u64_ty()),
        vreg(1, 1, u64_ty()),
        VirtualRegister {
            id: VirtualRegisterId(2),
            scalar_type: u64_ty(),
            class: gpr_class(),
            origin: VirtualRegisterOrigin::AbiTransport {
                instruction: SelectedInstructionId(3),
                place: view_place,
                byte_offset: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: VirtualRegisterId(3),
            scalar_type: u64_ty(),
            class: gpr_class(),
            origin: VirtualRegisterOrigin::AbiTransport {
                instruction: SelectedInstructionId(4),
                place: view_place,
                byte_offset: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];
    let mut func = make_view_function(instructions, vregs, Vec::new(), 0);
    let contracts = std::sync::Arc::make_mut(&mut func.contracts);
    contracts
        .local_storage_slots
        .push(selected_instructions::SelectedLocalStorageSlot {
            id: slot,
            byte_size: 8,
            alignment: 8,
            reason: selected_instructions::StackSlotReason::for_test_slot(slot),
        });
    contracts
        .normalized_foreign_calls
        .push(make_foreign_call_record(
            SelectedInstructionId(5),
            foreign_operation,
            boundary,
        ));

    cleanup(&mut func);

    assert!(
        !func.blocks[0]
            .instructions
            .iter()
            .any(|instruction| matches!(instruction.kind, SelectedInstructionKind::Load64 { .. })),
        "structural AbiTransport Load64 for NormalizedForeignCall must be forwarded"
    );
    assert!(
        !func.blocks[0]
            .instructions
            .iter()
            .any(|instruction| matches!(instruction.kind, SelectedInstructionKind::Store { .. })),
        "now-dead Store to non-escaping structural slot must be elided"
    );
    let copy_after = func.blocks[0]
        .instructions
        .iter()
        .find(|instruction| instruction.id == SelectedInstructionId(4))
        .expect("CopyI64 feeding call argument must remain");
    assert_eq!(
        copy_after.operands[0].virtual_register,
        VirtualRegisterId(0),
        "CopyI64 must consume the forwarded address register directly"
    );
}

#[test]
fn preserves_scalar_instruction_result_and_boundary_loads_for_normalized_foreign_call() {
    let foreign_operation = OperationId::new(18).unwrap();
    let boundary = semantic_vocabulary::BoundaryMachineId::new(4).unwrap();
    let scalar_value = ValueId::new(42).unwrap();
    let structural_slot = LocalStorageSlotId::Structural {
        operation: OperationId::new(11).unwrap(),
        place: PlaceId::new(11).unwrap(),
    };
    let boundary_slot = LocalStorageSlotId::Boundary {
        operation: foreign_operation,
    };
    let mut scalar_load = inst(
        3,
        SelectedInstructionKind::Load64 { byte_offset: 0 },
        vec![
            op(0, 1, RegisterOperandAccess::Use),
            op(1, 2, RegisterOperandAccess::Def),
        ],
    );
    scalar_load.provenance = SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            operations: vec![foreign_operation],
            values: vec![scalar_value],
            ..Default::default()
        },
    );
    let mut boundary_load = inst(
        6,
        SelectedInstructionKind::Load64 { byte_offset: 0 },
        vec![
            op(0, 3, RegisterOperandAccess::Use),
            op(1, 4, RegisterOperandAccess::Def),
        ],
    );
    boundary_load.provenance = SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            operations: vec![foreign_operation],
            ..Default::default()
        },
    );
    let mut call_inst = inst(
        7,
        SelectedInstructionKind::NormalizedForeignCall {
            boundary,
            ordinal: 0,
        },
        vec![],
    );
    call_inst.provenance = SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            operations: vec![foreign_operation],
            ..Default::default()
        },
    );

    let instructions = vec![
        inst(
            0,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(0x2000),
            },
            vec![op(0, 0, RegisterOperandAccess::Def)],
        ),
        inst(
            1,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(structural_slot),
                byte_offset: 0,
            },
            vec![op(0, 1, RegisterOperandAccess::Def)],
        ),
        inst(
            2,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            vec![
                op(0, 1, RegisterOperandAccess::Use),
                op(1, 0, RegisterOperandAccess::Use),
            ],
        ),
        scalar_load,
        inst(
            4,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(boundary_slot),
                byte_offset: 0,
            },
            vec![op(0, 3, RegisterOperandAccess::Def)],
        ),
        inst(
            5,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            vec![
                op(0, 3, RegisterOperandAccess::Use),
                op(1, 0, RegisterOperandAccess::Use),
            ],
        ),
        boundary_load,
        call_inst,
    ];
    let vregs = vec![
        vreg(0, 0, u64_ty()),
        vreg(1, 1, u64_ty()),
        VirtualRegister {
            id: VirtualRegisterId(2),
            scalar_type: u64_ty(),
            class: gpr_class(),
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(3),
                source_value: scalar_value,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        vreg(3, 4, u64_ty()),
        VirtualRegister {
            id: VirtualRegisterId(4),
            scalar_type: u64_ty(),
            class: gpr_class(),
            origin: VirtualRegisterOrigin::AbiTransport {
                instruction: SelectedInstructionId(6),
                place: PlaceId::new(12).unwrap(),
                byte_offset: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
    ];
    let mut func = make_view_function(instructions, vregs, Vec::new(), 2);
    let contracts = std::sync::Arc::make_mut(&mut func.contracts);
    contracts
        .local_storage_slots
        .push(selected_instructions::SelectedLocalStorageSlot {
            id: structural_slot,
            byte_size: 8,
            alignment: 8,
            reason: selected_instructions::StackSlotReason::for_test_slot(structural_slot),
        });
    contracts
        .local_storage_slots
        .push(selected_instructions::SelectedLocalStorageSlot {
            id: boundary_slot,
            byte_size: 8,
            alignment: 8,
            reason: selected_instructions::StackSlotReason::for_test_slot(boundary_slot),
        });
    contracts
        .normalized_foreign_calls
        .push(make_foreign_call_record(
            SelectedInstructionId(7),
            foreign_operation,
            boundary,
        ));

    cleanup(&mut func);

    assert!(
        func.blocks[0]
            .instructions
            .iter()
            .any(|instruction| instruction.id == SelectedInstructionId(3)),
        "scalar InstructionResult Load64 pinned by NormalizedForeignCall must stay intact"
    );
    assert!(
        func.blocks[0]
            .instructions
            .iter()
            .any(|instruction| instruction.id == SelectedInstructionId(6)),
        "Boundary-slot Load64 belonging to NormalizedForeignCall must stay intact"
    );
}

#[test]
fn entry_pre_escape_dse_preserves_store_read_through_untracked_fixed_view_copy() {
    let slot = LocalStorageSlotId::Structural {
        operation: OperationId::new(41).unwrap(),
        place: PlaceId::new(41).unwrap(),
    };
    let mut pinned_copy_dst = op(1, 3, RegisterOperandAccess::Def);
    pinned_copy_dst.fixed_view = Some(RegisterViewId(0));

    let instructions = vec![
        inst(
            0,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            vec![op(0, 0, RegisterOperandAccess::Def)],
        ),
        inst(
            1,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(11),
            },
            vec![op(0, 1, RegisterOperandAccess::Def)],
        ),
        inst(
            2,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(22),
            },
            vec![op(0, 2, RegisterOperandAccess::Def)],
        ),
        inst(
            3,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 1, RegisterOperandAccess::Use),
            ],
        ),
        inst(
            4,
            SelectedInstructionKind::CopyI64,
            vec![op(0, 0, RegisterOperandAccess::Use), pinned_copy_dst],
        ),
        inst(
            5,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            vec![
                op(0, 3, RegisterOperandAccess::Use),
                op(1, 4, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            6,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Use),
            ],
        ),
        // Keep the second store live by reading through `p0` afterwards.
        inst(
            7,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 5, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            8,
            SelectedInstructionKind::WrappingAddI64,
            vec![
                op(0, 4, RegisterOperandAccess::Use),
                op(1, 5, RegisterOperandAccess::Use),
                op(2, 6, RegisterOperandAccess::Def),
            ],
        ),
    ];
    let vregs = vec![
        vreg(0, 0, u64_ty()),
        vreg(1, 1, u64_ty()),
        vreg(2, 2, u64_ty()),
        vreg(3, 4, u64_ty()),
        vreg(4, 5, u64_ty()),
        vreg(5, 7, u64_ty()),
        vreg(6, 8, u64_ty()),
    ];
    let mut func = make_view_function(instructions, vregs, Vec::new(), 6);
    std::sync::Arc::make_mut(&mut func.contracts)
        .local_storage_slots
        .push(selected_instructions::SelectedLocalStorageSlot {
            id: slot,
            byte_size: 8,
            alignment: 8,
            reason: selected_instructions::StackSlotReason::for_test_slot(slot),
        });

    assert!(
        !super::eliminate_dead_local_slot_stores(&mut func, None, &[]),
        "untracked fixed-view CopyI64 must mark pre-escape point so live first store is kept"
    );
    let store_count = func.blocks[0]
        .instructions
        .iter()
        .filter(|i| matches!(i.kind, SelectedInstructionKind::Store { .. }))
        .count();
    assert_eq!(store_count, 2);
}

#[test]
fn forward_local_slot_loads_preserves_exact_arithmetic_source_value_provenance() {
    let slot = LocalStorageSlotId::Structural {
        operation: OperationId::new(42).unwrap(),
        place: PlaceId::new(42).unwrap(),
    };
    let build = |use_exact_add: bool, same_source_value: bool| {
        let stored_val_id = ValueId::new(100).unwrap();
        let loaded_val_id = if same_source_value {
            stored_val_id
        } else {
            ValueId::new(101).unwrap()
        };
        let add_kind = if use_exact_add {
            SelectedInstructionKind::ExactAddI64 {
                obligation: semantic_vocabulary::ObligationId::new(1).unwrap(),
                accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes(
                    [7; 32],
                ),
            }
        } else {
            SelectedInstructionKind::WrappingAddI64
        };
        let instructions = vec![
            inst(
                0,
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset: 0,
                },
                vec![op(0, 0, RegisterOperandAccess::Def)],
            ),
            inst(
                1,
                SelectedInstructionKind::MaterializeI64 {
                    value: IntegerValue::Unsigned(5),
                },
                vec![op(0, 1, RegisterOperandAccess::Def)],
            ),
            inst(
                2,
                SelectedInstructionKind::Store {
                    byte_offset: 0,
                    byte_size: 8,
                },
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Use),
                ],
            ),
            inst(
                3,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 2, RegisterOperandAccess::Def),
                ],
            ),
            inst(
                4,
                add_kind,
                vec![
                    op(0, 2, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Use),
                    op(2, 3, RegisterOperandAccess::Def),
                ],
            ),
        ];
        let vregs = vec![
            vreg(0, 0, u64_ty()),
            VirtualRegister {
                id: VirtualRegisterId(1),
                scalar_type: u64_ty(),
                class: gpr_class(),
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(1),
                    source_value: stored_val_id,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            VirtualRegister {
                id: VirtualRegisterId(2),
                scalar_type: u64_ty(),
                class: gpr_class(),
                origin: VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(3),
                    source_value: loaded_val_id,
                },
                definition_site: None,
                entry_fixed_view: None,
            },
            vreg(3, 4, u64_ty()),
        ];
        let mut func = make_view_function(instructions, vregs, Vec::new(), 3);
        std::sync::Arc::make_mut(&mut func.contracts)
            .local_storage_slots
            .push(selected_instructions::SelectedLocalStorageSlot {
                id: slot,
                byte_size: 8,
                alignment: 8,
                reason: selected_instructions::StackSlotReason::for_test_slot(slot),
            });
        func
    };

    // Distinct source values feeding ExactAddI64 must NOT forward.
    let mut exact_distinct = build(true, false);
    let mut cfg = None;
    assert!(
        !super::forward_local_slot_loads(&mut exact_distinct, &mut cfg),
        "Load64 feeding ExactAddI64 must not be replaced by a register with a different source_value"
    );
    assert!(
        exact_distinct.blocks[0]
            .instructions
            .iter()
            .any(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. }))
    );

    // Same source value feeding ExactAddI64 MAY forward.
    let mut exact_same = build(true, true);
    let mut cfg = None;
    assert!(super::forward_local_slot_loads(&mut exact_same, &mut cfg));

    // Distinct source values feeding WrappingAddI64 MAY forward.
    let mut wrapping_distinct = build(false, false);
    let mut cfg = None;
    assert!(super::forward_local_slot_loads(
        &mut wrapping_distinct,
        &mut cfg
    ));
}

#[test]
fn forward_local_slot_loads_preserves_provenance_on_operation_continuation() {
    use selected_instructions::{
        SelectedBlockId, SelectedInstructionProvenance, SelectedInstructionProvenanceData,
        SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator,
    };
    let slot = LocalStorageSlotId::Structural {
        operation: OperationId::new(43).unwrap(),
        place: PlaceId::new(43).unwrap(),
    };
    let mut load = inst(
        3,
        SelectedInstructionKind::Load64 { byte_offset: 0 },
        vec![
            op(0, 0, RegisterOperandAccess::Use),
            op(1, 2, RegisterOperandAccess::Def),
        ],
    );
    load.provenance = SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
        operations: vec![OperationId::new(77).unwrap()],
        values: vec![ValueId::new(88).unwrap()],
        ..Default::default()
    });
    let instructions = vec![
        inst(
            0,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            vec![op(0, 0, RegisterOperandAccess::Def)],
        ),
        inst(
            1,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(9),
            },
            vec![op(0, 1, RegisterOperandAccess::Def)],
        ),
        inst(
            2,
            SelectedInstructionKind::Store {
                byte_offset: 0,
                byte_size: 8,
            },
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 1, RegisterOperandAccess::Use),
            ],
        ),
        load,
    ];
    let vregs = vec![
        vreg(0, 0, u64_ty()),
        vreg(1, 1, u64_ty()),
        vreg(2, 3, u64_ty()),
    ];
    let mut func = make_view_function(instructions, vregs, Vec::new(), 2);
    func.blocks[0].terminator = SelectedTerminator::Jump {
        instruction: inst(99, SelectedInstructionKind::Jump, Vec::new()),
        successor: SelectedSuccessor {
            role: SelectedSuccessorRole::OperationContinuation {
                operation: OperationId::new(50).unwrap(),
            },
            psi_edge: None,
            block: SelectedBlockId(0),
            source_target: semantic_vocabulary::BlockId::new(1).unwrap(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        },
    };
    std::sync::Arc::make_mut(&mut func.contracts)
        .local_storage_slots
        .push(selected_instructions::SelectedLocalStorageSlot {
            id: slot,
            byte_size: 8,
            alignment: 8,
            reason: selected_instructions::StackSlotReason::for_test_slot(slot),
        });
    let mut cfg = None;
    assert!(
        !super::forward_local_slot_loads(&mut func, &mut cfg),
        "Load64 with non-empty operations/values provenance must not be deleted on OperationContinuation block"
    );
}

#[test]
fn forward_local_slot_loads_propagates_across_jump_with_program_counter_implicit_defs() {
    use register_model::RegisterUnitId;
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedSuccessor,
        SelectedSuccessorRole, SelectedTerminator,
    };

    let target_block = semantic_vocabulary::BlockId::new(2).unwrap();
    let slot = LocalStorageSlotId::StructuralBlockParameter {
        block: target_block,
        place: PlaceId::new(44).unwrap(),
    };

    let mut jump_inst = inst(90, SelectedInstructionKind::Jump, Vec::new());
    jump_inst.implicit_uses = [RegisterUnitId(162)].as_slice().into();
    jump_inst.implicit_defs = [RegisterUnitId(162)].as_slice().into();

    let block0_insts = vec![
        inst(
            0,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(42),
            },
            vec![op(0, 0, RegisterOperandAccess::Def)],
        ),
        inst(
            1,
            SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            vec![op(0, 0, RegisterOperandAccess::Use)],
        ),
    ];
    let block1_insts = vec![
        inst(
            2,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            vec![op(0, 1, RegisterOperandAccess::Def)],
        ),
        inst(
            3,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            vec![
                op(0, 1, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            4,
            SelectedInstructionKind::WrappingAddI64,
            vec![
                op(0, 2, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Use),
                op(2, 3, RegisterOperandAccess::Def),
            ],
        ),
    ];

    let vregs = vec![
        vreg(0, 0, u64_ty()),
        vreg(1, 2, u64_ty()),
        vreg(2, 3, u64_ty()),
        vreg(3, 4, u64_ty()),
    ];
    let mut func = make_view_function(block1_insts, vregs, Vec::new(), 3);
    let return_term = func.blocks[0].terminator.clone();
    let b1_insts = std::mem::take(&mut func.blocks[0].instructions);
    func.blocks[0].instructions = block0_insts;
    func.blocks[0].terminator = SelectedTerminator::Jump {
        instruction: jump_inst,
        successor: SelectedSuccessor {
            role: SelectedSuccessorRole::EdgeTransferContinuation,
            psi_edge: None,
            block: SelectedBlockId(1),
            source_target: target_block,
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        },
    };
    func.blocks.push(SelectedBlock {
        id: SelectedBlockId(1),
        origin: SelectedBlockOrigin::Source(target_block),
        instructions: b1_insts,
        terminator: return_term,
    });
    std::sync::Arc::make_mut(&mut func.contracts)
        .local_storage_slots
        .push(selected_instructions::SelectedLocalStorageSlot {
            id: slot,
            byte_size: 16,
            alignment: 8,
            reason: selected_instructions::StackSlotReason::for_test_slot(slot),
        });

    let mut cfg = None;
    assert!(
        super::forward_local_slot_loads(&mut func, &mut cfg),
        "Store64 must forward across Jump carrying PC implicit_defs into single-predecessor block"
    );
    assert!(
        !func.blocks[1]
            .instructions
            .iter()
            .any(|i| matches!(i.kind, SelectedInstructionKind::Load64 { .. })),
        "forwarded Load64 in successor block must be removed"
    );
    let consumer = func.blocks[1]
        .instructions
        .iter()
        .find(|i| i.kind == SelectedInstructionKind::WrappingAddI64)
        .expect("consumer instruction must remain");
    assert_eq!(consumer.operands[0].virtual_register, VirtualRegisterId(0));
    assert_eq!(consumer.operands[1].virtual_register, VirtualRegisterId(0));
}

#[test]
fn local_slot_forwarding_skips_edge_transported_stored_value_across_edge() {
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedSuccessor,
        SelectedSuccessorRole, SelectedValueBinding, SelectedValueTransport,
    };
    use semantic_vocabulary::{BlockId, EdgeId};
    use target_vocabulary::ValueBinding;

    let target_block = BlockId::new(2).unwrap();
    let slot = LocalStorageSlotId::StructuralBlockParameter {
        block: BlockId::new(1).unwrap(),
        place: PlaceId::new(1).unwrap(),
    };
    let block0_insts = vec![
        inst(
            0,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(42),
            },
            vec![op(0, 0, RegisterOperandAccess::Def)],
        ),
        inst(
            1,
            SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            vec![op(0, 0, RegisterOperandAccess::Use)],
        ),
    ];
    let block1_insts = vec![
        inst(
            2,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            vec![op(0, 2, RegisterOperandAccess::Def)],
        ),
        inst(
            3,
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            vec![
                op(0, 2, RegisterOperandAccess::Use),
                op(1, 3, RegisterOperandAccess::Def),
            ],
        ),
        inst(
            4,
            SelectedInstructionKind::WrappingAddI64,
            vec![
                op(0, 1, RegisterOperandAccess::Use),
                op(1, 3, RegisterOperandAccess::Use),
                op(2, 4, RegisterOperandAccess::Def),
            ],
        ),
    ];
    let vregs = vec![
        vreg(0, 0, u64_ty()),
        VirtualRegister {
            id: VirtualRegisterId(1),
            scalar_type: u64_ty(),
            class: gpr_class(),
            origin: VirtualRegisterOrigin::BlockParameter {
                block: SelectedBlockId(1),
                source_value: ValueId::new(2).unwrap(),
                parameter_index: 0,
            },
            entry_fixed_view: None,
            definition_site: None,
        },
        vreg(2, 2, u64_ty()),
        vreg(3, 3, u64_ty()),
        vreg(4, 4, u64_ty()),
    ];
    let mut func = make_view_function(block1_insts, vregs, Vec::new(), 4);
    let return_term = func.blocks[0].terminator.clone();
    let b1_insts = std::mem::take(&mut func.blocks[0].instructions);
    func.blocks[0].instructions = block0_insts;
    func.blocks[0].terminator = SelectedTerminator::Jump {
        instruction: inst(90, SelectedInstructionKind::Jump, Vec::new()),
        successor: SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: Some(EdgeId::new(28).unwrap()),
            block: SelectedBlockId(1),
            source_target: target_block,
            bindings: vec![SelectedValueBinding {
                semantic: ValueBinding {
                    parameter: ValueId::new(2).unwrap(),
                    argument: ValueId::new(1).unwrap(),
                    scalar_type: u64_ty(),
                },
                transport: SelectedValueTransport::Registers {
                    argument: VirtualRegisterId(0),
                    parameter: VirtualRegisterId(1),
                },
            }],
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        },
    };
    func.blocks.push(SelectedBlock {
        id: SelectedBlockId(1),
        origin: SelectedBlockOrigin::Source(target_block),
        instructions: b1_insts,
        terminator: return_term,
    });
    std::sync::Arc::make_mut(&mut func.contracts)
        .local_storage_slots
        .push(selected_instructions::SelectedLocalStorageSlot {
            id: slot,
            byte_size: 16,
            alignment: 8,
            reason: selected_instructions::StackSlotReason::for_test_slot(slot),
        });

    let mut cfg = None;
    assert!(
        !super::forward_local_slot_loads(&mut func, &mut cfg),
        "edge-transported argument v0 must not be forwarded into block 1 where tied parameter v1 is live"
    );
}
