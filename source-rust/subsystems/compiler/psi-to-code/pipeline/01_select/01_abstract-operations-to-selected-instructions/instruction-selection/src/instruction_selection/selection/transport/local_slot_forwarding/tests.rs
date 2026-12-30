// Unit tests for local-slot load forwarding and dead store elimination.

fn cleanup(function: &mut selected_instructions::SelectedFunction) {
    super::super::cleanup(function, None, None);
}
use super::super::tests::{TestInstructions, make_view_function, op};
use register_model::{
    RegisterClassId, RegisterConstraintKey, RegisterOperandAccess, RegisterViewId,
};
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedInstructionId, SelectedInstructionKind,
    SelectedInstructionProvenance, SelectedMemoryAccess, SelectedMemoryAccessOrigin,
    SelectedMemoryAccessRole, SelectedOperand, SelectedTerminator, VirtualRegister,
    VirtualRegisterId, VirtualRegisterOrigin,
};
use semantic_vocabulary::{IntegerSign, IntegerType, OperationId, PlaceId, ScalarType, ValueId};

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

const LOCAL: TestInstructions = TestInstructions(RegisterConstraintKey::instruction(1));

fn vreg(id: u32, def_instruction: u32, scalar_type: ScalarType) -> VirtualRegister {
    VirtualRegister {
        id: VirtualRegisterId(id),
        scalar_type,
        class: gpr_class(),
        origin: VirtualRegisterOrigin::InstructionResult {
            instruction: SelectedInstructionId(def_instruction),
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
        LOCAL.with_operands(
            id,
            SelectedInstructionKind::Load8 { byte_offset: 2 },
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, dst, RegisterOperandAccess::Def),
            ],
        )
    };
    let instructions = vec![
        LOCAL.local_address(0, slot, 0, 0),
        LOCAL.unsigned(1, 2, 1),
        LOCAL.unsigned(2, 37, 2),
        load(3, 3),
        LOCAL.wrap_add(4, 0, 1, 4),
        LOCAL.store(5, 0, 1, 4, 2),
        load(6, 5),
        LOCAL.wrap_add(7, 3, 5, 6),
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
        LOCAL.unsigned(0, 0x1122_3344, 0),
        LOCAL.unsigned(1, 0x5566_7788, 1),
        LOCAL.local_address(2, slot, 0, 2),
        LOCAL.with_operands(
            3,
            SelectedInstructionKind::AddressOffset { byte_offset: 4 },
            vec![
                op(0, 2, RegisterOperandAccess::Use),
                op(1, 3, RegisterOperandAccess::Def),
            ],
        ),
        LOCAL.store(4, 0, 4, 2, 0),
        LOCAL.store(5, 0, 4, 3, 1),
        LOCAL.load32(6, 0, 2, 4),
        LOCAL.load32(7, 0, 3, 5),
        LOCAL.wrap_add(8, 4, 5, 6),
    ];
    let virtual_registers = vec![
        vreg(0, 0, u32_ty()),
        vreg(1, 1, u32_ty()),
        vreg(2, 2, u64_ty()),
        vreg(3, 3, u64_ty()),
        vreg(4, 6, u32_ty()),
        vreg(5, 7, u32_ty()),
        vreg(6, 8, u32_ty()),
    ];
    let mut func = make_view_function(instructions, virtual_registers, Vec::new(), 6);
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
        LOCAL.with_operands(
            0,
            SelectedInstructionKind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::signed(-1),
            },
            vec![op(0, 0, RegisterOperandAccess::Def)],
        ),
        LOCAL.local_address(1, slot, 0, 1),
        LOCAL.store(2, 0, 4, 1, 0),
        LOCAL.load32(3, 0, 1, 2),
        LOCAL.load32(4, 0, 1, 3),
        LOCAL.store(5, 2, 1, 1, 0),
        LOCAL.load32(6, 0, 1, 4),
        LOCAL.wrap_add(7, 3, 4, 5),
    ];
    let virtual_registers = vec![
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
    let mut func = make_view_function(instructions, virtual_registers, accesses, 5);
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
        LOCAL.unsigned(0, 11, 0),
        LOCAL.unsigned(1, 99, 1),
        LOCAL.local_address(2, slot, 0, 2),
        LOCAL.store(3, 0, 4, 2, 0),
        LOCAL.store(4, 8, 8, 2, 1),
        LOCAL.load32(5, 0, 2, 3),
    ];
    let virtual_registers = vec![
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
    let mut func = make_view_function(instructions, virtual_registers, accesses, 3);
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
        LOCAL.unsigned(0, 0, 0),
        // v1 = 1, v2 = 2, v3 = 3, v4 = 0 (used by partial-overwrite zero-init at offset 16..24)
        LOCAL.unsigned(1, 1, 1),
        LOCAL.unsigned(2, 2, 2),
        LOCAL.unsigned(3, 3, 3),
        LOCAL.unsigned(4, 0, 4),
        // v5 = FrameAddress(slot_local), v6 = FrameAddress(slot_escaped)
        LOCAL.local_address(5, slot_local, 0, 5),
        LOCAL.local_address(6, slot_escaped, 0, 6),
        // Dead overwritten 8-byte zero-init at [0..8), overwritten by [0..4) + [4..8):
        LOCAL.store(7, 0, 8, 5, 0),
        LOCAL.store(8, 0, 4, 5, 1),
        LOCAL.store(9, 4, 4, 5, 2),
        // Dead unread store at [8..16) (no Load overlaps [8..16)):
        LOCAL.store(10, 8, 8, 5, 3),
        // Live partial overwrite at [16..24): 8-byte zero + 1-byte tag, read as 8 bytes:
        LOCAL.store(11, 16, 8, 5, 4),
        LOCAL.store(12, 16, 1, 5, 1),
        // Read [0..8) and [16..24) from slot_local:
        LOCAL.load64(13, 0, 5, 7),
        LOCAL.load64(14, 16, 5, 8),
        // Store to slot_escaped whose address escapes via WrappingAddI64:
        LOCAL.store(15, 0, 8, 6, 3),
        LOCAL.wrap_add(16, 7, 8, 9),
        LOCAL.wrap_add(17, 9, 6, 10),
    ];
    let virtual_registers = vec![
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
    let mut func = make_view_function(instructions, virtual_registers, Vec::new(), 10);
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
        LOCAL.local_address(0, slot, 0, 0),
        LOCAL.with_operands(
            1,
            SelectedInstructionKind::PackedMaterializeZero,
            vec![op(0, 1, RegisterOperandAccess::Def)],
        ),
        LOCAL.with_operands(
            2,
            SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 1, RegisterOperandAccess::Use),
            ],
        ),
        LOCAL.unsigned(3, 42, 2),
        LOCAL.store(4, 0, 4, 0, 2),
        LOCAL.store(5, 4, 4, 0, 2),
        LOCAL.store(6, 8, 4, 0, 2),
        LOCAL.store(7, 12, 4, 0, 2),
        // Escape pointer AFTER full overwrite:
        LOCAL.wrap_add(8, 0, 2, 3),
    ];
    let virtual_registers = vec![
        vreg(0, 0, u64_ty()),
        vreg(1, 1, u128_ty()),
        vreg(2, 3, u32_ty()),
        vreg(3, 8, u64_ty()),
    ];
    let mut func = make_view_function(instructions, virtual_registers, Vec::new(), 3);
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
            LOCAL.local_address(0, slot, 0, 0),
            LOCAL.with_operands(
                1,
                SelectedInstructionKind::PackedMaterializeZero,
                vec![op(0, 1, RegisterOperandAccess::Def)],
            ),
            LOCAL.with_operands(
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
    partial_insts.push(LOCAL.unsigned(3, 7, 2));
    for (id, off) in [(4, 0), (5, 4), (6, 8)] {
        partial_insts.push(LOCAL.store(id, off, 4, 0, 2));
    }
    partial_insts.push(LOCAL.load32(7, 12, 0, 3));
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
    read_before_overwrite.push(LOCAL.load32(3, 0, 0, 2));
    for (id, off) in [(4, 0), (5, 8)] {
        read_before_overwrite.push(LOCAL.store(id, off, 8, 0, 2));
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
    let source_slot = LocalStorageSlotId::Structural {
        operation: OperationId::new(13).unwrap(),
        place: PlaceId::new(13).unwrap(),
    };
    let instructions = vec![
        LOCAL.local_address(0, slot, 0, 0),
        LOCAL.local_address(1, source_slot, 0, 1),
        LOCAL.unsigned(2, 320, 2),
        LOCAL.with_operands(
            3,
            SelectedInstructionKind::ZeroBytes,
            vec![
                op(0, 0, RegisterOperandAccess::Use),
                op(1, 2, RegisterOperandAccess::Use),
                op(2, 3, RegisterOperandAccess::Def),
            ],
        ),
        LOCAL.with_operands(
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
        LOCAL.load64(5, 0, 0, 6),
    ];
    let virtual_registers = vec![
        vreg(0, 0, u64_ty()),
        vreg(1, 1, u64_ty()),
        vreg(2, 2, u64_ty()),
        vreg(3, 3, u64_ty()),
        vreg(4, 4, u64_ty()),
        vreg(5, 4, u64_ty()),
        vreg(6, 5, u64_ty()),
    ];
    let mut func = make_view_function(instructions, virtual_registers, Vec::new(), 6);
    let slots = &mut std::sync::Arc::make_mut(&mut func.contracts).local_storage_slots;
    slots.push(selected_instructions::SelectedLocalStorageSlot {
        id: slot,
        byte_size: 320,
        alignment: 8,
        reason: selected_instructions::StackSlotReason::for_test_slot(slot),
    });
    slots.push(selected_instructions::SelectedLocalStorageSlot {
        id: source_slot,
        byte_size: 320,
        alignment: 8,
        reason: selected_instructions::StackSlotReason::for_test_slot(source_slot),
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
    let mut load_instruction = LOCAL.load64(3, 0, 1, 2);
    load_instruction.provenance = foreign_provenance.clone();
    let mut copy_instruction = LOCAL.with_operands(
        4,
        SelectedInstructionKind::CopyI64,
        vec![
            op(0, 2, RegisterOperandAccess::Use),
            op(1, 3, RegisterOperandAccess::Def),
        ],
    );
    copy_instruction.provenance = foreign_provenance.clone();
    let mut call_instruction = LOCAL.with_operands(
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
    call_instruction.provenance = foreign_provenance;

    let instructions = vec![
        LOCAL.unsigned(0, 0x1000, 0),
        LOCAL.local_address(1, slot, 0, 1),
        LOCAL.store(2, 0, 8, 1, 0),
        load_instruction,
        copy_instruction,
        call_instruction,
    ];
    let virtual_registers = vec![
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
    let mut func = make_view_function(instructions, virtual_registers, Vec::new(), 0);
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
    let mut scalar_load = LOCAL.load64(3, 0, 1, 2);
    scalar_load.provenance = SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            operations: vec![foreign_operation],
            values: vec![scalar_value],
            ..Default::default()
        },
    );
    let mut boundary_load = LOCAL.load64(6, 0, 3, 4);
    boundary_load.provenance = SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            operations: vec![foreign_operation],
            ..Default::default()
        },
    );
    let mut call_instruction = LOCAL.with_operands(
        7,
        SelectedInstructionKind::NormalizedForeignCall {
            boundary,
            ordinal: 0,
        },
        vec![],
    );
    call_instruction.provenance = SelectedInstructionProvenance::from_data(
        selected_instructions::SelectedInstructionProvenanceData {
            operations: vec![foreign_operation],
            ..Default::default()
        },
    );

    let instructions = vec![
        LOCAL.unsigned(0, 0x2000, 0),
        LOCAL.local_address(1, structural_slot, 0, 1),
        LOCAL.store(2, 0, 8, 1, 0),
        scalar_load,
        LOCAL.local_address(4, boundary_slot, 0, 3),
        LOCAL.store(5, 0, 8, 3, 0),
        boundary_load,
        call_instruction,
    ];
    let virtual_registers = vec![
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
    let mut func = make_view_function(instructions, virtual_registers, Vec::new(), 2);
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
        LOCAL.local_address(0, slot, 0, 0),
        LOCAL.unsigned(1, 11, 1),
        LOCAL.unsigned(2, 22, 2),
        LOCAL.store(3, 0, 8, 0, 1),
        LOCAL.with_operands(
            4,
            SelectedInstructionKind::CopyI64,
            vec![op(0, 0, RegisterOperandAccess::Use), pinned_copy_dst],
        ),
        LOCAL.load64(5, 0, 3, 4),
        LOCAL.store(6, 0, 8, 0, 2),
        // Keep the second store live by reading through `p0` afterwards.
        LOCAL.load64(7, 0, 0, 5),
        LOCAL.wrap_add(8, 4, 5, 6),
    ];
    let virtual_registers = vec![
        vreg(0, 0, u64_ty()),
        vreg(1, 1, u64_ty()),
        vreg(2, 2, u64_ty()),
        vreg(3, 4, u64_ty()),
        vreg(4, 5, u64_ty()),
        vreg(5, 7, u64_ty()),
        vreg(6, 8, u64_ty()),
    ];
    let mut func = make_view_function(instructions, virtual_registers, Vec::new(), 6);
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
                accepted_fact: selected_instructions::SelectedPayloads::default()
                    .exact_facts
                    .push(optimization_core::AcceptedObligationFactIdentity::from_bytes([7; 32])),
            }
        } else {
            SelectedInstructionKind::WrappingAddI64
        };
        let instructions = vec![
            LOCAL.local_address(0, slot, 0, 0),
            LOCAL.unsigned(1, 5, 1),
            LOCAL.store(2, 0, 8, 0, 1),
            LOCAL.load64(3, 0, 0, 2),
            LOCAL.with_operands(
                4,
                add_kind,
                vec![
                    op(0, 2, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Use),
                    op(2, 3, RegisterOperandAccess::Def),
                ],
            ),
        ];
        let virtual_registers = vec![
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
        let mut func = make_view_function(instructions, virtual_registers, Vec::new(), 3);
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
    let mut load = LOCAL.load64(3, 0, 0, 2);
    load.provenance = SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
        operations: vec![OperationId::new(77).unwrap()],
        values: vec![ValueId::new(88).unwrap()],
        ..Default::default()
    });
    let instructions = vec![
        LOCAL.local_address(0, slot, 0, 0),
        LOCAL.unsigned(1, 9, 1),
        LOCAL.store(2, 0, 8, 0, 1),
        load,
    ];
    let virtual_registers = vec![
        vreg(0, 0, u64_ty()),
        vreg(1, 1, u64_ty()),
        vreg(2, 3, u64_ty()),
    ];
    let mut func = make_view_function(instructions, virtual_registers, Vec::new(), 2);
    func.blocks[0].terminator = SelectedTerminator::Jump {
        instruction: LOCAL.with_operands(99, SelectedInstructionKind::Jump, Vec::new()),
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

    let mut jump_instruction = LOCAL.with_operands(90, SelectedInstructionKind::Jump, Vec::new());
    jump_instruction.implicit_uses = [RegisterUnitId(162)].as_slice().into();
    jump_instruction.implicit_defs = [RegisterUnitId(162)].as_slice().into();

    let block0_insts = vec![
        LOCAL.unsigned(0, 42, 0),
        LOCAL.with_operands(
            1,
            SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot).into(),
                byte_offset: 0,
            },
            vec![op(0, 0, RegisterOperandAccess::Use)],
        ),
    ];
    let block1_insts = vec![
        LOCAL.local_address(2, slot, 0, 1),
        LOCAL.load64(3, 0, 1, 2),
        LOCAL.wrap_add(4, 2, 2, 3),
    ];

    let virtual_registers = vec![
        vreg(0, 0, u64_ty()),
        vreg(1, 2, u64_ty()),
        vreg(2, 3, u64_ty()),
        vreg(3, 4, u64_ty()),
    ];
    let mut func = make_view_function(block1_insts, virtual_registers, Vec::new(), 3);
    let return_term = func.blocks[0].terminator.clone();
    let b1_insts = std::mem::take(&mut func.blocks[0].instructions);
    func.blocks[0].instructions = block0_insts;
    func.blocks[0].terminator = SelectedTerminator::Jump {
        instruction: jump_instruction,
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
        LOCAL.unsigned(0, 42, 0),
        LOCAL.with_operands(
            1,
            SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot).into(),
                byte_offset: 0,
            },
            vec![op(0, 0, RegisterOperandAccess::Use)],
        ),
    ];
    let block1_insts = vec![
        LOCAL.local_address(2, slot, 0, 2),
        LOCAL.load64(3, 0, 2, 3),
        LOCAL.wrap_add(4, 1, 3, 4),
    ];
    let virtual_registers = vec![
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
    let mut func = make_view_function(block1_insts, virtual_registers, Vec::new(), 4);
    let return_term = func.blocks[0].terminator.clone();
    let b1_insts = std::mem::take(&mut func.blocks[0].instructions);
    func.blocks[0].instructions = block0_insts;
    func.blocks[0].terminator = SelectedTerminator::Jump {
        instruction: LOCAL.with_operands(90, SelectedInstructionKind::Jump, Vec::new()),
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

#[test]
fn prefetch_read_preserves_local_slot_forwarding_and_dead_store_elimination() {
    let slot = LocalStorageSlotId::Structural {
        operation: OperationId::new(1).unwrap(),
        place: PlaceId::new(1).unwrap(),
    };
    let instructions = vec![
        LOCAL.unsigned(0, 77, 0),
        LOCAL.unsigned(1, 0x1000, 1),
        LOCAL.local_address(2, slot, 0, 2),
        LOCAL.with_operands(
            3,
            SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot).into(),
                byte_offset: 0,
            },
            vec![op(0, 0, RegisterOperandAccess::Use)],
        ),
        LOCAL.with_operands(
            4,
            SelectedInstructionKind::RegisterAccess {
                operation: terminal_psi::RegisterOperation::PrefetchRead { streaming: false },
            },
            vec![op(0, 1, RegisterOperandAccess::Use)],
        ),
        LOCAL.load64(5, 0, 2, 3),
        LOCAL.wrap_add(6, 3, 0, 4),
    ];
    let virtual_registers = vec![
        vreg(0, 0, u64_ty()),
        vreg(1, 1, u64_ty()),
        vreg(2, 2, u64_ty()),
        vreg(3, 5, u64_ty()),
        vreg(4, 6, u64_ty()),
    ];
    let mut func = make_view_function(instructions, virtual_registers, Vec::new(), 4);
    std::sync::Arc::make_mut(&mut func.contracts)
        .local_storage_slots
        .push(selected_instructions::SelectedLocalStorageSlot {
            id: slot,
            byte_size: 8,
            alignment: 8,
            reason: selected_instructions::StackSlotReason::for_test_slot(slot),
        });
    cleanup(&mut func);

    assert!(
        !func.blocks[0]
            .instructions
            .iter()
            .any(|inst| matches!(inst.kind, SelectedInstructionKind::Load64 { .. })),
        "PrefetchRead must not block local-slot store-to-load forwarding"
    );
    assert!(
        !func.blocks[0]
            .instructions
            .iter()
            .any(|inst| matches!(inst.kind, SelectedInstructionKind::Store64 { .. })),
        "PrefetchRead must not block dead store elimination on unrelated local slots"
    );
    assert!(
        func.blocks[0].instructions.iter().any(|inst| matches!(
            inst.kind,
            SelectedInstructionKind::RegisterAccess {
                operation: terminal_psi::RegisterOperation::PrefetchRead { streaming: false },
            }
        )),
        "PrefetchRead itself must remain live and never be deleted"
    );
}

#[test]
fn multi_pred_join_forwards_single_write_structural_parameter_and_dse_elides_entry_store() {
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedSuccessor,
        SelectedSuccessorRole,
    };
    use semantic_vocabulary::{BlockId, EdgeId};

    let build_diamond = |write_in_branch: bool, escape_in_branch: bool| {
        let slot = LocalStorageSlotId::StructuralParameter {
            place: PlaceId::new(1).unwrap(),
        };
        let b0_insts = vec![
            LOCAL.unsigned(0, 1234, 0),
            LOCAL.unsigned(1, 1, 1),
            LOCAL.local_address(2, slot, 0, 2),
            LOCAL.with_operands(
                3,
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(slot).into(),
                    byte_offset: 0,
                },
                vec![op(0, 0, RegisterOperandAccess::Use)],
            ),
        ];
        let mut b1_insts = vec![LOCAL.unsigned(10, 9999, 5)];
        if write_in_branch {
            b1_insts.push(LOCAL.with_operands(
                11,
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(slot).into(),
                    byte_offset: 0,
                },
                vec![op(0, 5, RegisterOperandAccess::Use)],
            ));
        }
        if escape_in_branch {
            b1_insts.push(LOCAL.with_operands(
                12,
                SelectedInstructionKind::CallUnit {
                    target: selected_instructions::SelectedCallTarget::Machine(
                        semantic_vocabulary::MachineId::new(2).unwrap(),
                    ),
                },
                vec![op(0, 2, RegisterOperandAccess::Use)],
            ));
        }
        let b2_insts = vec![LOCAL.load64(20, 0, 2, 3), LOCAL.wrap_add(21, 3, 0, 4)];
        let virtual_registers = vec![
            vreg(0, 0, u64_ty()),
            vreg(1, 1, u64_ty()),
            vreg(2, 2, u64_ty()),
            vreg(3, 20, u64_ty()),
            vreg(4, 21, u64_ty()),
            vreg(5, 10, u64_ty()),
        ];
        let mut func = make_view_function(b2_insts, virtual_registers, Vec::new(), 4);
        let ret_term = func.blocks[0].terminator.clone();
        let join_insts = std::mem::take(&mut func.blocks[0].instructions);
        let make_succ = |block_id_num: u32, block_raw: u64, edge_raw: u64| SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: Some(EdgeId::new(edge_raw).unwrap()),
            block: SelectedBlockId(block_id_num),
            source_target: BlockId::new(block_raw).unwrap(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        };
        func.blocks[0].instructions = b0_insts;
        func.blocks[0].terminator = SelectedTerminator::ConditionalBranch {
            instruction: LOCAL.with_operands(
                90,
                SelectedInstructionKind::BranchIfNonZeroI64,
                vec![op(0, 1, RegisterOperandAccess::Use)],
            ),
            when_nonzero: make_succ(1, 2, 10),
            when_zero: make_succ(2, 3, 11),
        };
        func.blocks.push(SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
            instructions: b1_insts,
            terminator: SelectedTerminator::Jump {
                instruction: LOCAL.with_operands(91, SelectedInstructionKind::Jump, Vec::new()),
                successor: make_succ(2, 3, 12),
            },
        });
        func.blocks.push(SelectedBlock {
            id: SelectedBlockId(2),
            origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
            instructions: join_insts,
            terminator: ret_term,
        });
        std::sync::Arc::make_mut(&mut func.contracts)
            .local_storage_slots
            .push(selected_instructions::SelectedLocalStorageSlot {
                id: slot,
                byte_size: 8,
                alignment: 8,
                reason: selected_instructions::StackSlotReason::StructuralParameterHome(
                    PlaceId::new(1).unwrap(),
                ),
            });
        func
    };

    // Positive twin: non-escaping single-write StructuralParameter forwards across
    // the multi-predecessor diamond join, and DSE removes the now-unread entry store.
    let mut clean_func = build_diamond(false, false);
    cleanup(&mut clean_func);
    assert!(
        !clean_func.blocks[2]
            .instructions
            .iter()
            .any(|inst| matches!(inst.kind, SelectedInstructionKind::Load64 { .. })),
        "Load64 in multi-predecessor join must forward from dominating single-write block"
    );
    assert!(
        !clean_func.blocks[0]
            .instructions
            .iter()
            .any(|inst| matches!(inst.kind, SelectedInstructionKind::Store64 { .. })),
        "Dead entry Store64 to non-escaping StructuralParameter must be removed by DSE"
    );

    // Negative twin 1: branch writes slot -> must NOT forward across join!
    let mut written_func = build_diamond(true, false);
    let mut cfg = None;
    assert!(
        !super::forward_local_slot_loads(&mut written_func, &mut cfg),
        "branch write to slot must prevent forwarding into multi-predecessor join"
    );

    // Negative twin 2: branch escapes slot address to a call -> must NOT forward across join!
    let mut escaped_func = build_diamond(false, true);
    let mut cfg = None;
    assert!(
        !super::forward_local_slot_loads(&mut escaped_func, &mut cfg),
        "escaping local-slot address in branch must prevent forwarding into multi-predecessor join"
    );

    // Negative twin 3: unrelated call in branch must block cross-call forwarding
    // into join (avoiding extending live ranges across caller-saved clobbers),
    // whereas a PrefetchRead in branch is not a call/barrier and still forwards.
    let mut call_in_branch = build_diamond(false, false);
    call_in_branch.blocks[1]
        .instructions
        .push(LOCAL.with_operands(
            13,
            SelectedInstructionKind::CallUnit {
                target: selected_instructions::SelectedCallTarget::Machine(
                    semantic_vocabulary::MachineId::new(3).unwrap(),
                ),
            },
            Vec::new(),
        ));
    let mut cfg = None;
    assert!(
        !super::forward_local_slot_loads(&mut call_in_branch, &mut cfg),
        "intervening call on branch path must block cross-call multi-pred forwarding"
    );

    let mut prefetch_in_branch = build_diamond(false, false);
    prefetch_in_branch.blocks[1]
        .instructions
        .push(LOCAL.with_operands(
            14,
            SelectedInstructionKind::RegisterAccess {
                operation: terminal_psi::RegisterOperation::PrefetchRead { streaming: false },
            },
            vec![op(0, 5, RegisterOperandAccess::Use)],
        ));
    let mut cfg = None;
    assert!(
        super::forward_local_slot_loads(&mut prefetch_in_branch, &mut cfg),
        "PrefetchRead on branch path is not a call/barrier and must still forward into join"
    );
}

#[test]
fn edge_transfer_forwards_edge_snapshot_load_and_elides_inlined_and_snapshot_stores() {
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedInstructionProvenance,
        SelectedInstructionProvenanceData, SelectedSuccessor, SelectedSuccessorRole,
    };
    use semantic_vocabulary::{BlockId, EdgeId};

    let psi_edge = EdgeId::new(7).unwrap();
    let snapshot_slot = LocalStorageSlotId::EdgeSnapshot {
        edge: psi_edge,
        binding_index: 0,
    };
    let inlined_slot = LocalStorageSlotId::Inlined {
        call_site: 4,
        slot_index: 0,
    };
    let edge_prov = || {
        SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
            edges: vec![psi_edge],
            ..Default::default()
        })
    };

    let mut store_inlined = LOCAL.with_operands(
        3,
        SelectedInstructionKind::Store64 {
            slot: FrameStorageSlotId::Local(inlined_slot).into(),
            byte_offset: 0,
        },
        vec![op(0, 0, RegisterOperandAccess::Use)],
    );
    store_inlined.provenance = edge_prov();

    let mut store_snapshot = LOCAL.with_operands(
        4,
        SelectedInstructionKind::Store {
            byte_offset: 0,
            byte_size: 8,
        },
        vec![
            op(0, 1, RegisterOperandAccess::Use),
            op(1, 0, RegisterOperandAccess::Use),
        ],
    );
    store_snapshot.provenance = edge_prov();

    let mut load_snapshot = LOCAL.load64(5, 0, 1, 2);
    load_snapshot.provenance = edge_prov();

    let b0_insts = vec![
        LOCAL.unsigned(0, 42, 0),
        LOCAL.local_address(1, snapshot_slot, 0, 1),
        store_inlined,
        store_snapshot,
        load_snapshot,
    ];
    let b1_insts = vec![LOCAL.wrap_add(6, 2, 0, 3)];
    let virtual_registers = vec![
        vreg(0, 0, u64_ty()),
        vreg(1, 1, u64_ty()),
        vreg(2, 5, u64_ty()),
        vreg(3, 6, u64_ty()),
    ];
    let mut func = make_view_function(b1_insts, virtual_registers, Vec::new(), 3);
    let ret_term = func.blocks[0].terminator.clone();
    let cont_insts = std::mem::take(&mut func.blocks[0].instructions);
    func.blocks[0].origin = SelectedBlockOrigin::EdgeTransfer {
        edge: psi_edge,
        target: BlockId::new(2).unwrap(),
    };
    func.blocks[0].instructions = b0_insts;
    func.blocks[0].terminator = SelectedTerminator::Jump {
        instruction: LOCAL.with_operands(90, SelectedInstructionKind::Jump, Vec::new()),
        successor: SelectedSuccessor {
            role: SelectedSuccessorRole::EdgeTransferContinuation,
            psi_edge: Some(psi_edge),
            block: SelectedBlockId(1),
            source_target: BlockId::new(2).unwrap(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        },
    };
    func.blocks.push(SelectedBlock {
        id: SelectedBlockId(1),
        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
        instructions: cont_insts,
        terminator: ret_term,
    });
    let contracts = std::sync::Arc::make_mut(&mut func.contracts);
    contracts
        .local_storage_slots
        .push(selected_instructions::SelectedLocalStorageSlot {
            id: snapshot_slot,
            byte_size: 8,
            alignment: 8,
            reason: selected_instructions::StackSlotReason::EdgeTransferScratch(psi_edge),
        });
    contracts
        .local_storage_slots
        .push(selected_instructions::SelectedLocalStorageSlot {
            id: inlined_slot,
            byte_size: 8,
            alignment: 8,
            reason: selected_instructions::StackSlotReason::NonRegisterAggregate(
                PlaceId::new(2).unwrap(),
            ),
        });

    cleanup(&mut func);

    assert!(
        !func.blocks[0]
            .instructions
            .iter()
            .any(|inst| matches!(inst.kind, SelectedInstructionKind::Load64 { .. })),
        "EdgeTransfer block must forward Load64 from EdgeSnapshot and transfer edge provenance"
    );
    assert!(
        !func.blocks[0].instructions.iter().any(|inst| matches!(
            inst.kind,
            SelectedInstructionKind::Store { .. } | SelectedInstructionKind::Store64 { .. }
        )),
        "DSE must elide dead EdgeSnapshot and Inlined stores inside EdgeTransfer block"
    );
    assert!(
        selected_instructions::terminator_instruction(&func.blocks[0].terminator)
            .provenance
            .edges_slice()
            .contains(&psi_edge),
        "Edge provenance from forwarded/elided EdgeTransfer instructions must survive on Jump"
    );
}

#[test]
fn edge_transfer_preserves_structural_observation_case_payload_load() {
    use selected_instructions::{
        SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedInstructionProvenance,
        SelectedInstructionProvenanceData, SelectedSuccessor, SelectedSuccessorRole,
    };
    use semantic_vocabulary::{BlockId, EdgeId};

    let psi_edge = EdgeId::new(11).unwrap();
    let choice_place = PlaceId::new(9).unwrap();
    let choice_slot = LocalStorageSlotId::Structural {
        operation: OperationId::new(3).unwrap(),
        place: choice_place,
    };
    let u13_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 13).unwrap());
    let edge_prov = || {
        SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
            edges: vec![psi_edge],
            ..Default::default()
        })
    };

    let store_payload = LOCAL.with_operands(
        2,
        SelectedInstructionKind::Store {
            byte_offset: 2,
            byte_size: 2,
        },
        vec![
            op(0, 1, RegisterOperandAccess::Use),
            op(1, 0, RegisterOperandAccess::Use),
        ],
    );
    let mut load_payload = LOCAL.with_operands(
        3,
        SelectedInstructionKind::Load16 { byte_offset: 2 },
        vec![
            op(0, 1, RegisterOperandAccess::Use),
            op(1, 2, RegisterOperandAccess::Def),
        ],
    );
    load_payload.provenance = edge_prov();

    let mut normalize_payload = LOCAL.with_operands(
        4,
        SelectedInstructionKind::case_payload_extension(
            semantic_vocabulary::ClosedScalarType::Integer(
                semantic_vocabulary::ClosedIntegerType::new(IntegerSign::Unsigned, 13).unwrap(),
            ),
        )
        .unwrap(),
        vec![
            op(0, 2, RegisterOperandAccess::Use),
            op(1, 3, RegisterOperandAccess::Def),
        ],
    );
    normalize_payload.provenance = edge_prov();

    let b0_insts = vec![
        LOCAL.unsigned(0, 112, 0),
        LOCAL.local_address(1, choice_slot, 0, 1),
        store_payload,
        load_payload,
        normalize_payload,
    ];
    let b1_insts = vec![LOCAL.wrap_add(5, 3, 0, 4)];
    let virtual_registers = vec![
        vreg(0, 0, u13_ty),
        vreg(1, 1, u64_ty()),
        VirtualRegister {
            id: VirtualRegisterId(2),
            scalar_type: u13_ty,
            class: gpr_class(),
            origin: VirtualRegisterOrigin::StructuralObservation {
                instruction: SelectedInstructionId(3),
                place: choice_place,
                byte_offset: 2,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        VirtualRegister {
            id: VirtualRegisterId(3),
            scalar_type: u13_ty,
            class: gpr_class(),
            origin: VirtualRegisterOrigin::AbiTransport {
                instruction: SelectedInstructionId(4),
                place: choice_place,
                byte_offset: 2,
            },
            definition_site: None,
            entry_fixed_view: None,
        },
        vreg(4, 5, u13_ty),
    ];
    let mut func = make_view_function(b1_insts, virtual_registers, Vec::new(), 4);
    let ret_term = func.blocks[0].terminator.clone();
    let cont_insts = std::mem::take(&mut func.blocks[0].instructions);
    func.blocks[0].origin = SelectedBlockOrigin::EdgeTransfer {
        edge: psi_edge,
        target: BlockId::new(2).unwrap(),
    };
    func.blocks[0].instructions = b0_insts;
    func.blocks[0].terminator = SelectedTerminator::Jump {
        instruction: LOCAL.with_operands(90, SelectedInstructionKind::Jump, Vec::new()),
        successor: SelectedSuccessor {
            role: SelectedSuccessorRole::EdgeTransferContinuation,
            psi_edge: Some(psi_edge),
            block: SelectedBlockId(1),
            source_target: BlockId::new(2).unwrap(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        },
    };
    func.blocks.push(SelectedBlock {
        id: SelectedBlockId(1),
        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
        instructions: cont_insts,
        terminator: ret_term,
    });
    let contracts = std::sync::Arc::make_mut(&mut func.contracts);
    contracts
        .local_storage_slots
        .push(selected_instructions::SelectedLocalStorageSlot {
            id: choice_slot,
            byte_size: 4,
            alignment: 2,
            reason: selected_instructions::StackSlotReason::NonRegisterAggregate(choice_place),
        });

    cleanup(&mut func);

    assert!(
        func.blocks[0]
            .instructions
            .iter()
            .any(|inst| inst.id == SelectedInstructionId(3)
                && matches!(
                    inst.kind,
                    SelectedInstructionKind::Load16 { byte_offset: 2 }
                )),
        "EdgeTransfer must preserve StructuralObservation Load16 for case-payload normalization"
    );
    let norm = func.blocks[0]
        .instructions
        .iter()
        .find(|inst| inst.id == SelectedInstructionId(4))
        .expect("case-payload normalization instruction must survive");
    assert_eq!(
        norm.operands[0].virtual_register,
        VirtualRegisterId(2),
        "normalization input must keep the StructuralObservation register"
    );
}

#[test]
fn edge_transfer_scalar_reference_forwards_into_continuation_and_non_bridge_fails_closed() {
    use abstract_operations::AbstractStructuralBinding;
    use selected_instructions::{
        SelectedAddressBase, SelectedBlock, SelectedBlockId, SelectedBlockOrigin,
        SelectedScalarReferenceSource, SelectedStructuralBinding, SelectedStructuralTransport,
        SelectedSuccessor, SelectedSuccessorRole,
    };
    use semantic_vocabulary::{BlockId, EdgeId};
    use terminal_psi::{StructuralAccess, StructuralArgument};

    let build_function = |origin: SelectedBlockOrigin, role: SelectedSuccessorRole| {
        let target_block = BlockId::new(2).unwrap();
        let psi_edge = EdgeId::new(1).unwrap();
        let parameter_place = PlaceId::new(2).unwrap();
        let argument_place = PlaceId::new(1).unwrap();
        let slot = LocalStorageSlotId::StructuralBlockParameter {
            block: target_block,
            place: parameter_place,
        };
        // Match `edge_transfers/scalar_references.rs`: the bridge materializes
        // the referent address into a snapshot register (`v1 = CopyI64(v0)`) and
        // writes `v1` into `destination`, while `v0` remains the edge-transported
        // `SelectedAddressBase::Register(v0)` metadata on the continuation jump.
        let bridge_instructions = vec![
            LOCAL.unsigned(0, 0x1234, 0),
            LOCAL.with_operands(
                1,
                SelectedInstructionKind::CopyI64,
                vec![
                    op(0, 0, RegisterOperandAccess::Use),
                    op(1, 1, RegisterOperandAccess::Def),
                ],
            ),
            LOCAL.with_operands(
                2,
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(slot).into(),
                    byte_offset: 0,
                },
                vec![op(0, 1, RegisterOperandAccess::Use)],
            ),
        ];
        let continuation_instructions = vec![
            LOCAL.local_address(3, slot, 0, 2),
            LOCAL.load64(4, 0, 2, 3),
            LOCAL.wrap_add(5, 3, 3, 4),
        ];
        let virtual_registers = vec![
            vreg(0, 0, u64_ty()),
            vreg(1, 1, u64_ty()),
            vreg(2, 3, u64_ty()),
            vreg(3, 4, u64_ty()),
            vreg(4, 5, u64_ty()),
        ];
        let mut function =
            make_view_function(continuation_instructions, virtual_registers, Vec::new(), 4);
        let return_terminator = function.blocks[0].terminator.clone();
        let target_instructions = std::mem::take(&mut function.blocks[0].instructions);
        function.blocks[0].origin = origin;
        function.blocks[0].instructions = bridge_instructions;
        function.blocks[0].terminator = SelectedTerminator::Jump {
            instruction: LOCAL.with_operands(90, SelectedInstructionKind::Jump, Vec::new()),
            successor: SelectedSuccessor {
                role,
                psi_edge: Some(psi_edge),
                block: SelectedBlockId(1),
                source_target: target_block,
                bindings: Vec::new(),
                structural_bindings: vec![SelectedStructuralBinding {
                    semantic: AbstractStructuralBinding {
                        parameter: parameter_place,
                        argument: StructuralArgument::whole(
                            argument_place,
                            StructuralAccess::MutableBorrow,
                        ),
                    },
                    transport: SelectedStructuralTransport::ScalarReference {
                        base: SelectedAddressBase::Register(VirtualRegisterId(0)),
                        byte_offset: 0,
                        source: SelectedScalarReferenceSource::Canonical { codec: 0x102 },
                        destination: slot,
                    },
                    source_indices: Vec::new(),
                }],
                structural_case: None,
                work: Vec::new(),
            },
        };
        function.blocks.push(SelectedBlock {
            id: SelectedBlockId(1),
            origin: SelectedBlockOrigin::Source(target_block),
            instructions: target_instructions,
            terminator: return_terminator,
        });
        std::sync::Arc::make_mut(&mut function.contracts)
            .local_storage_slots
            .push(selected_instructions::SelectedLocalStorageSlot {
                id: slot,
                byte_size: 16,
                alignment: 8,
                reason: selected_instructions::StackSlotReason::for_test_slot(slot),
            });
        function
    };

    // Positive: an `EdgeTransfer` bridge has already executed `Store64(slot, 0, v1)`
    // before its `EdgeTransferContinuation` jump, so the single-predecessor target
    // block forwards `Load64(FrameAddress(slot, 0))` directly to `v1`.
    let mut bridge = build_function(
        SelectedBlockOrigin::EdgeTransfer {
            edge: EdgeId::new(1).unwrap(),
            target: BlockId::new(2).unwrap(),
        },
        SelectedSuccessorRole::EdgeTransferContinuation,
    );
    let mut bridge_cfg = None;
    assert!(
        super::forward_local_slot_loads(&mut bridge, &mut bridge_cfg),
        "EdgeTransfer bridge must forward materialized ScalarReference store into its continuation"
    );
    assert!(
        !bridge.blocks[1]
            .instructions
            .iter()
            .any(|instruction| matches!(instruction.kind, SelectedInstructionKind::Load64 { .. })),
        "forwarded ScalarReference Load64 must be eliminated"
    );
    let bridge_consumer = bridge.blocks[1]
        .instructions
        .iter()
        .find(|instruction| instruction.kind == SelectedInstructionKind::WrappingAddI64)
        .expect("consumer instruction must remain");
    assert_eq!(
        bridge_consumer.operands[0].virtual_register,
        VirtualRegisterId(1)
    );
    assert_eq!(
        bridge_consumer.operands[1].virtual_register,
        VirtualRegisterId(1)
    );

    // Negative: a non-bridge block carrying an unmaterialized structural binding
    // must fail closed and drop cached stores to `destination`.
    let mut non_bridge = build_function(
        SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
        SelectedSuccessorRole::Semantic,
    );
    let mut non_bridge_cfg = None;
    assert!(
        !super::forward_local_slot_loads(&mut non_bridge, &mut non_bridge_cfg),
        "non-bridge structural binding must not forward prior stores across the edge"
    );
    assert!(
        non_bridge.blocks[1]
            .instructions
            .iter()
            .any(|instruction| matches!(instruction.kind, SelectedInstructionKind::Load64 { .. })),
        "non-bridge continuation Load64 must remain intact"
    );
}
