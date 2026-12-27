// Unit tests for big-endian byte-store fusion, checking provenance retention,
// indexed-store folding, and refusal on noncontiguous or re-defined byte lanes.

use super::super::byte_store_fusion::fuse;
use super::*;
use SelectedInstructionKind as Kind;
use optimization_core::AcceptedObligationFactIdentity;
use selected_instructions::{SelectedMemoryAccess, SelectedMemoryAccessOrigin};
use semantic_vocabulary::{ObligationId, OperationId, PlaceId};

fn big_endian_stores(
    environment: &ValidatedTargetRegisterEnvironment,
    byte_count: u8,
) -> SelectedFunction {
    let keys = environment.selected_keys();
    let class = environment
        .constraint(keys.extend_integer_word)
        .unwrap()
        .operands[0]
        .class;
    let instruction = |id, kind, constraint, registers: [VirtualRegisterId; 2]| {
        let row = environment.constraint(constraint).unwrap();
        SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint,
            operands: (cleanup::make_operands(row, &registers)).into(),
            implicit_uses: (row.implicit_uses.as_slice()).into(),
            implicit_defs: (row.implicit_defs.as_slice()).into(),
            clobbers: (row.clobbers.as_slice()).into(),
            provenance: Default::default(),
        }
    };
    let base = VirtualRegisterId(0);
    let word = VirtualRegisterId(1);
    let mut function = base_function(
        vec![],
        vec![],
        vec![],
        SelectedInstructionId(2 * u32::from(byte_count)),
        keys.return_unit,
    );
    for (register, bits) in [(base, 64), (word, u16::from(byte_count) * 8)] {
        function.virtual_registers.push(VirtualRegister {
            id: register,
            class,
            scalar_type: ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, bits).unwrap(),
            ),
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(u64::from(register.0) + 1).unwrap(),
                parameter_index: register.0 as usize,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
    }
    for lane in 0..byte_count {
        let byte = VirtualRegisterId(u32::from(lane) + 2);
        let extract = instruction(
            2 * u32::from(lane),
            Kind::ExtractBitsU64 {
                shift: (byte_count - lane - 1) * 8,
                width: 8,
            },
            keys.extend_integer_word,
            [word, byte],
        );
        function
            .virtual_registers
            .push(make_vreg(byte, class, extract.id, 1));
        let mut store = instruction(
            extract.id.0 + 1,
            Kind::Store {
                byte_offset: u32::from(lane),
                byte_size: 1,
            },
            keys.store.unwrap(),
            [base, byte],
        );
        let operation = OperationId::new(u64::from(lane) + 1).unwrap();
        let mut ops = function.provenance.operations.to_vec();
        ops.push(operation);
        function.provenance.operations = ops.into();
        store.provenance.operations.push(operation);
        function.memory_accesses.push(SelectedMemoryAccess {
            instruction: store.id,
            origin: SelectedMemoryAccessOrigin::Operation(operation),
            place: PlaceId::new(1).unwrap(),
            byte_offset: 0,
            byte_count: 1,
            role: SelectedMemoryAccessRole::WriteByteSequence {
                index: ValueId::new(u64::from(lane) + 10).unwrap(),
                value: ValueId::new(u64::from(lane) + 20).unwrap(),
                length: ValueId::new(3).unwrap(),
                obligation: ObligationId::new(u64::from(lane) + 1).unwrap(),
                accepted_fact: AcceptedObligationFactIdentity::from_bytes([lane + 1; 32]),
            },
        });
        function.blocks[0].instructions.extend([extract, store]);
    }
    function
}

#[test]
fn reversed_word_store_retains_each_byte_write_and_its_evidence() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = environment.selected_keys();
    for (byte_size, reverse) in [(4, Kind::SwapBytesU32), (8, Kind::SwapBytesU64)] {
        let mut function = big_endian_stores(&environment, byte_size);
        let mut expected = function.memory_accesses.clone();
        assert!(fuse(&mut function, &environment, &keys));
        let instructions = &function.blocks[0].instructions;
        let mut swaps = instructions
            .iter()
            .filter(|instruction| instruction.kind == reverse);
        let swap = swaps.next().unwrap();
        assert!(swaps.next().is_none());
        let mut stores = instructions
            .iter()
            .filter(|instruction| matches!(instruction.kind, Kind::Store { .. }));
        let store = stores.next().unwrap();
        assert!(stores.next().is_none());
        assert_eq!(
            store.kind,
            Kind::Store {
                byte_offset: 0,
                byte_size
            }
        );
        assert_eq!(swap.operands[0].virtual_register, VirtualRegisterId(1));
        assert_eq!(store.operands[0].virtual_register, VirtualRegisterId(0));
        assert_eq!(
            store.operands[1].virtual_register,
            swap.operands[1].virtual_register
        );
        for access in &mut expected {
            access.instruction = store.id;
        }
        assert_eq!(function.memory_accesses, expected);
        assert_eq!(store.provenance.operations.len(), usize::from(byte_size));
        for operation in function.provenance.operations.iter() {
            assert!(store.provenance.operations.contains(operation));
        }
    }
}

#[test]
fn refuses_noncontiguous_mixed_or_unproved_bytes_without_mutation() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = environment.selected_keys();
    let original = big_endian_stores(&environment, 4);
    let mut shuffled = original.clone();
    shuffled.blocks[0].instructions[2].kind = Kind::ExtractBitsU64 { shift: 8, width: 8 };
    shuffled.blocks[0].instructions[4].kind = Kind::ExtractBitsU64 {
        shift: 16,
        width: 8,
    };
    let mut mixed = original.clone();
    mixed.blocks[0].instructions[2].operands[0].virtual_register = VirtualRegisterId(0);
    let mut gap = original.clone();
    gap.blocks[0].instructions[7].kind = Kind::Store {
        byte_offset: 4,
        byte_size: 1,
    };
    let mut overlapping = original.clone();
    overlapping.blocks[0].instructions[5].kind = Kind::Store {
        byte_offset: 1,
        byte_size: 1,
    };
    let mut missing = original.clone();
    missing.memory_accesses.remove(1);
    let mut different_place = original.clone();
    different_place.memory_accesses[2].place = PlaceId::new(2).unwrap();
    let mut detached = original;
    detached.blocks[0].instructions[5]
        .provenance
        .operations
        .clear();
    for mut function in [
        shuffled,
        mixed,
        gap,
        overlapping,
        missing,
        different_place,
        detached,
    ] {
        let before = function.clone();
        assert!(!fuse(&mut function, &environment, &keys));
        assert_eq!(function, before);
    }
}

#[test]
fn rejects_redefinition_between_hoisted_extracts_and_stores() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let mut function = big_endian_stores(&environment, 4);
    let rows = &mut function.blocks[0].instructions;
    rows.sort_by_key(|row| matches!(row.kind, Kind::Store { .. }));
    let mut redefine = rows[0].clone();
    redefine.id = SelectedInstructionId(9);
    redefine.operands[0].virtual_register = VirtualRegisterId(0);
    redefine.operands[1].virtual_register = VirtualRegisterId(1);
    rows.insert(4, redefine);
    let before = function.clone();
    assert!(!fuse(
        &mut function,
        &environment,
        &environment.selected_keys()
    ));
    assert_eq!(function, before);
}

#[test]
fn fuses_indexed_first_byte_and_folded_siblings() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = environment.selected_keys();
    let mut function = big_endian_stores(&environment, 8);
    // The last lane has no shift, so truncation can survive as a zero extension.
    function.blocks[0].instructions[14].kind = Kind::ZeroExtendU8;
    let base = VirtualRegisterId(0);
    let index = VirtualRegisterId(10);
    let address = VirtualRegisterId(11);
    let mut position = function.virtual_registers[0].clone();
    position.id = index;
    position.origin = VirtualRegisterOrigin::EntryParameter {
        source_value: ValueId::new(3).unwrap(),
        parameter_index: 2,
    };
    let sum_id = SelectedInstructionId(17);
    let sum = environment.constraint(keys.add_i64).unwrap();
    function.virtual_registers.push(position);
    function
        .virtual_registers
        .push(make_vreg(address, sum.operands[2].class, sum_id, 2));
    let rows = &mut function.blocks[0].instructions;
    let first = &mut rows[1];
    first.kind = Kind::StoreIndexed {
        scale: 1,
        byte_size: 1,
        byte_offset: 0,
    };
    first.constraint = keys.store_indexed.unwrap();
    first.operands = cleanup::make_operands(
        environment.constraint(first.constraint).unwrap(),
        &[base, index, VirtualRegisterId(2)],
    )
    .into();
    for store in rows.iter_mut().skip(3).step_by(2) {
        store.operands[0].virtual_register = address;
    }
    rows.insert(
        1,
        SelectedInstruction {
            id: sum_id,
            kind: Kind::WrappingAddI64,
            constraint: keys.add_i64,
            operands: (cleanup::make_operands(sum, &[base, index, address])).into(),
            implicit_uses: (sum.implicit_uses.as_slice()).into(),
            implicit_defs: (sum.implicit_defs.as_slice()).into(),
            clobbers: (sum.clobbers.as_slice()).into(),
            provenance: Default::default(),
        },
    );
    let mut wrong_base = function.clone();
    wrong_base.blocks[0].instructions[1].operands[0].virtual_register = index;
    // The low four bytes are still a complete word at the second address.
    // They can fuse independently, but the indexed first byte must survive.
    assert!(fuse(&mut wrong_base, &environment, &keys));
    assert!(
        wrong_base.blocks[0]
            .instructions
            .iter()
            .any(|row| matches!(row.kind, Kind::StoreIndexed { byte_size: 1, .. }))
    );
    assert!(matches!(
        wrong_base.blocks[0].instructions.last().unwrap().kind,
        Kind::Store {
            byte_size: 4,
            byte_offset: 4
        }
    ));
    assert!(fuse(&mut function, &environment, &keys));
    let store = function.blocks[0].instructions.last().unwrap();
    assert_eq!(
        store.kind,
        Kind::StoreIndexed {
            scale: 1,
            byte_size: 8,
            byte_offset: 0
        }
    );
    assert_eq!(store.operands[0].virtual_register, base);
    assert_eq!(store.operands[1].virtual_register, index);
}

#[test]
fn preserves_inline_site_and_dynamic_backing_bounds() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = environment.selected_keys();
    let mut function = big_endian_stores(&environment, 4);
    let call = OperationId::new(7).unwrap();
    let machine = MachineId::new(2).unwrap();
    for row in &mut function.blocks[0].instructions {
        row.provenance.operations = vec![call];
        row.provenance.set_inlined_machine(machine);
    }
    for access in &mut function.memory_accesses {
        let SelectedMemoryAccessRole::WriteByteSequence {
            length,
            obligation,
            accepted_fact,
            ..
        } = access.role
        else {
            panic!("fixture must start with one byte access per write");
        };
        access.origin = SelectedMemoryAccessOrigin::Operation(call);
        access.byte_count = 0;
        access.role = SelectedMemoryAccessRole::WriteByteSpan {
            length,
            obligation,
            accepted_fact,
        };
    }
    if let SelectedMemoryAccessRole::WriteByteSpan { length, .. } =
        &mut function.memory_accesses[2].role
    {
        *length = ValueId::new(4).unwrap();
    }
    let mut duplicate = function.clone();
    duplicate
        .memory_accesses
        .push(function.memory_accesses[2].clone());
    assert!(!fuse(&mut duplicate, &environment, &keys));
    let mut different_owner = function.clone();
    different_owner.blocks[0].instructions[3]
        .provenance
        .set_inlined_machine(MachineId::new(3).unwrap());
    assert!(!fuse(&mut different_owner, &environment, &keys));
    let mut expected = function.memory_accesses.clone();
    assert!(fuse(&mut function, &environment, &keys));
    let store = function.blocks[0].instructions.last().unwrap();
    assert_eq!(store.provenance.inlined_machine(), Some(machine));
    for access in &mut expected {
        access.instruction = store.id;
    }
    assert_eq!(function.memory_accesses, expected);
}

#[test]
fn repeated_descriptor_loads_must_come_from_the_same_untouched_slot() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = environment.selected_keys();
    let mut function = big_endian_stores(&environment, 4);
    let descriptor = |place| Kind::Load64Frame {
        slot: FrameStorageSlotId::Local(LocalStorageSlotId::StructuralBlockParameter {
            block: BlockId::new(1).unwrap(),
            place: PlaceId::new(place).unwrap(),
        }),
        byte_offset: 0,
    };
    let position = VirtualRegisterId(0);
    let instructions = std::mem::take(&mut function.blocks[0].instructions);
    let mut output = Vec::new();
    let mut next_id = 9;
    let mut define = |constraint, kind, inputs: &[VirtualRegisterId]| {
        let row = environment.constraint(constraint).unwrap();
        let result = VirtualRegisterId(function.virtual_registers.len().try_into().unwrap());
        let id = SelectedInstructionId(next_id);
        next_id += 1;
        function.virtual_registers.push(make_vreg(
            result,
            row.operands[inputs.len()].class,
            id,
            inputs.len().try_into().unwrap(),
        ));
        let mut registers = inputs.to_vec();
        registers.push(result);
        (
            result,
            SelectedInstruction {
                id,
                kind,
                constraint,
                operands: (cleanup::make_operands(row, &registers)).into(),
                implicit_uses: (row.implicit_uses.as_slice()).into(),
                implicit_defs: (row.implicit_defs.as_slice()).into(),
                clobbers: (row.clobbers.as_slice()).into(),
                provenance: Default::default(),
            },
        )
    };
    for (lane, pair) in instructions.as_chunks::<2>().0.iter().enumerate() {
        let index = if lane == 0 {
            position
        } else {
            let (index, addition) = define(
                keys.add_i64_immediate,
                Kind::WrappingAddI64Immediate {
                    offset: lane.try_into().unwrap(),
                },
                &[position],
            );
            output.push(addition);
            index
        };
        output.push(pair[0].clone());
        let (pointer, load) = define(keys.load64_frame.unwrap(), descriptor(2), &[]);
        output.push(load);
        let mut store = pair[1].clone();
        let byte = store.operands[1].virtual_register;
        store.kind = Kind::StoreIndexed {
            byte_size: 1,
            scale: 1,
            byte_offset: 0,
        };
        store.constraint = keys.store_indexed.unwrap();
        store.operands = cleanup::make_operands(
            environment.constraint(store.constraint).unwrap(),
            &[pointer, index, byte],
        )
        .into();
        output.push(store);
    }
    function.blocks[0].instructions = output;
    let mut changed = function.clone();
    changed.blocks[0].instructions[5].kind = descriptor(3);
    assert!(!fuse(&mut changed, &environment, &keys));
    let mut stale = function.clone();
    let rows = &mut stale.blocks[0].instructions;
    let old_load = rows.remove(5);
    rows.insert(0, old_load);
    assert!(!fuse(&mut stale, &environment, &keys));
    assert!(fuse(&mut function, &environment, &keys));
    assert!(matches!(
        function.blocks[0].instructions.last().unwrap().kind,
        Kind::StoreIndexed {
            byte_size: 4,
            scale: 1,
            byte_offset: 0
        }
    ));
}

#[test]
fn guards_sparse_vreg_ids_intervening_obligations_and_unclaimed_work() {
    let environment =
        register_environment::baseline_target_register_environment(NativeTarget::macos_arm64())
            .unwrap();
    let keys = environment.selected_keys();
    let original = big_endian_stores(&environment, 4);

    // Negative twin 1: intervening ExtractBitsU64 carrying inlined_obligations must block fusion.
    {
        let mut with_inlined_obl = original.clone();
        with_inlined_obl.blocks[0].instructions[2]
            .provenance
            .push_inlined_obligation(MachineId::new(2).unwrap(), ObligationId::new(1).unwrap());
        let before = with_inlined_obl.clone();
        assert!(!fuse(&mut with_inlined_obl, &environment, &keys));
        assert_eq!(with_inlined_obl, before);
    }

    // Negative twin 2: byte store with unclaimed work settlement site must block fusion.
    {
        let mut with_unclaimed_work = original.clone();
        with_unclaimed_work.blocks[0].instructions[1]
            .provenance
            .work
            .push(operation_evidence::provenance::WorkSettlement {
                site: operation_evidence::provenance::PsiProvenance::Operation(
                    OperationId::new(99).unwrap(),
                ),
                units: 1,
            });
        let before = with_unclaimed_work.clone();
        assert!(!fuse(&mut with_unclaimed_work, &environment, &keys));
        assert_eq!(with_unclaimed_work, before);
    }

    // Positive twin: sparse virtual_registers with an existing ID equal to len() must allocate
    // a strictly fresh SwapBytes result vreg without colliding.
    {
        let mut sparse = original;
        let colliding_id = VirtualRegisterId(sparse.virtual_registers.len() as u32);
        let mut extra = sparse.virtual_registers[0].clone();
        extra.id = colliding_id;
        extra.origin = VirtualRegisterOrigin::EntryParameter {
            source_value: ValueId::new(99).unwrap(),
            parameter_index: 9,
        };
        sparse.virtual_registers.push(extra);
        let mut existing_ids: Vec<u32> = sparse.virtual_registers.iter().map(|v| v.id.0).collect();
        existing_ids.sort_unstable();
        assert!(fuse(&mut sparse, &environment, &keys));
        let swap = sparse.blocks[0]
            .instructions
            .iter()
            .find(|inst| inst.kind == Kind::SwapBytesU32)
            .expect("expected fused SwapBytesU32");
        let new_vreg = swap.operands[1].virtual_register;
        assert!(
            existing_ids.binary_search(&new_vreg.0).is_err(),
            "allocated SwapBytes result vreg {:?} must not collide with sparse existing vreg IDs",
            new_vreg
        );
    }
}
