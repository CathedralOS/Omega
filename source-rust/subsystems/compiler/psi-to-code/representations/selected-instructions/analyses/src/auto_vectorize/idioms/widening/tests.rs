// Unit tests for NEON widening load/multiply/accumulate selection, truncation preservation, and disjoint pointer provenance.

use crate::auto_vectorize::tests::{TestLoopKind, build_loop_fixture};
use crate::auto_vectorize::*;
use selected_instructions::{
    SelectedInstructionKind as Kind, SelectedInvariantScratch, SelectedValueTransport,
    verify_selected_function_invariants_with_scratch,
};
use target::NativeTarget;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kernel {
    Copy,
    Add,
    Multiply,
    Accumulate,
}

struct Fixture {
    function: SelectedFunction,
    constraints: SelectedConstraintKeys,
    catalog: PreparedRegisterConstraintCatalog,
}

impl Fixture {
    fn select(&mut self, neon: bool) {
        let structural = self.function.structural.clone();
        vectorize_scalar_loops_with_policy(
            &mut self.function,
            structural.as_ref(),
            true,
            true,
            neon,
            &self.constraints,
            &self.catalog,
        )
        .unwrap();
    }

    fn assert_scalar(mut self, neon: bool) {
        let original = self.function.clone();
        self.select(neon);
        assert_eq!(self.function, original);
    }
}

// Keep the ordinary fixture's parameters, runtime bound and control flow.
// Replace its same-width expression with the scaled loads and arithmetic
// seen after instruction selection for `output[lane] += left[lane] * right[lane]`.
fn fixture(input_bytes: u8, output_bytes: u8, kernel: Kernel) -> Fixture {
    let (mut function, _, constraints, catalog) =
        build_loop_fixture(NativeTarget::macos_arm64(), TestLoopKind::I32Mul);
    let keys = &constraints;
    let destination = VirtualRegisterId(0);
    let index = VirtualRegisterId(4);
    let class = function.virtual_registers[4].class;
    let scalar = function.virtual_registers[4].scalar_type;
    let provenance = function.blocks[0].instructions[0].provenance.clone();
    function.virtual_registers.truncate(5);
    function.memory_accesses.clear();
    let mut instructions = Vec::new();
    let mut next_id = 100;
    let mut emit = |kind, key, inputs: &[VirtualRegisterId]| {
        let instruction = alloc_inst(&mut next_id);
        let mut operands = inputs.to_vec();
        if !matches!(kind, Kind::StoreIndexed { .. }) {
            let slot = inputs.len() as u16;
            operands.push(push_vreg(&mut function, class, scalar, instruction, slot).unwrap());
        }
        if let Kind::LoadIndexed { byte_size, .. } | Kind::StoreIndexed { byte_size, .. } = kind {
            let VirtualRegisterOrigin::StructuralParameter { place, .. } =
                function.virtual_registers[inputs[0].0 as usize].origin
            else {
                unreachable!()
            };
            function.memory_accesses.push(SelectedMemoryAccess {
                instruction,
                origin: SelectedMemoryAccessOrigin::Operation(provenance.operations_slice()[0]),
                place,
                byte_offset: 0,
                byte_count: byte_size.into(),
                role: if matches!(kind, Kind::LoadIndexed { .. }) {
                    SelectedMemoryAccessRole::ReadPlace
                } else {
                    SelectedMemoryAccessRole::WritePlace
                },
            });
        }
        let origin = provenance.clone();
        instructions.push(build_inst(instruction, kind, key, &operands, &catalog, origin).unwrap());
        *operands.last().unwrap()
    };
    let load = |byte_size, signed| Kind::LoadIndexed {
        byte_size,
        signed,
        scale: byte_size,
        byte_offset: 0,
    };
    let source_load = load(input_bytes, input_bytes == 2);
    let indexed = keys.load_indexed.unwrap();
    let left = emit(source_load, indexed, &[VirtualRegisterId(1), index]);
    let mut result = left;
    if kernel != Kernel::Copy {
        let right = emit(source_load, indexed, &[VirtualRegisterId(2), index]);
        result = if kernel == Kernel::Add {
            emit(Kind::WrappingAddI64, keys.add_i64, &[left, right])
        } else {
            emit(Kind::WrappingMultiplyI64, keys.multiply_i64, &[left, right])
        };
    }
    if kernel == Kernel::Accumulate {
        let extension = if output_bytes == 4 {
            Kind::SignExtendI32
        } else {
            Kind::ZeroExtendU16
        };
        let product = emit(extension, keys.extend_integer_word, &[result]);
        let previous = emit(
            load(output_bytes, output_bytes == 4),
            indexed,
            &[destination, index],
        );
        result = emit(Kind::WrappingAddI64, keys.add_i64, &[product, previous]);
    }
    emit(
        Kind::StoreIndexed {
            byte_offset: 0,
            byte_size: output_bytes,
            scale: output_bytes,
        },
        keys.store_indexed.unwrap(),
        &[destination, index, result],
    );
    let next = emit(
        Kind::WrappingAddI64Immediate { offset: 1 },
        keys.add_i64_immediate,
        &[index],
    );
    function.blocks[1].instructions = instructions;
    let SelectedTerminator::Jump { successor, .. } = &mut function.blocks[1].terminator else {
        unreachable!()
    };
    successor.bindings[0].transport = SelectedValueTransport::Registers {
        parameter: index,
        argument: next,
    };
    Fixture {
        function,
        constraints,
        catalog,
    }
}

#[test]
fn only_write_only_widening_products_may_repeat_a_group() {
    for (source_bytes, destination_bytes, kernel, expected) in [
        (2, 4, Kernel::Multiply, Kind::PackedWidenMulI16x4ToI32x4Reg),
        (
            2,
            4,
            Kernel::Accumulate,
            Kind::PackedWidenMulAddI16x4ToI32x4Reg,
        ),
        (1, 2, Kernel::Multiply, Kind::PackedWidenMulU8x8ToU16x8Reg),
        (
            1,
            2,
            Kernel::Accumulate,
            Kind::PackedWidenMulAddU8x8ToU16x8Reg,
        ),
    ] {
        let mut sample = fixture(source_bytes, destination_bytes, kernel);
        let scalar_body = sample.function.blocks[1].clone();
        sample.select(true);
        let function = &sample.function;
        verify_selected_function_invariants_with_scratch(
            function,
            &mut SelectedInvariantScratch::new(),
        )
        .unwrap();
        assert_eq!(function.blocks[1], scalar_body);
        // The same-width destination read distinguishes the two kernels.
        // Only a pure product may reset the induction variable to end - W.
        let rewinds: Vec<_> = function
            .instructions()
            .filter_map(|instruction| {
                if let Kind::WrappingSubtractI64Immediate { immediate } = instruction.kind
                    && let IntegerValue::Unsigned(width) = immediate.into_integer_value()
                    && instruction.vreg_defs().eq([VirtualRegisterId(4)])
                {
                    Some(width)
                } else {
                    None
                }
            })
            .collect();
        if kernel == Kernel::Accumulate {
            assert!(rewinds.is_empty());
        } else {
            let lanes = 16 / u128::from(destination_bytes);
            assert_eq!(rewinds, [lanes, 4 * lanes]);
        }
        assert!(
            function
                .instructions()
                .any(|instruction| instruction.kind == expected)
        );
        let transfer = |kind| {
            function
                .instructions()
                .filter(move |instruction| instruction.kind == kind)
        };
        let store = transfer(Kind::PackedStore128Indexed {
            byte_offset: 0,
            scale: 16,
        })
        .next()
        .unwrap();
        let index = store.operands[1].virtual_register;
        let check_access = |instruction: &SelectedInstruction, bytes| {
            assert_eq!(instruction.operands[1].virtual_register, index);
            let access = function
                .memory_accesses
                .iter()
                .find(|access| access.instruction == instruction.id)
                .unwrap();
            assert_eq!(access.byte_count, bytes);
            access.place.get()
        };
        assert_eq!(check_access(store, 16), 1);
        let mut inputs: Vec<_> = transfer(Kind::PackedLoad64ZeroExtendIndexed {
            byte_offset: 0,
            scale: 8,
        })
        .map(|load| check_access(load, 8))
        .collect();
        inputs.sort_unstable();
        assert_eq!(inputs, [2, 3]);
        let accumulator = transfer(Kind::PackedLoad128Indexed {
            byte_offset: 0,
            scale: 16,
        })
        .next();
        assert_eq!(
            accumulator.map(|load| check_access(load, 16)),
            (kernel == Kernel::Accumulate).then_some(1)
        );
        let shift = if destination_bytes == 4 { 2 } else { 3 };
        assert!(function.instructions().any(|instruction| instruction.kind
            == Kind::AddShiftedLeftI64 { shift }
            && instruction.operands[1].virtual_register == index
            && instruction.operands[2].virtual_register == VirtualRegisterId(4)));
    }
}

#[test]
fn byte_to_word_widens_four_unsigned_bytes_before_extending_halfwords() {
    let mut sample = fixture(1, 4, Kernel::Copy);
    sample.select(true);
    let mut chain = sample
        .function
        .instructions()
        .skip_while(|instruction| instruction.kind != Kind::PackedLoad32ZeroExtendIndexed);
    let load = chain.next().expect("a four-byte indexed load");
    assert!(
        sample
            .function
            .memory_accesses
            .iter()
            .any(|access| access.instruction == load.id && access.byte_count == 4)
    );
    let mut value = load.operands[2].virtual_register;
    for kind in [
        Kind::PackedWidenU8x8ToI16x8Reg,
        Kind::PackedWidenI16x4ToI32x4Reg,
    ] {
        let operation = chain.next().unwrap();
        assert_eq!(operation.kind, kind);
        assert_eq!(operation.operands[0].virtual_register, value);
        value = operation.operands[1].virtual_register;
    }
    let store = chain.next().unwrap();
    assert_eq!(
        store.kind,
        Kind::PackedStore128Indexed {
            byte_offset: 0,
            scale: 16
        }
    );
    assert_eq!(
        store.operands[1].virtual_register,
        load.operands[1].virtual_register
    );
    assert_eq!(store.operands[2].virtual_register, value);
}

#[test]
fn widening_needs_exact_extensions_disjoint_narrow_sources_and_indexed_neon() {
    for (input_bytes, output_bytes) in [(1, 2), (2, 4)] {
        let make = || fixture(input_bytes, output_bytes, Kernel::Add);
        let mut positive = make();
        positive.select(true);
        let add = if output_bytes == 4 {
            Kind::PackedAddU32x4Reg
        } else {
            Kind::PackedAddI16x8Reg
        };
        assert!(
            positive
                .function
                .instructions()
                .any(|instruction| instruction.kind == add)
        );
        make().assert_scalar(false);
        let mut missing = make();
        missing.constraints.packed_load64_zero_extend_indexed = None;
        missing.assert_scalar(true);
        let mut alias = make();
        alias.function.blocks[1].instructions[0].operands[0].virtual_register =
            VirtualRegisterId(0);
        alias.function.memory_accesses[0].place = PlaceId::new(1).unwrap();
        alias.assert_scalar(true);
        let mut wrong_sign = make();
        let Kind::LoadIndexed { signed, .. } =
            &mut wrong_sign.function.blocks[1].instructions[0].kind
        else {
            unreachable!()
        };
        *signed = !*signed;
        wrong_sign.assert_scalar(true);
        let mut wrong_stride = make();
        let Kind::LoadIndexed { scale, .. } =
            &mut wrong_stride.function.blocks[1].instructions[0].kind
        else {
            unreachable!()
        };
        *scale = output_bytes;
        wrong_stride.assert_scalar(true);
    }
}

#[test]
fn an_exit_edge_that_consumes_the_last_scalar_load_needs_the_scalar_loop() {
    let mut sample = fixture(1, 4, Kernel::Copy);
    let body = &sample.function.blocks[1];
    let SelectedTerminator::Jump { successor, .. } = &body.terminator else {
        unreachable!()
    };
    let mut last_sample = successor.bindings[0].clone();
    last_sample.transport = SelectedValueTransport::Registers {
        argument: body.instructions[0].operands[2].virtual_register,
        parameter: VirtualRegisterId(3),
    };
    let SelectedTerminator::ConditionalBranchU64LessThan { when_not_less, .. } =
        &mut sample.function.blocks[0].terminator
    else {
        unreachable!()
    };
    when_not_less.bindings.push(last_sample);
    sample.assert_scalar(true);
}

#[test]
fn wrapping_the_product_before_widening_must_preserve_truncation() {
    for (input_bytes, extension) in [(1, Kind::ZeroExtendU8), (2, Kind::SignExtendI16)] {
        let mut sample = fixture(input_bytes, 4, Kernel::Accumulate);
        // (left *% right) as i32 cannot use the full-width product.
        let normalize = &mut sample.function.blocks[1].instructions[3];
        assert_eq!(normalize.kind, Kind::SignExtendI32);
        normalize.kind = extension;
        sample.assert_scalar(true);
    }
}

#[test]
fn promoted_widening_proves_disjointness_from_the_callers_pointer_origins() {
    let Fixture {
        mut function,
        constraints,
        catalog,
    } = fixture(1, 4, Kernel::Copy);
    let structural = function.structural.clone();
    let mut entry = function.blocks[1].clone();
    entry.id = SelectedBlockId(3);
    let SelectedTerminator::Jump {
        instruction,
        successor,
    } = &mut entry.terminator
    else {
        unreachable!()
    };
    instruction.id = SelectedInstructionId(200);
    successor.bindings.clear();
    let source = VirtualRegisterId(1);
    let destination = VirtualRegisterId(0);
    let copy = SelectedInstructionId(201);
    let register = function.virtual_registers[1].clone();
    let alias = push_vreg(&mut function, register.class, register.scalar_type, copy, 1).unwrap();
    entry.instructions = vec![
        build_inst(
            copy,
            Kind::CopyI64,
            constraints.copy_i64,
            &[source, alias],
            &catalog,
            function.blocks[0].instructions[0].provenance.clone(),
        )
        .unwrap(),
    ];
    function.entry_block = entry.id;
    function.blocks.push(entry);
    function.blocks[1].instructions[0].operands[0].virtual_register = alias;
    // This callee place happens to be another parameter of the caller.
    // Both loops carry it. Only the definition of the copied pointer differs.
    function.memory_accesses[0].place = PlaceId::new(3).unwrap();
    function.memory_accesses[1].place = PlaceId::new(3).unwrap();
    let promote = |candidate: &mut SelectedFunction| {
        vectorize_scalar_loops(
            candidate,
            structural.as_ref(),
            LoopPass::PromotedConversions { isa: LoopIsa::Neon },
            NativeTarget::macos_arm64(),
            &constraints,
            &catalog,
        )
        .unwrap();
    };
    let mut disjoint = function.clone();
    promote(&mut disjoint);
    let load = disjoint
        .instructions()
        .find(|instruction| instruction.kind == Kind::PackedLoad32ZeroExtendIndexed)
        .expect("the copied source is a distinct structural parameter");
    assert!(disjoint.memory_accesses.iter().any(|access|
        access.instruction == load.id && access.place == PlaceId::new(2).unwrap()));

    let store = disjoint
        .instructions()
        .find(|instruction| matches!(instruction.kind, Kind::PackedStore128Indexed { .. }))
        .unwrap();
    assert!(
        disjoint.memory_accesses.iter().any(
            |access| access.instruction == store.id && access.place == PlaceId::new(1).unwrap()
        )
    );

    function.blocks[3].instructions[0].operands[0].virtual_register = destination;
    let original = function.clone();
    promote(&mut function);
    assert_eq!(function, original);
}

#[test]
fn a_shared_input_address_is_biased_by_each_access_width() {
    // Read the same disjoint buffer as bytes and as signed halfwords.
    // A nonzero start needs two different addresses before the group loop.
    let mut sample = fixture(1, 4, Kernel::Add);
    let second = &mut sample.function.blocks[1].instructions[1];
    second.operands[0].virtual_register = VirtualRegisterId(1);
    second.kind = Kind::LoadIndexed {
        byte_size: 2,
        scale: 2,
        byte_offset: 0,
        signed: true,
    };
    sample.function.memory_accesses[1].place = PlaceId::new(2).unwrap();
    sample.function.memory_accesses[1].byte_count = 2;
    sample.select(true);
    let address = |kind| {
        let load = sample
            .function
            .instructions()
            .find(|instruction| instruction.kind == kind)
            .unwrap();
        let base = load.operands[0].virtual_register;
        let adjustment = sample
            .function
            .instructions()
            .find(|instruction| instruction.vreg_defs().any(|result| result == base))
            .unwrap();
        assert_eq!(
            adjustment.operands[0].virtual_register,
            VirtualRegisterId(1)
        );
        assert_eq!(
            adjustment.operands[1].virtual_register,
            VirtualRegisterId(4)
        );
        adjustment.kind
    };
    assert_eq!(
        address(Kind::PackedLoad32ZeroExtendIndexed),
        Kind::WrappingAddI64
    );
    assert_eq!(
        address(Kind::PackedLoad64ZeroExtendIndexed {
            byte_offset: 0,
            scale: 8
        }),
        Kind::AddShiftedLeftI64 { shift: 1 },
    );
}

#[test]
fn four_vectors_share_narrow_inputs_and_pair_only_adjacent_transfers() {
    for (source, destination, kernel, high) in [
        (
            2,
            4,
            Kernel::Multiply,
            Kind::PackedWidenMulHighI16x8ToI32x4Reg,
        ),
        (
            2,
            4,
            Kernel::Accumulate,
            Kind::PackedWidenMulAddHighI16x8ToI32x4Reg,
        ),
        (
            1,
            2,
            Kernel::Multiply,
            Kind::PackedWidenMulHighU8x16ToU16x8Reg,
        ),
        (
            1,
            2,
            Kernel::Accumulate,
            Kind::PackedWidenMulAddHighU8x16ToU16x8Reg,
        ),
        (1, 4, Kernel::Copy, Kind::PackedWidenHighI16x8ToI32x4Reg),
    ] {
        let mut sample = fixture(source, destination, kernel);
        sample.select(true);
        let main = sample
            .function
            .blocks
            .iter()
            .find(|block| {
                block
                    .instructions
                    .iter()
                    .any(|instruction| instruction.kind == high)
            })
            .expect("high half in main loop");
        let count = |kind| {
            main.instructions
                .iter()
                .filter(|instruction| instruction.kind == kind)
                .count()
        };
        assert_eq!(count(high), 2);
        for byte_offset in [0, 32] {
            assert_eq!(
                count(Kind::PackedStore128Pair {
                    byte_offset,
                    streaming: false
                }),
                1
            );
        }
        if kernel == Kernel::Copy {
            assert_eq!(
                count(Kind::PackedLoad128Indexed {
                    byte_offset: 0,
                    scale: 1
                }),
                1
            );
            assert_eq!(count(Kind::PackedWidenHighU8x16ToI16x8Reg), 1);
        } else {
            assert_eq!(
                count(Kind::PackedLoad128Pair { byte_offset: 0 }),
                2 + usize::from(kernel == Kernel::Accumulate)
            );
        }
        for instruction in &main.instructions {
            if let Some(access) = sample
                .function
                .memory_accesses
                .iter()
                .find(|access| access.instruction == instruction.id)
            {
                let expected = if matches!(instruction.kind, Kind::PackedLoad128Indexed { .. }) {
                    16
                } else {
                    32
                };
                assert_eq!(access.byte_count, expected);
            }
        }
    }
}

#[test]
fn two_word_vectors_read_only_eight_bytes_before_the_scalar_remainder() {
    let mut sample = fixture(1, 4, Kernel::Copy);
    let compare = &mut sample.function.blocks[0].instructions[0];
    *compare = build_inst(
        compare.id,
        Kind::CompareI64Immediate {
            immediate: selected_instructions::SelectedInt64Immediate::unsigned(11),
        },
        sample.constraints.compare_i64_immediate,
        &[compare.operands[0].virtual_register],
        &sample.catalog,
        compare.provenance.clone(),
    )
    .unwrap();
    sample.select(true);
    let main = sample
        .function
        .blocks
        .iter()
        .find(|block| {
            block
                .instructions
                .iter()
                .any(|instruction| instruction.kind == Kind::PackedWidenHighI16x8ToI32x4Reg)
        })
        .expect("two word vectors");
    let load = main
        .instructions
        .iter()
        .find(|instruction| instruction.kind == Kind::PackedLoad64ZeroExtend { byte_offset: 0 })
        .unwrap();
    assert!(
        sample
            .function
            .memory_accesses
            .iter()
            .any(|access| access.instruction == load.id && access.byte_count == 8)
    );
    assert!(
        main.instructions
            .iter()
            .all(|instruction| instruction.kind != Kind::PackedWidenHighU8x16ToI16x8Reg)
    );
    assert!(
        main.instructions
            .iter()
            .any(|instruction| instruction.kind == Kind::WrappingAddI64Immediate { offset: 2 })
    );
}

#[test]
fn missing_high_half_keeps_the_exact_single_vector_code() {
    let mut sample = fixture(1, 2, Kernel::Accumulate);
    sample
        .constraints
        .packed_widen_mul_add_high_u8x16_to_u16x8_reg = None;
    sample.select(true);
    assert!(
        sample
            .function
            .instructions()
            .any(|instruction| instruction.kind == Kind::PackedWidenMulAddU8x8ToU16x8Reg)
    );
    assert!(
        !sample
            .function
            .instructions()
            .any(|instruction| matches!(instruction.kind, Kind::PackedStore128Pair { .. }))
    );
}
