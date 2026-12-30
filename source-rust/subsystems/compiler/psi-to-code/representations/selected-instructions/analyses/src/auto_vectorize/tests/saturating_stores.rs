// Unit tests for NEON saturating-narrow store vectorization: exact signed clamp bounds, disjoint word loads, and invariant pre-saturation scaling.

use super::*;

fn saturating_loop_fixture(
    output_bytes: u8,
) -> (
    SelectedFunction,
    LegalizedStructuralContract,
    SelectedConstraintKeys,
    PreparedRegisterConstraintCatalog,
) {
    use SelectedInstructionKind as Kind;
    use selected_instructions::SelectI64Condition::{I64GreaterOrEqual, I64LessThan};

    let (mut function, structural, constraints, catalog) =
        build_loop_fixture(NativeTarget::macos_arm64(), TestLoopKind::TruncatedCopy);
    let keys = &constraints;
    let provenance = function.blocks[0].instructions[0].provenance.clone();
    let make = |id, kind, key, operands: &[VirtualRegisterId]| {
        build_inst(
            SelectedInstructionId(id),
            kind,
            key,
            operands,
            &catalog,
            provenance.clone(),
        )
        .unwrap()
    };
    let destination = VirtualRegisterId(0);
    let source = VirtualRegisterId(1);
    let index = VirtualRegisterId(4);
    function.virtual_registers.truncate(5);
    let mut scratch = |instruction, operand| {
        let mut register = function.virtual_registers[index.0 as usize].clone();
        let id = VirtualRegisterId(function.virtual_registers.len() as u32);
        register.id = id;
        register.origin = VirtualRegisterOrigin::InstructionScratch {
            instruction: SelectedInstructionId(instruction),
            operand,
        };
        function.virtual_registers.push(register);
        id
    };
    let lower = scratch(101, 0);
    let upper = scratch(102, 0);
    let lower_result = scratch(103, 1);
    let upper_result = scratch(104, 1);
    let loaded = scratch(105, 2);
    let capped = scratch(107, 2);
    let clamped = scratch(109, 2);
    let next = scratch(111, 1);

    // Signed bounds may arrive as full-width bit patterns. Inlining can
    // give a comparison and its selected result distinct registers.
    let (minimum, maximum) = match output_bytes {
        1 => (0, 255),
        2 => (0xffff_ffff_ffff_8000, 32767),
        _ => unreachable!(),
    };
    let literal = |id, bits, result| {
        make(
            id,
            Kind::MaterializeI64 {
                value: selected_instructions::SelectedInt64Immediate::from_integer_value(
                    IntegerValue::Unsigned(bits),
                )
                .expect("selected immediate fits 64 bits"),
            },
            keys.materialize_i64,
            &[result],
        )
    };
    let mut entry = function.blocks[1].clone();
    entry.id = SelectedBlockId(3);
    let SelectedTerminator::Jump {
        instruction,
        successor,
    } = &mut entry.terminator
    else {
        unreachable!()
    };
    successor.bindings.clear();
    instruction.id = SelectedInstructionId(100);
    entry.instructions = vec![
        literal(101, minimum, lower),
        literal(102, maximum, upper),
        make(103, Kind::CopyI64, keys.copy_i64, &[lower, lower_result]),
        make(104, Kind::CopyI64, keys.copy_i64, &[upper, upper_result]),
    ];
    function.entry_block = entry.id;
    function.blocks.push(entry);

    // Byte bounds fold into signed immediate comparisons. The upper
    // comparison changes from maximum < value to value >= maximum + 1.
    let compare = |id, immediate, pair: &[VirtualRegisterId]| {
        if output_bytes == 1 {
            make(
                id,
                Kind::CompareI64Immediate {
                    immediate: selected_instructions::SelectedInt64Immediate::from_integer_value(
                        IntegerValue::Unsigned(immediate),
                    )
                    .expect("selected immediate fits 64 bits"),
                },
                keys.compare_i64_immediate,
                &[loaded],
            )
        } else {
            make(id, Kind::CompareI64, keys.compare_i64, pair)
        }
    };
    let select = |id, condition, operands: &[VirtualRegisterId]| {
        make(
            id,
            Kind::SelectI64 { condition },
            keys.select_i64.unwrap(),
            operands,
        )
    };
    let body = &mut function.blocks[1];
    body.instructions = vec![
        make(
            105,
            Kind::LoadIndexed {
                byte_offset: 0,
                byte_size: 4,
                scale: 4,
                signed: true,
            },
            keys.load_indexed.unwrap(),
            &[source, index, loaded],
        ),
        compare(106, 256, &[upper, loaded]),
        select(
            107,
            if output_bytes == 1 {
                I64GreaterOrEqual
            } else {
                I64LessThan
            },
            &[upper_result, loaded, capped],
        ),
        compare(108, 0, &[loaded, lower]),
        select(109, I64LessThan, &[lower_result, capped, clamped]),
        make(
            110,
            Kind::StoreIndexed {
                byte_offset: 0,
                byte_size: output_bytes,
                scale: output_bytes,
            },
            keys.store_indexed.unwrap(),
            &[destination, index, clamped],
        ),
        make(
            111,
            Kind::WrappingAddI64Immediate { offset: 1 },
            keys.add_i64_immediate,
            &[index, next],
        ),
    ];
    let SelectedTerminator::Jump { successor, .. } = &mut body.terminator else {
        unreachable!()
    };
    successor.bindings[0].transport = SelectedValueTransport::Registers {
        parameter: index,
        argument: next,
    };
    function.memory_accesses[0].instruction = SelectedInstructionId(105);
    function.memory_accesses[0].byte_count = 4;
    function.memory_accesses[1].instruction = SelectedInstructionId(110);
    function.memory_accesses[1].byte_count = u32::from(output_bytes);
    (function, structural, constraints, catalog)
}

#[test]
fn saturating_stores_require_exact_signed_bounds_and_disjoint_word_loads() {
    use SelectedInstructionKind as Kind;
    use selected_instructions::SelectI64Condition;

    for output_bytes in [2, 1] {
        let (original, structural, constraints, catalog) = saturating_loop_fixture(output_bytes);
        let run = |function: &mut SelectedFunction, available: &SelectedConstraintKeys| {
            vectorize_scalar_loops(
                function,
                Some(&structural),
                LoopPass::PromotedConversions { isa: LoopIsa::Neon },
                NativeTarget::macos_arm64(),
                available,
                &catalog,
            )
            .unwrap();
        };
        let mut packed = original.clone();
        run(&mut packed, &constraints);
        verify_selected_function_invariants_with_scratch(
            &packed,
            &mut SelectedInvariantScratch::new(),
        )
        .unwrap();
        let store_kind = if output_bytes == 2 {
            Kind::PackedStore64Indexed {
                byte_offset: 0,
                scale: 8,
            }
        } else {
            Kind::PackedStore32Indexed
        };
        let store = packed
            .instructions()
            .find(|instruction| instruction.kind == store_kind)
            .expect("packed saturating store");
        let load = packed
            .instructions()
            .find(|instruction| {
                matches!(
                    instruction.kind,
                    Kind::PackedLoad128Indexed {
                        byte_offset: 0,
                        scale: 16
                    }
                )
            })
            .unwrap();
        assert_eq!(
            load.operands[1].virtual_register,
            store.operands[1].virtual_register
        );
        assert!(!has_instruction(&packed, |kind| matches!(
            kind,
            Kind::AddShiftedLeftI64 { shift: 0 }
        )));
        let write = packed
            .memory_accesses
            .iter()
            .find(|access| access.instruction == store.id)
            .unwrap();
        assert_eq!(write.byte_count, 4 * u32::from(output_bytes));
        assert!(has_instruction(&packed, |kind| kind
            == Kind::PackedNarrowI32x4ToI16x4SaturatingReg));
        assert_eq!(
            has_instruction(&packed, |kind| kind
                == Kind::PackedNarrowI16x8ToU8x8SaturatingReg),
            output_bytes == 1
        );

        let unchanged = |mut function: SelectedFunction, available: &SelectedConstraintKeys| {
            let before = function.clone();
            run(&mut function, available);
            assert_eq!(function, before);
        };
        let mut alias = original.clone();
        alias.blocks[1].instructions[0].operands[0].virtual_register = VirtualRegisterId(0);
        unchanged(alias, &constraints);
        let mut unsigned = original.clone();
        let Kind::LoadIndexed { signed, .. } = &mut unsigned.blocks[1].instructions[0].kind else {
            unreachable!()
        };
        *signed = false;
        unchanged(unsigned, &constraints);
        let mut unsigned_compare = original.clone();
        unsigned_compare.blocks[1].instructions[4].kind = Kind::SelectI64 {
            condition: SelectI64Condition::U64LessThan,
        };
        unchanged(unsigned_compare, &constraints);

        let mut different_limit = original.clone();
        different_limit.blocks[3].instructions[1].kind = Kind::MaterializeI64 {
            value: selected_instructions::SelectedInt64Immediate::from_integer_value(
                IntegerValue::Unsigned(if output_bytes == 2 { 32766 } else { 254 }),
            )
            .expect("selected immediate fits 64 bits"),
        };
        unchanged(different_limit, &constraints);
        let mut different_result = original.clone();
        let lower = different_result.blocks[3].instructions[0].operands[0].virtual_register;
        different_result.blocks[3].instructions[3].operands[0].virtual_register = lower;
        unchanged(different_result, &constraints);

        let mut unavailable = constraints.clone();
        if output_bytes == 2 {
            unavailable.packed_narrow_i32x4_to_i16x4_saturating_reg = None;
        } else {
            unavailable.packed_narrow_i16x8_to_u8x8_saturating_reg = None;
        }
        unchanged(original, &unavailable);
    }
}

#[test]
fn only_an_invariant_choice_of_the_same_word_can_scale_before_saturation() {
    use SelectedInstructionKind as Kind;
    use selected_instructions::SelectI64Condition;

    let (mut original, structural, constraints, catalog) = saturating_loop_fixture(2);
    let keys = &constraints;
    let provenance = original.blocks[1].instructions[0].provenance.clone();
    let make = |id, kind, key, operands: &[VirtualRegisterId]| {
        build_inst(
            SelectedInstructionId(id),
            kind,
            key,
            operands,
            &catalog,
            provenance.clone(),
        )
        .unwrap()
    };
    let run = |function: &mut SelectedFunction| {
        vectorize_scalar_loops(
            function,
            Some(&structural),
            LoopPass::PromotedConversions { isa: LoopIsa::Neon },
            NativeTarget::macos_arm64(),
            &constraints,
            &catalog,
        )
        .unwrap();
    };
    let unchanged = |mut function: SelectedFunction| {
        let before = function.clone();
        run(&mut function);
        assert_eq!(function, before);
    };
    let mut register = |origin| {
        let id = VirtualRegisterId(original.virtual_registers.len() as u32);
        let template = original.virtual_registers[3].clone();
        original.virtual_registers.push(VirtualRegister {
            id,
            origin,
            ..template
        });
        id
    };
    let mode = register(VirtualRegisterOrigin::EntryParameter {
        source_value: ValueId::new(4).unwrap(),
        parameter_index: 4,
    });
    let mut scratch = |instruction, operand| {
        register(VirtualRegisterOrigin::InstructionScratch {
            instruction: SelectedInstructionId(instruction),
            operand,
        })
    };
    let alternate = scratch(112, 2);
    let biased = scratch(113, 1);
    let wrapped = scratch(114, 1);
    let shifted = scratch(115, 1);
    let joined = scratch(116, 1);
    let scale = |input| {
        [
            make(
                113,
                Kind::AddressOffset { byte_offset: 8 },
                keys.address_offset.unwrap(),
                &[input, biased],
            ),
            make(114, Kind::SignExtendI32, keys.copy_i64, &[biased, wrapped]),
            make(
                115,
                Kind::ShiftRightI64Immediate { shift: 4 },
                keys.extend_integer_word,
                &[wrapped, shifted],
            ),
        ]
    };
    // A dead rescale after the final select must never change the value being stored.
    let mut late = original.clone();
    let word = late.blocks[1].instructions[0].operands[2].virtual_register;
    late.blocks[1].instructions.splice(5..5, scale(word));
    unchanged(late);

    // Keep the two input loads separate. Only their final copies assign the same register.
    let mut join = original.blocks[1].clone();
    join.id = SelectedBlockId(6);
    let raw = join.instructions.remove(0);
    for operand in join
        .instructions
        .iter_mut()
        .flat_map(|inst| &mut inst.operands)
    {
        if operand.virtual_register == word {
            operand.virtual_register = joined;
        }
    }
    let mut adjusted = raw.clone();
    adjusted.id = SelectedInstructionId(112);
    adjusted.operands[2].virtual_register = alternate;
    let mut read = original.memory_accesses[0].clone();
    read.instruction = adjusted.id;
    original.memory_accesses.push(read);

    let SelectedTerminator::Jump { successor, .. } = &original.blocks[3].terminator else {
        unreachable!()
    };
    let edge = |block| SelectedSuccessor {
        block: SelectedBlockId(block),
        source_target: join.source_block(),
        ..successor.clone()
    };
    let arm = |id, jump, instructions| SelectedBlock {
        id: SelectedBlockId(id),
        origin: join.origin,
        instructions,
        terminator: SelectedTerminator::Jump {
            instruction: make(jump, Kind::Jump, keys.jump, &[]),
            successor: edge(6),
        },
    };
    let plain = arm(
        4,
        118,
        vec![
            raw,
            make(116, Kind::CopyI64, keys.copy_i64, &[word, joined]),
        ],
    );
    let mut operations = vec![adjusted];
    operations.extend(scale(alternate));
    operations.push(make(117, Kind::CopyI64, keys.copy_i64, &[shifted, joined]));
    let scaled = arm(5, 119, operations);
    let branch = SelectedTerminator::ConditionalBranch {
        instruction: make(
            120,
            Kind::BranchIfNonZeroI64,
            keys.branch_if_zero.unwrap(),
            &[mode],
        ),
        when_nonzero: edge(4),
        when_zero: edge(5),
    };
    original.blocks[1].instructions.clear();
    original.blocks[1].terminator = branch;
    original.blocks.push(plain);
    original.blocks.push(scaled);
    original.blocks.push(join);

    let mut packed = original.clone();
    run(&mut packed);
    verify_selected_function_invariants_with_scratch(&packed, &mut SelectedInvariantScratch::new())
        .unwrap();
    let body = packed
        .blocks
        .iter()
        .find(|block| {
            block
                .instructions
                .iter()
                .any(|inst| inst.kind == Kind::PackedBitSelectI16x8Reg)
        })
        .unwrap();
    assert!(
        body.instructions
            .iter()
            .any(|inst| inst.kind == Kind::PackedNarrowI32x4ToI16x4SaturatingReg)
    );
    assert!(body.instructions.iter().any(|inst| matches!(
        inst.kind,
        Kind::PackedShiftRightArithmeticI32x4Reg { count: 4 }
    )));
    // The adjusted branch is taken on zero. Its all-ones mask belongs outside the loop.
    assert!(packed.blocks.iter().any(|block| block.id != body.id
        && block.instructions.windows(2).any(|pair| {
            pair[0].kind == Kind::CompareI64Zero
                && pair[0].operands[0].virtual_register == mode
                && matches!(
                    pair[1].kind,
                    Kind::SelectI64 {
                        condition: SelectI64Condition::Equal
                    }
                )
        })));

    let mut clobbered_index = original.clone();
    clobbered_index.blocks[5].instructions[1].operands[1].virtual_register = VirtualRegisterId(4);
    clobbered_index.blocks[5].instructions[2].operands[0].virtual_register = VirtualRegisterId(4);
    unchanged(clobbered_index);
    let mut other_load = original.clone();
    other_load.blocks[5].instructions[0].operands[0].virtual_register = VirtualRegisterId(2);
    unchanged(other_load);
    let mut changing_mode = original.clone();
    let SelectedTerminator::ConditionalBranch { instruction, .. } =
        &mut changing_mode.blocks[1].terminator
    else {
        unreachable!()
    };
    instruction.operands[0].virtual_register = VirtualRegisterId(4);
    unchanged(changing_mode);
    original.blocks[5].instructions[2].kind = Kind::CopyI64;
    unchanged(original);
}
