// Concrete machine-word tests verifying that low-bit truncation and range
// endpoints agree across block boundaries without false constant folding.
use super::*;
use operation_evidence::value_ranges::ValueRange;
use register_environment::baseline_target_register_environment;
use selected_instructions::{
    SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedSuccessor, SelectedSuccessorRole,
    SelectedTerminator,
};
use semantic_vocabulary::{BlockId, EdgeId, ValueId};
use target::NativeTarget;

fn evaluate(function: &SelectedFunction, input: u64) -> u64 {
    use SelectedInstructionKind as Kind;
    let mut words = vec![None; function.virtual_registers.len()];
    words[0] = Some(input);
    for block in &function.blocks {
        for row in &block.instructions {
            let read = || words[row.operands[0].virtual_register.0 as usize].unwrap();
            let word = match (&row.kind, row.operands.len()) {
                (Kind::CopyI64, 2) => read(),
                (
                    Kind::MaterializeI64 {
                        value: packed_value,
                    },
                    1,
                ) if let IntegerValue::Unsigned(value) = packed_value.into_integer_value() => {
                    value as u64
                }
                (
                    Kind::MaterializeI64 {
                        value: packed_value,
                    },
                    1,
                ) if let IntegerValue::Signed(value) = packed_value.into_integer_value() => {
                    value as u64
                }
                (Kind::BitwiseAndI64Mask { width }, 2) => read() & ((1u64 << *width) - 1),
                (Kind::ZeroExtendU8, 2) => u64::from(read() as u8),
                (Kind::ZeroExtendU16, 2) => u64::from(read() as u16),
                (Kind::ZeroExtendU32, 2) => u64::from(read() as u32),
                (Kind::ShiftRightU64Immediate { shift }, 2) => read() >> *shift,
                (Kind::BitwiseNotI64, 2) => !read(),
                _ => panic!("unsupported selected row {:?}", row.kind),
            };
            words[row.operands.last().unwrap().virtual_register.0 as usize] = Some(word);
        }
    }
    let SelectedTerminator::Return { instruction, .. } = &function.blocks[1].terminator else {
        panic!("missing return")
    };
    words[instruction.operands[0].virtual_register.0 as usize].unwrap()
}

#[test]
fn truncation_before_a_jump_cannot_make_the_next_block_constant() {
    // The first block masks the argument. The next block inverts the
    // highest retained bit. A false singleton propagates into known bits.
    for target in [NativeTarget::linux_arm64(), NativeTarget::linux_x64()] {
        for width in [8, 16, 32] {
            check_across_jump(target, ENode::Zext(EClassId(0), width), width);
        }
        check_across_jump(target, ENode::AndMask(EClassId(0), 8), 8);
    }
}

fn check_across_jump(target: NativeTarget, producer: ENode, width: u8) {
    let boundary = 1u64 << width;
    let expected = |input: u64| !((input % boundary) >> (width - 1));
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
    let build = |node, destination| {
        rows.build_instruction(
            node,
            VirtualRegisterId(destination),
            SelectedInstructionId(destination - 1),
            SelectedInstructionProvenance::default(),
            |child| Some(VirtualRegisterId(child.0)),
        )
        .unwrap()
    };
    let body = vec![
        build(producer, 1),
        build(ENode::ShrUImm(EClassId(1), width - 1), 2),
        build(ENode::Not(EClassId(2)), 3),
    ];
    let (mut function, environment, keys, class) =
        tests::build_single_block_fn(target, 1, 3, body, VirtualRegisterId(3));
    let jump = environment.constraint(keys.jump).unwrap();
    let successor = SelectedBlockId(1);
    let source_target = BlockId::new(2).unwrap();
    let first = &mut function.blocks[0];
    let second = SelectedBlock {
        id: successor,
        origin: SelectedBlockOrigin::Source(source_target),
        instructions: first.instructions.split_off(1),
        terminator: first.terminator.clone(),
    };
    first.terminator = SelectedTerminator::Jump {
        instruction: SelectedInstruction {
            id: SelectedInstructionId(4),
            kind: SelectedInstructionKind::Jump,
            constraint: keys.jump,
            operands: Default::default(),
            implicit_uses: (jump.implicit_uses.as_slice()).into(),
            implicit_defs: (jump.implicit_defs.as_slice()).into(),
            clobbers: (jump.clobbers.as_slice()).into(),
            provenance: SelectedInstructionProvenance::default(),
        },
        successor: SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: EdgeId::new(2),
            block: successor,
            source_target,
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        },
    };
    function.blocks.push(second);
    selected_instructions::verify_selected_function_invariants(&function).unwrap();
    let ranges = MachineValueRanges {
        parameters: vec![(
            ValueId::new(100).unwrap(),
            ValueRange::new(i128::from(boundary - 1), i128::from(boundary)).unwrap(),
        )],
        return_range: None,
    };
    for input in [boundary - 1, boundary] {
        assert_eq!(evaluate(&function, input), expected(input));
    }
    optimize_function_aegraph(
        &mut function,
        &environment,
        &keys,
        class,
        Some(EntryRanges::external(&ranges)),
    );
    selected_instructions::verify_selected_function_invariants(&function).unwrap();
    for input in [boundary - 1, boundary] {
        let selected: Vec<_> = function.blocks[1]
            .instructions
            .iter()
            .map(|row| &row.kind)
            .collect();
        assert_eq!(
            evaluate(&function, input),
            expected(input),
            "{target:?} {producer:?} input {input} selected {selected:?}"
        );
    }
}

#[test]
fn interval_endpoints_agree_with_low_bit_residues() {
    for width in 1u8..=63 {
        let period = 1i128 << width;
        for origin in [-period, 0, period] {
            for lower in -6..=5 {
                for upper in lower..=6 {
                    let values =
                        (origin + lower..=origin + upper).map(|value| value.rem_euclid(period));
                    let expected =
                        ValueRange::new(values.clone().min().unwrap(), values.max().unwrap());
                    let mut graph = AeGraph::with_capacity(3);
                    let input = graph.add(ENode::External(VirtualRegisterId(0)));
                    graph.refine_value_range(
                        input,
                        ValueRange::new(origin + lower, origin + upper).unwrap(),
                    );
                    let masked = graph.add(ENode::AndMask(input, width));
                    assert_eq!(
                        graph.value_range(masked),
                        expected,
                        "width {width} near {origin}"
                    );
                    if matches!(width, 8 | 16 | 32) {
                        let extended = graph.add(ENode::Zext(input, width));
                        assert_eq!(graph.value_range(extended), expected);
                    }
                }
            }
        }
    }
}
