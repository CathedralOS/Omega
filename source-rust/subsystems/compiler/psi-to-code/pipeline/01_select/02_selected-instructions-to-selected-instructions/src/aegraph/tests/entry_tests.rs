// Tests that narrow-integer entry normalization survives dirty upper ABI bits
// and that `byte_site_replay` distinguishes proof gaps from wrong constants.
use super::*;
use operation_evidence::value_ranges::ValueRange;
use register_environment::baseline_target_register_environment;
use semantic_vocabulary::ValueId;
use std::sync::Arc;
use target::NativeTarget;

#[test]
fn entry_normalization_survives_dirty_upper_bits() {
    for (target, name) in [
        (NativeTarget::linux_arm64(), "x0"),
        (NativeTarget::linux_x64(), "rdi"),
        (NativeTarget::windows_x64(), "rcx"),
    ] {
        for width in [8u8, 16, 32] {
            for sign in [IntegerSign::Signed, IntegerSign::Unsigned] {
                let environment = baseline_target_register_environment(target).unwrap();
                let keys = environment.selected_keys();
                let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
                let transfer = if sign == IntegerSign::Signed {
                    ENode::Sext(EClassId(0), width)
                } else {
                    ENode::Zext(EClassId(0), width)
                };
                let body = [transfer, ENode::Not(EClassId(1))]
                    .into_iter()
                    .enumerate()
                    .map(|(index, node)| {
                        rows.build_instruction(
                            node,
                            VirtualRegisterId(index as u32 + 1),
                            SelectedInstructionId(index as u32),
                            SelectedInstructionProvenance::default(),
                            |child| Some(VirtualRegisterId(child.0)),
                        )
                        .unwrap()
                    })
                    .collect();
                let (mut function, environment, keys, class) =
                    tests::build_single_block_fn(target, 1, 2, body, VirtualRegisterId(2));
                let value = ValueId::new(100).unwrap();
                let scalar_type =
                    ScalarType::Integer(IntegerType::new(sign, width.into()).unwrap());
                let registers = &mut Arc::make_mut(&mut function.contracts).virtual_registers;
                registers[0].entry_fixed_view =
                    Some(environment.physical().model().view_named(name).unwrap().id);
                registers[0].scalar_type = scalar_type;
                registers[1].scalar_type = scalar_type;
                registers[1].origin = VirtualRegisterOrigin::InstructionResult {
                    instruction: SelectedInstructionId(0),
                    source_value: value,
                };
                function.blocks[0].instructions[0]
                    .provenance
                    .push_value(value);
                let ranges = MachineValueRanges {
                    parameters: vec![(value, ValueRange::from_scalar_type(scalar_type).unwrap())],
                    return_range: None,
                };
                selected_instructions::verify_selected_function_invariants(&function).unwrap();
                let original = function.clone();
                let mut direct = original.clone();
                optimize_function_aegraph(
                    &mut direct,
                    &environment,
                    &keys,
                    class,
                    Some(EntryRanges::direct(&ranges)),
                );
                selected_instructions::verify_selected_function_invariants(&direct).unwrap();
                assert!(
                    matches!(&direct.blocks[0].instructions[..],[row] if row.kind==SelectedInstructionKind::BitwiseNotI64),
                    "{target:?} {transfer:?}"
                );
                let all_ones = if sign == IntegerSign::Signed {
                    u64::MAX
                } else {
                    (1u64 << width) - 1
                };
                for canonical in [0, 1, (1u64 << (width - 1)) - 1, all_ones] {
                    assert_eq!(evaluate(&direct, canonical), evaluate(&original, canonical));
                }
                if width == 32 && sign == IntegerSign::Unsigned {
                    check_transfer_binding(&original, value);
                    let mut bounded = original.clone();
                    bounded.blocks[0].instructions[1] = rows
                        .build_instruction(
                            ENode::ShrUImm(EClassId(1), 2),
                            VirtualRegisterId(2),
                            SelectedInstructionId(1),
                            SelectedInstructionProvenance::default(),
                            |child| Some(VirtualRegisterId(child.0)),
                        )
                        .unwrap();
                    let mut broad = bounded.clone();
                    optimize_function_aegraph(
                        &mut broad,
                        &environment,
                        &keys,
                        class,
                        Some(EntryRanges::external(&ranges)),
                    );
                    assert_eq!(evaluate(&broad, 0xffff_ffff_0000_0004), 1);
                    let narrow = MachineValueRanges {
                        parameters: vec![(value, ValueRange::new(1, 3).unwrap())],
                        return_range: None,
                    };
                    optimize_function_aegraph(
                        &mut bounded,
                        &environment,
                        &keys,
                        class,
                        Some(EntryRanges::external(&narrow)),
                    );
                    selected_instructions::verify_selected_function_invariants(&bounded).unwrap();
                    assert!(
                        matches!(&bounded.blocks[0].instructions[..],[row] if matches!(row.kind,SelectedInstructionKind::MaterializeI64{..})),
                        "{target:?} {:?}",
                        bounded.blocks[0]
                            .instructions
                            .iter()
                            .map(|row| &row.kind)
                            .collect::<Vec<_>>()
                    );
                    for low in 1..=3 {
                        assert_eq!(evaluate(&bounded, 0xffff_ffff_0000_0000 | low), 0);
                    }
                }
                optimize_function_aegraph(
                    &mut function,
                    &environment,
                    &keys,
                    class,
                    Some(EntryRanges::external(&ranges)),
                );
                selected_instructions::verify_selected_function_invariants(&function).unwrap();
                for raw in [1u64 << width, (1u64 << width) - 1, 0xffff_ffff_0000_0001] {
                    let expected = evaluate(&original, raw);
                    let actual = evaluate(&function, raw);
                    let selected: Vec<_> = function.blocks[0]
                        .instructions
                        .iter()
                        .map(|row| &row.kind)
                        .collect();
                    assert_eq!(
                        actual, expected,
                        "{target:?} {transfer:?} input {raw:#x} selected {selected:?}"
                    );
                }
            }
        }
    }
}

fn check_transfer_binding(original: &SelectedFunction, value: ValueId) {
    let interval = ValueRange::new(1, 3).unwrap();
    let bounds = MachineValueRanges {
        parameters: vec![(value, interval)],
        return_range: None,
    };
    let ranges = EntryRanges::external(&bounds);
    assert_eq!(ranges.incoming(&original.virtual_registers[0]), None);
    let collect = |function: &SelectedFunction| {
        let mut grants = Vec::new();
        ranges.normalized(function, |source, destination, range| {
            grants.push((source, destination, range))
        });
        grants
    };
    assert_eq!(
        collect(original),
        [(VirtualRegisterId(0), VirtualRegisterId(1), interval)]
    );
    use SelectedInstructionKind as Kind;
    for replacement in [Kind::CopyI64, Kind::SignExtendI32, Kind::ZeroExtendU16] {
        let mut changed = original.clone();
        changed.blocks[0].instructions[0].kind = replacement;
        assert!(collect(&changed).is_empty());
    }
    for (instruction, source_value) in [
        (SelectedInstructionId(1), value),
        (SelectedInstructionId(0), ValueId::new(101).unwrap()),
    ] {
        let mut changed = original.clone();
        Arc::make_mut(&mut changed.contracts).virtual_registers[1].origin =
            VirtualRegisterOrigin::InstructionResult {
                instruction,
                source_value,
            };
        assert!(collect(&changed).is_empty());
    }
}

fn evaluate(function: &SelectedFunction, raw: u64) -> u64 {
    use SelectedInstructionKind as Kind;
    let mut words = vec![None; function.virtual_registers.len()];
    words[0] = Some(raw);
    for row in &function.blocks[0].instructions {
        let source = || words[row.operands[0].virtual_register.0 as usize].unwrap();
        let answer = match (&row.kind, row.operands.len()) {
            (Kind::ZeroExtendU8, 2) => u64::from(source() as u8),
            (Kind::ZeroExtendU16, 2) => u64::from(source() as u16),
            (Kind::ZeroExtendU32, 2) => u64::from(source() as u32),
            (Kind::SignExtendI8, 2) => source() as i8 as u64,
            (Kind::SignExtendI16, 2) => source() as i16 as u64,
            (Kind::SignExtendI32, 2) => source() as i32 as u64,
            (Kind::CopyI64, 2) => source(),
            (Kind::ShiftRightU64Immediate { shift }, 2) => source() >> *shift,
            (
                Kind::MaterializeI64 {
                    value: packed_value,
                },
                1,
            ) if let IntegerValue::Signed(value) = packed_value.into_integer_value() => {
                value as u64
            }
            (
                Kind::MaterializeI64 {
                    value: packed_value,
                },
                1,
            ) if let IntegerValue::Unsigned(value) = packed_value.into_integer_value() => {
                value as u64
            }
            (Kind::BitwiseNotI64, 2) => !source(),
            _ => panic!("unsupported row {:?}", row.kind),
        };
        words[row.operands.last().unwrap().virtual_register.0 as usize] = Some(answer);
    }
    let ret = selected_instructions::terminator_instruction(&function.blocks[0].terminator);
    words[ret.operands[0].virtual_register.0 as usize].unwrap()
}

// These are individual optimizer visits, without a whole-program stage
// inventory. Check the independent region verdict only. The aggregate
// verifier must still refuse any of these fragments as a complete run.
#[test]
fn independent_replay_distinguishes_a_proof_gap_from_a_wrong_constant() {
    use super::byte_site_replay::Coverage;
    fn audit(trace: &str) -> ([usize; 2], usize, Vec<String>) {
        let mut coverage = Coverage::default();
        let mut rejected = Vec::new();
        for line in trace.lines() {
            if let Some((_, _, Err(reason))) = coverage.audit(line) {
                rejected.push(reason);
            }
        }
        (coverage.correspondence, coverage.conditional, rejected)
    }
    let converted =
        include_str!("../../../tests/fixtures/byte_oracle/positive/external/selection.trace");
    assert_eq!(audit(converted), ([1, 0], 0, Vec::new()));
    // A direct canonical caller and the old external miscompile have
    // identical witnesses here. Neither can get unconditional credit.
    let erased =
        include_str!("../../../tests/fixtures/byte_oracle/negative/bad-raw/selection.trace");
    assert_eq!(audit(erased), ([0, 1], 1, Vec::new()));
    let mask =
        include_str!("../../../tests/fixtures/byte_oracle/negative/bad-mask/selection.trace");
    let (counts, conditional, rejected) = audit(mask);
    assert_eq!((counts, conditional), ([1, 0], 0));
    assert!(
        matches!(&rejected[..],[reason] if reason.contains("alternative differs")),
        "{rejected:?}"
    );
}
