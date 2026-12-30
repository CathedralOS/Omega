// Region-level encoded-byte cost tests verifying that `aegraph` prices full
// regions, shared producers, bitfield extracts, and output copies consistently.
use super::*;
use register_environment::baseline_target_register_environment;
use target::NativeTarget;

fn optimize(
    target: NativeTarget,
    nodes: &[(ENode, u32)],
    uses: [u32; 3],
    known: [Option<u64>; 3],
) -> (u64, u64, Vec<SelectedInstruction>) {
    optimize_with_range(target, nodes, uses, known, None)
}

fn optimize_with_range<const REGISTERS: usize>(
    target: NativeTarget,
    nodes: &[(ENode, u32)],
    uses: [u32; REGISTERS],
    known: [Option<u64>; REGISTERS],
    input_range: Option<operation_evidence::value_ranges::ValueRange>,
) -> (u64, u64, Vec<SelectedInstruction>) {
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
    let class = environment
        .constraint(keys.materialize_i64)
        .unwrap()
        .operands[0]
        .class;
    let region = nodes
        .iter()
        .enumerate()
        .map(|(index, &(node, destination))| {
            rows.build_instruction(
                node,
                VirtualRegisterId(destination),
                SelectedInstructionId(index as u32),
                SelectedInstructionProvenance::default(),
                |child| Some(VirtualRegisterId(child.0)),
            )
            .unwrap()
        })
        .collect::<Vec<_>>();
    let before = byte_cost::sequence_bytes(target.architecture, &region).unwrap();
    let mut next_instruction = region.len() as u32;
    let mut next_register = REGISTERS as u32;
    let mut ranges = [None; REGISTERS];
    ranges[0] = input_range;
    let mut scratch = Vec::new();
    let proposal = RegionScratch::new(REGISTERS).optimize_pure_region(
        &region,
        RegionContext {
            known_flags: None,
            virtual_register_capacity: REGISTERS,
            total_uses: &uses,
            known_consts: &known,
            entry_ranges: &ranges,
            entry_range_lanes: None,
            is_vec128: &[false; REGISTERS],
            banks: &[Some(crate::aegraph::RegFileClass::Gpr); REGISTERS],
            features: selected_instruction_analyses::AvailableFeatures::Aarch64(
                target::Aarch64FeatureSet::BASELINE_AARCH64,
            ),
            emit_rows: &rows,
            model: &TargetCostModel::for_architecture(target.architecture),
            gpr64_class: class,
        },
        (&mut next_instruction, &mut next_register),
        &mut scratch,
        #[cfg(feature = "dag-bytes")]
        None,
    );
    let output = match proposal {
        Some((instructions, _)) => instructions,
        None => {
            assert_eq!(next_instruction, region.len() as u32);
            assert_eq!(next_register, REGISTERS as u32);
            assert!(scratch.is_empty());
            region
        }
    };
    let after = byte_cost::sequence_bytes(target.architecture, &output).unwrap();
    (before, after, output)
}

#[test]
fn arm64_products_by_one_minus_a_power_of_two_emit_one_word() {
    use selected_instructions::{ShiftDirection, ShiftedAluOp};
    for shift in 1..63 {
        let coefficient = 1u64.wrapping_sub(1u64 << shift);
        for (input, literal) in [(0, 1), (1, 0)] {
            let (before, after, rows) = optimize(
                NativeTarget::linux_arm64(),
                &[
                    (ENode::Const(coefficient), 1),
                    (ENode::Mul(EClassId(input), EClassId(literal)), 2),
                ],
                [1, 1, 1],
                [None, Some(coefficient), None],
            );
            assert!(before > after);
            assert_eq!(after, 4);
            let [row] = &rows[..] else {
                panic!("expected one subtraction")
            };
            assert_eq!(
                row.kind,
                SelectedInstructionKind::ShiftedAluI64 {
                    op: ShiftedAluOp::Subtract,
                    shift_kind: ShiftDirection::Left,
                    shift,
                }
            );
            assert_eq!(row.operands[0].virtual_register, VirtualRegisterId(0));
            assert_eq!(row.operands[1].virtual_register, VirtualRegisterId(0));
            assert_eq!(row.operands[2].virtual_register, VirtualRegisterId(2));
        }
    }
}

#[test]
fn equal_addends_after_rebuild_preserve_both_exact_actions() {
    let mut facts = selected_instructions::SelectedPayloads::default();
    use optimization_core::AcceptedObligationFactIdentity;
    use semantic_vocabulary::ObligationId;
    let target = NativeTarget::windows_x64();
    let environment = baseline_target_register_environment(target).unwrap();
    let rows = EmitRows::resolve(
        &environment,
        &environment.selected_keys(),
        target.architecture,
    )
    .unwrap();
    let build = |node, destination| {
        rows.build_instruction(
            node,
            VirtualRegisterId(destination),
            SelectedInstructionId(destination - 2),
            SelectedInstructionProvenance::default(),
            |child| Some(VirtualRegisterId(child.0)),
        )
        .unwrap()
    };
    let mut immediate = build(ENode::AddImm(EClassId(1), 65536), 2);
    let mut addition = build(ENode::Add(EClassId(0), EClassId(1)), 3);
    let obligations = [1, 2].map(|id| ObligationId::new(id).unwrap());
    let facts = [31, 53].map(|seed| {
        facts
            .exact_facts
            .push(AcceptedObligationFactIdentity::from_bytes([seed; 32]))
    });
    immediate.kind = SelectedInstructionKind::ExactAddI64Immediate {
        immediate: selected_instructions::SelectedInt64Immediate::unsigned(65536),
        obligation: obligations[0],
        accepted_fact: facts[0],
    };
    addition.kind = SelectedInstructionKind::ExactAddI64 {
        obligation: obligations[1],
        accepted_fact: facts[1],
    };
    let class = immediate.operands[0].class;
    let region = [immediate, addition];
    let mut ranges = [None; 4];
    ranges[0] = operation_evidence::value_ranges::ValueRange::new(65536, 65536);
    let (selected, _) = RegionScratch::new(4)
        .optimize_pure_region(
            &region,
            RegionContext {
                known_flags: None,
                virtual_register_capacity: 4,
                total_uses: &[1, 2, 1, 1],
                known_consts: &[None; 4],
                entry_ranges: &ranges,
                entry_range_lanes: None,
                is_vec128: &[false; 4],
                banks: &[Some(crate::aegraph::RegFileClass::Gpr); 4],
                features: selected_instruction_analyses::AvailableFeatures::Aarch64(
                    target::Aarch64FeatureSet::BASELINE_AARCH64,
                ),
                emit_rows: &rows,
                model: &TargetCostModel::for_architecture(target.architecture),
                gpr64_class: class,
            },
            (&mut 2, &mut 4),
            &mut Vec::new(),
            #[cfg(feature = "dag-bytes")]
            None,
        )
        .expect("both demanded outputs must remain extractable");
    let tokens = |instructions: &[SelectedInstruction]| {
        let mut identities = instructions
            .iter()
            .filter_map(|instruction| {
                let (SelectedInstructionKind::ExactAddI64 {
                    obligation,
                    accepted_fact,
                }
                | SelectedInstructionKind::ExactAddI64Immediate {
                    obligation,
                    accepted_fact,
                    ..
                }) = instruction.kind
                else {
                    return None;
                };
                Some((
                    instruction.operands.last().unwrap().virtual_register.0,
                    obligation,
                    accepted_fact,
                ))
            })
            .collect::<Vec<_>>();
        identities.sort_unstable_by_key(|item| item.0);
        identities
    };
    assert_eq!(tokens(&selected), tokens(&region));
    assert_eq!(
        byte_cost::sequence_bytes(target.architecture, &selected),
        Some(8)
    );
    let mut changed = selected.clone();
    let SelectedInstructionKind::ExactAddI64 { accepted_fact, .. } = &mut changed[1].kind else {
        panic!("expected a register addition");
    };
    *accepted_fact = if *accepted_fact == facts[0] {
        facts[1]
    } else {
        facts[0]
    };
    assert_ne!(tokens(&changed), tokens(&region));
}

#[test]
fn exact_product_keeps_the_original_operation_values_and_obligation_after_fusion() {
    let mut facts = selected_instructions::SelectedPayloads::default();
    use selected_instructions::{SelectedInstructionProvenanceData, ShiftDirection, ShiftedAluOp};
    use semantic_vocabulary::{ObligationId, OperationId, ValueId};

    let target = NativeTarget::linux_arm64();
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
    let obligation = ObligationId::new(57).unwrap();
    let provenance = SelectedInstructionProvenance::from_data(SelectedInstructionProvenanceData {
        operations: vec![OperationId::new(42).unwrap()],
        values: [7, 8, 9]
            .map(|number| ValueId::new(number).unwrap())
            .to_vec(),
        obligations: vec![obligation],
        ..Default::default()
    });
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
    let literal = build(ENode::Const((-7i64) as u64), 1);
    let mut product = build(ENode::Mul(EClassId(0), EClassId(1)), 2);
    product.kind = SelectedInstructionKind::ExactMultiplyI64 {
        obligation,
        accepted_fact: facts
            .exact_facts
            .push(optimization_core::AcceptedObligationFactIdentity::from_bytes([39; 32])),
    };
    product.provenance = provenance.clone();
    let (mut function, environment, keys, class) =
        tests::build_single_block_fn(target, 1, 2, vec![literal, product], VirtualRegisterId(2));
    function.payloads = facts;
    assert!(optimize_function_aegraph(
        &mut function,
        &environment,
        &keys,
        class,
        None
    ));
    selected_instructions::verify_selected_function_invariants(&function).unwrap();
    let [row] = &function.blocks[0].instructions[..] else {
        panic!("expected a single shifted subtraction");
    };
    // The multiplication proof remains attached to the original operation.
    // It cannot authorize an exact subtraction of the shifted operand.
    assert_eq!(
        row.kind,
        SelectedInstructionKind::ShiftedAluI64 {
            op: ShiftedAluOp::Subtract,
            shift_kind: ShiftDirection::Left,
            shift: 3,
        }
    );
    assert_eq!(row.provenance, provenance);
}

#[test]
fn all_ones_xor_can_use_a_single_complement() {
    for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
        for (left, right) in [(0, 1), (1, 0)] {
            for mask in [u64::MAX, u64::MAX - 1] {
                let (before, after, rows) = optimize(
                    target,
                    &[
                        (ENode::Const(mask), 1),
                        (ENode::Xor(EClassId(left), EClassId(right)), 2),
                    ],
                    [1, 1, 1],
                    [None, Some(mask), None],
                );
                let complement = rows.len() == 1
                    && matches!(rows[0].kind, SelectedInstructionKind::BitwiseNotI64);
                assert_eq!(complement, mask == u64::MAX, "{target:?} {left} {mask}");
                if complement {
                    assert!(after < before);
                    assert_eq!(rows[0].operands[0].virtual_register, VirtualRegisterId(0));
                }
            }
        }
    }
}

#[test]
fn equal_left_and_right_shifts_extract_the_low_signed_or_unsigned_field() {
    for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
        for (width, signed, unsigned) in [
            (
                8,
                SelectedInstructionKind::SignExtendI8,
                SelectedInstructionKind::ZeroExtendU8,
            ),
            (
                16,
                SelectedInstructionKind::SignExtendI16,
                SelectedInstructionKind::ZeroExtendU16,
            ),
            (
                32,
                SelectedInstructionKind::SignExtendI32,
                SelectedInstructionKind::ZeroExtendU32,
            ),
        ] {
            let shift = 64 - width;
            for (outer, expected) in [
                (ENode::ShrSImm(EClassId(1), shift), signed),
                (ENode::ShrUImm(EClassId(1), shift), unsigned),
            ] {
                for inner in [shift, shift - 1] {
                    let (before, after, rows) = optimize(
                        target,
                        &[(ENode::ShlImm(EClassId(0), inner), 1), (outer, 2)],
                        [1, 1, 1],
                        [None; 3],
                    );
                    let direct = rows.len() == 1 && rows[0].kind == expected;
                    assert_eq!(direct, inner == shift, "{target:?} {outer:?} {inner}");
                    if direct {
                        assert!(after < before);
                        assert_eq!(rows[0].operands[0].virtual_register, VirtualRegisterId(0));
                    }
                }
            }
        }
    }
}

#[test]
fn an_outer_extension_can_bypass_only_preserved_low_bits() {
    let forms = [
        (
            ENode::Sext as fn(EClassId, u8) -> ENode,
            8,
            SelectedInstructionKind::SignExtendI8,
        ),
        (ENode::Sext, 16, SelectedInstructionKind::SignExtendI16),
        (ENode::Sext, 32, SelectedInstructionKind::SignExtendI32),
        (ENode::Zext, 8, SelectedInstructionKind::ZeroExtendU8),
        (ENode::Zext, 16, SelectedInstructionKind::ZeroExtendU16),
        (ENode::Zext, 32, SelectedInstructionKind::ZeroExtendU32),
    ];
    for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
        for (producer, inner, first_kind) in forms {
            for (consumer, outer, last_kind) in forms {
                let first = producer(EClassId(0), inner);
                let last = consumer(EClassId(1), outer);
                let (before, after, rows) =
                    optimize(target, &[(first, 1), (last, 2)], [1, 1, 1], [None; 3]);
                if outer <= inner {
                    assert_eq!(rows.len(), 1, "{target:?} {first:?} {last:?}");
                    assert!(after < before);
                    assert_eq!(rows[0].kind, last_kind);
                } else if rows.len() == 1 {
                    // The outer extension may be redundant. It cannot replace
                    // the inner extension and expose discarded bits.
                    assert_eq!(rows[0].kind, first_kind);
                }
            }
        }
    }
}

#[test]
fn a_scaled_index_must_fit_the_target_displacement_or_scale() {
    let target = NativeTarget::linux_x64();
    let scaled = |index, shift| ENode::AddShiftedLeft {
        base: EClassId(0),
        index: EClassId(index),
        shift,
    };
    for (index, eligible) in [(3, true), (1 << 29, false), (u64::MAX, true)] {
        let (before, after, rows) = optimize(
            target,
            &[(ENode::Const(index), 1), (scaled(1, 2), 2)],
            [1, 1, 1],
            [None, Some(index), None],
        );
        assert_eq!(rows.len() == 1, eligible, "{index}");
        if eligible {
            assert!(after < before);
            let displacement = index.wrapping_shl(2);
            let kind = rows[0].kind;
            assert!(
                matches!(kind, SelectedInstructionKind::WrappingAddI64Immediate { offset }
                    if offset as u64 == displacement)
                    || matches!(kind, SelectedInstructionKind::WrappingSubtractI64Immediate {
immediate,
} if immediate.into_integer_value()==IntegerValue::Unsigned(u128::from(displacement.wrapping_neg()))),
                "unexpected displacement in {kind:?}"
            );
            assert_eq!(rows[0].operands[0].virtual_register, VirtualRegisterId(0));
        }
    }
    for (inner, outer, eligible) in [(2, 1, true), (2, 2, false)] {
        let (before, after, rows) = optimize_with_range(
            target,
            &[
                (ENode::ShlImm(EClassId(1), inner), 2),
                (scaled(2, outer), 3),
            ],
            [1; 4],
            [None; 4],
            None,
        );
        assert_eq!(rows.len() == 1, eligible);
        if eligible {
            assert!(after < before);
            assert_eq!(
                rows[0].kind,
                SelectedInstructionKind::AddShiftedLeftI64 {
                    shift: inner + outer
                }
            );
            assert_eq!(rows[0].operands[1].virtual_register, VirtualRegisterId(1));
        }
    }
}

#[test]
fn untied_x86_left_shifts_can_avoid_a_copy_without_clobbering_live_flags() {
    let target = NativeTarget::linux_x64();
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
    let flags = &rows.mul_imm_key.unwrap().1.clobbers;
    assert!(!flags.is_empty());
    for shift in 1..=63 {
        for live in [false, true] {
            let caps = rows.rewrite_caps(if live { flags } else { &[] }, None);
            let mut graph = AeGraph::with_capacity(4);
            let input = graph.add(ENode::External(VirtualRegisterId(0)));
            let root = graph.add(ENode::ShlImm(input, shift));
            rewrites::saturate(&mut graph, caps, 3);
            let root = graph.find(root);
            let contains = |node| {
                graph
                    .class_nodes(root)
                    .iter()
                    .any(|&id| graph.node(id) == node)
            };
            assert!(contains(ENode::ShlImm(input, shift)));
            assert_eq!(contains(ENode::Add(input, input)), shift == 1);
            let products = graph.class_nodes(root).iter().filter_map(|&id| {
                let ENode::MulImm(source, factor) = graph.node(id) else {
                    return None;
                };
                Some((source, factor))
            });
            // Shifts must never rewrite into 3-cycle IMUL.
            assert_eq!(
                products.count(),
                0,
                "unexpected MulImm product for shift {shift} with live flags {live}"
            );
        }
        let (before, after, _) = optimize(
            target,
            &[(ENode::ShlImm(EClassId(0), shift), 1)],
            [1, 1, 0],
            [None; 3],
        );
        let expected = match shift {
            1 => 4,
            2 | 3 => 8,
            _ => 7,
        };
        assert_eq!(before, expected, "shift {shift}");
        assert_eq!(after, expected, "shift {shift}");
    }
}

#[test]
fn a_shared_shift_can_be_cheaper_than_folding_it_twice() {
    // Shift-by-1 lowers directly to `lea [x + x]` (4 bytes); shifts 2..=3 lower
    // to 3-operand `lea [0 + x*4|8]` (8 bytes) rather than 3-cycle `imul`, and
    // fold into `Const + AddShiftedLeft` (5 + 4 + 4 = 13 bytes) when profitable.
    for shift in 1..=3 {
        for offset in [1, 3, 19] {
            let nodes = [
                (ENode::ShlImm(EClassId(0), shift), 1),
                (ENode::AddImm(EClassId(1), offset), 2),
                (ENode::AddImm(EClassId(2), 1), 3),
            ];
            let (before, after, _) = optimize_with_range(
                NativeTarget::linux_x64(),
                &nodes,
                [1, 1, 2, 1],
                [None; 4],
                None,
            );
            assert_eq!(before, if shift == 1 { 12 } else { 16 });
            assert_eq!(
                after,
                if shift == 1 { 12 } else { 13 },
                "shift {shift}, offset {offset}"
            );
        }
    }
}

#[test]
fn an_escaping_product_can_supply_a_scaled_sum_without_a_second_scale() {
    // The compiler's three-output region exposed a second LEA computing
    // the odd part of 24 although the full product was already an output.
    for factor in [6, 10, 12, 18, 20, 24, 36, 40, 72] {
        for (left, right) in [(3, 1), (1, 3)] {
            let nodes = [
                (ENode::Const(factor), 2),
                (ENode::Mul(EClassId(0), EClassId(2)), 3),
                (ENode::Add(EClassId(left), EClassId(right)), 4),
                (ENode::Const(131072), 5),
            ];
            let (_, bytes, _) = optimize_with_range(
                NativeTarget::linux_x64(),
                &nodes,
                [1, 1, 1, 2, 1, 1],
                [None; 6],
                None,
            );
            // IMUL imm8, the ordinary add and the independent constant.
            assert_eq!(bytes, 13, "factor {factor}, sum {left} + {right}");
        }
    }
}

#[test]
fn an_immediate_can_release_a_threatened_input_before_an_output_copy() {
    // A copied input and a difference both have to be read before any
    // destination can reuse their homes. The add's last operand is known.
    for (left, right) in [(4, 5), (5, 4)] {
        let nodes = [
            (ENode::Sub(EClassId(1), EClassId(2)), 4),
            (ENode::Or(EClassId(3), EClassId(3)), 5),
            (ENode::Or(EClassId(0), EClassId(0)), 6),
            (ENode::Add(EClassId(left), EClassId(right)), 7),
        ];
        let (_, bytes, _) = optimize_with_range(
            NativeTarget::linux_x64(),
            &nodes,
            [2, 1, 1, 2, 1, 1, 1, 1],
            [None, None, None, Some(1), None, None, None, None],
            None,
        );
        assert_eq!(bytes, 13, "sum {left} + {right}");
    }
}

#[test]
fn a_late_fusion_must_not_force_saves_of_earlier_product_inputs() {
    // The product either escapes directly, or contributes to both
    // escaping arms. A final multiply-add would read its inputs again
    // after an output can overwrite them. Reuse the available product.
    for (first, second, left, right, join, outputs, minimum) in [
        (
            ENode::And(EClassId(0), EClassId(1)),
            ENode::Mul(EClassId(8), EClassId(7)),
            ENode::Or(EClassId(12), EClassId(5)),
            ENode::Or(EClassId(14), EClassId(6)),
            ENode::And(EClassId(15), EClassId(16)),
            &[9, 18][..],
            36,
        ),
        (
            ENode::Xor(EClassId(0), EClassId(1)),
            ENode::Add(EClassId(12), EClassId(12)),
            ENode::Mul(EClassId(12), EClassId(5)),
            ENode::Mul(EClassId(14), EClassId(6)),
            ENode::Add(EClassId(15), EClassId(16)),
            &[12, 14, 18][..],
            32,
        ),
    ] {
        let nodes = [
            (first, 8),
            (ENode::Mul(EClassId(8), EClassId(2)), 9),
            (ENode::Const(5), 10),
            (ENode::Mul(EClassId(9), EClassId(10)), 11),
            (ENode::Add(EClassId(3), EClassId(11)), 12),
            (second, 13),
            (ENode::Add(EClassId(4), EClassId(13)), 14),
            (left, 15),
            (right, 16),
            (join, 17),
            (ENode::Add(EClassId(17), EClassId(9)), 18),
        ];
        let mut uses = [0; 19];
        for (node, _) in nodes {
            let (children, count) = node.children();
            for child in &children[..count] {
                uses[child.0 as usize] += 1;
            }
        }
        for &output in outputs {
            uses[output] += 1;
        }
        let (before, after, _) =
            optimize_with_range(NativeTarget::linux_arm64(), &nodes, uses, [None; 19], None);
        assert_eq!((before, after), (44, minimum));
    }
}

#[test]
fn immediate_and_register_products_compete_across_literal_lifetimes() {
    for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
        for factor in [12, 20, 36, 24, 48, 72] {
            for (left, right) in [(0, 1), (1, 0)] {
                let product = (ENode::Mul(EClassId(left), EClassId(right)), 2);
                let literal = (ENode::Const(factor), 1);
                let product_bytes = if target.architecture == Architecture::X86_64 {
                    7
                } else {
                    4
                };
                let literal_bytes = if target.architecture == Architecture::X86_64 {
                    5
                } else {
                    4
                };
                let (before, after, _) =
                    optimize(target, &[product], [1; 3], [None, Some(factor), None]);
                assert_eq!((before, after), (product_bytes, 4), "{target:?} {factor}");
                let (before, after, _) =
                    optimize(target, &[literal, product], [1, 2, 1], [None; 3]);
                assert_eq!(before, literal_bytes + product_bytes);
                assert_eq!(after, literal_bytes + 4, "{target:?} {factor}");
                let (_, after, _) = optimize(target, &[literal, product], [1; 3], [None; 3]);
                let minimum = if target.architecture == Architecture::X86_64 {
                    4
                } else {
                    8
                };
                assert_eq!(after, minimum, "{target:?} {factor}");
            }
        }
    }
}

#[test]
fn a_two_byte_identity_can_be_cheaper_than_materializing_a_copy() {
    let target = NativeTarget::linux_x64();
    let (before, after, output) = optimize_with_range(
        target,
        &[(ENode::Zext(EClassId(0), 32), 2)],
        [1, 0, 1],
        [None; 3],
        operation_evidence::value_ranges::ValueRange::new(0, 255),
    );
    assert_eq!((before, after), (2, 2));
    assert_eq!(output[0].kind, SelectedInstructionKind::ZeroExtendU32);
}

#[test]
fn partially_priced_plans_keep_all_legal_choices() {
    let model = TargetCostModel::for_architecture(Architecture::X86_64);
    let mut graph = AeGraph::with_capacity(4);
    let input = graph.add(ENode::External(VirtualRegisterId(0)));
    let constant = graph.add(ENode::Const(3));
    let root = graph.add(ENode::Mul(input, constant));
    let shifted = ENode::AddShiftedLeft {
        base: input,
        index: input,
        shift: 1,
    };
    assert!(graph.add_equivalent(root, shifted));
    let plan = DpExtraction::solve_legal_roots(
        &graph,
        &model,
        &[root],
        |_| true,
        |node| (node != shifted).then_some(1),
    )
    .unwrap();
    assert_eq!(
        graph.node(plan.class_cost(&graph, root).unwrap().best_node),
        shifted
    );
}

#[test]
fn low_masks_charge_for_the_zero_extending_copy_and_immediate() {
    for (width, expected) in [(1, 5), (7, 5), (9, 8), (15, 8), (17, 8), (31, 8)] {
        let (before, after, _) = optimize(
            NativeTarget::linux_x64(),
            &[(ENode::AndMask(EClassId(0), width), 2)],
            [1, 0, 1],
            [None; 3],
        );
        assert_eq!((before, after), (expected, expected), "width {width}");
    }
}

#[test]
fn arm_extracts_unshifted_source_bits_before_sign_fill() {
    let arm = NativeTarget::linux_arm64();
    for (shift, width) in [
        (1, 1),
        (3, 12),
        (8, 8),
        (16, 16),
        (23, 8),
        (31, 32),
        (52, 11),
    ] {
        let input = EClassId(0);
        let shifted = EClassId(1);
        for right in [ENode::ShrUImm(input, shift), ENode::ShrSImm(input, shift)] {
            let mut projections = vec![ENode::AndMask(shifted, width)];
            if matches!(width, 8 | 16 | 32) {
                projections.push(ENode::Zext(shifted, width));
            }
            for projection in projections {
                let (before, after, output) =
                    optimize(arm, &[(right, 1), (projection, 2)], [1, 1, 1], [None; 3]);
                assert_eq!((before, after), (8, 4), "shift {shift}, width {width}");
                assert_eq!(output.len(), 1);
                assert_eq!(
                    output[0].kind,
                    SelectedInstructionKind::ExtractBitsU64 { shift, width }
                );
                assert_eq!(output[0].operands[0].virtual_register, VirtualRegisterId(0));
                assert_eq!(output[0].operands[1].virtual_register, VirtualRegisterId(2));
            }
        }
    }
    // A signed shift by 57 duplicates the sign bit into the eighth result
    // bit. Reading eight bits from bit 57 would cross the source boundary.
    let (before, after, output) = optimize(
        arm,
        &[
            (ENode::ShrSImm(EClassId(0), 57), 1),
            (ENode::Zext(EClassId(1), 8), 2),
        ],
        [1, 1, 1],
        [None; 3],
    );
    assert_eq!((before, after), (8, 8));
    assert!(
        !output
            .iter()
            .any(|row| matches!(row.kind, SelectedInstructionKind::ExtractBitsU64 { .. }))
    );
}

#[test]
fn extracting_a_field_cannot_discard_a_separately_live_shift() {
    let nodes = [
        (ENode::ShrUImm(EClassId(0), 8), 1),
        (ENode::Zext(EClassId(1), 8), 2),
    ];
    let (before, after, output) =
        optimize(NativeTarget::linux_arm64(), &nodes, [1, 2, 1], [None; 3]);
    assert_eq!((before, after), (8, 8));
    assert!(output.iter().any(|row| matches!(
        row.kind,
        SelectedInstructionKind::ShiftRightU64Immediate { shift: 8 }
    ) && row.operands[1].virtual_register == VirtualRegisterId(1)));
    let (_, _, output) = optimize(NativeTarget::linux_x64(), &nodes, [1, 1, 1], [None; 3]);
    assert!(
        !output
            .iter()
            .any(|row| matches!(row.kind, SelectedInstructionKind::ExtractBitsU64 { .. }))
    );
}

#[test]
fn shared_shift_with_two_distinct_fields_can_be_eliminated() {
    // (value >> 9) & 7 and (value >> 9) & 31 are separate outputs.
    // A single-use peephole cannot consume the shared shift.
    let (before, after, output) = optimize_with_range(
        NativeTarget::linux_arm64(),
        &[
            (ENode::ShrUImm(EClassId(0), 9), 1),
            (ENode::AndMask(EClassId(1), 3), 2),
            (ENode::AndMask(EClassId(1), 5), 3),
            // This independent output keeps the input available until
            // both projections are written, so neither needs a copy.
            (ENode::Not(EClassId(0)), 4),
        ],
        [2, 2, 1, 1, 1],
        [None; 5],
        None,
    );
    assert_eq!((before, after), (16, 12));
    assert_eq!(output.len(), 3);
    for (destination, width) in [(2, 3), (3, 5)] {
        assert!(output.iter().any(|row| row.kind
            == SelectedInstructionKind::ExtractBitsU64 { shift: 9, width }
            && row.operands[0].virtual_register == VirtualRegisterId(0)
            && row.operands[1].virtual_register == VirtualRegisterId(destination)));
    }
}

#[test]
fn unsigned_field_admission_tracks_target_and_source_bounds() {
    let input = EClassId(0);
    for target in [NativeTarget::linux_arm64(), NativeTarget::linux_x64()] {
        let environment = baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
        for (shift, width, valid) in [
            (1, 63, true),
            (63, 1, true),
            (0, 1, false),
            (63, 2, false),
            (1, 0, false),
            (255, 255, false),
        ] {
            let node = ENode::ExtractBits(input, shift, width);
            let legal = valid && target.architecture == Architecture::Aarch64;
            assert_eq!(rows.can_emit_node(node, &[]), legal);
            let built = rows.build_instruction(
                node,
                VirtualRegisterId(1),
                SelectedInstructionId(0),
                SelectedInstructionProvenance::default(),
                |_| Some(VirtualRegisterId(0)),
            );
            assert_eq!(built.is_some(), legal);
        }
    }
    let mut graph = AeGraph::with_capacity(4);
    let external = graph.add(ENode::External(VirtualRegisterId(0)));
    let shifted = graph.add(ENode::ShrUImm(external, 4));
    let root = graph.add(ENode::AndMask(shifted, 7));
    let target = NativeTarget::linux_arm64();
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
    let mut unavailable = rows.rewrite_caps(&[], None);
    unavailable.can_introduce_shift_or_mask = false;
    rewrites::saturate(&mut graph, unavailable, 3);
    let root = graph.find(root);
    assert!(
        !graph
            .class_nodes(root)
            .iter()
            .any(|&id| matches!(graph.node(id), ENode::ExtractBits(..)))
    );
}

#[test]
fn unsigned_field_range_is_monotone_only_within_the_same_period() {
    use operation_evidence::value_ranges::ValueRange;
    assert_eq!(
        egraph::extracted_range(ValueRange::new(0x1210, 0x123f), 4, 4),
        ValueRange::new(1, 3)
    );
    assert_eq!(
        egraph::extracted_range(ValueRange::new(0x12f0, 0x130f), 4, 4),
        ValueRange::new(0, 15)
    );
    assert_eq!(
        egraph::extracted_range(ValueRange::new(-1, -1), 63, 1),
        ValueRange::new(1, 1)
    );
    assert_eq!(egraph::extracted_range(None, 63, 2), None);
}

#[test]
fn equal_cycle_masks_can_use_shorter_extensions() {
    for width in [8, 16] {
        let (before, after, output) = optimize(
            NativeTarget::linux_x64(),
            &[(ENode::AndMask(EClassId(0), width), 2)],
            [1, 0, 1],
            [None; 3],
        );
        assert_eq!((before, after), (8, 3));
        let extension = if width == 8 {
            SelectedInstructionKind::ZeroExtendU8
        } else {
            SelectedInstructionKind::ZeroExtendU16
        };
        assert_eq!(output[0].kind, extension);
    }
}
