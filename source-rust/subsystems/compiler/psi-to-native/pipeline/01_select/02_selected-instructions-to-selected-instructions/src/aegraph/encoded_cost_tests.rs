//! Code size depends on the complete region, including other users of a
//! multiplier, canonical operand identity and any output copies.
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
    let proposal = optimize_pure_region(
        &region,
        None,
        REGISTERS,
        &uses,
        &known,
        &ranges,
        &[false; REGISTERS],
        &rows,
        &TargetCostModel::for_architecture(target.architecture),
        class,
        &mut next_instruction,
        &mut next_register,
        &mut scratch,
        &mut RegionScratch::new(REGISTERS),
        #[cfg(feature = "dag-profile")]
        None,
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
fn untied_x86_left_shifts_can_avoid_a_copy_without_clobbering_live_flags() {
    let target = NativeTarget::linux_x64();
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
    let flags = &rows.mul_imm_key.unwrap().1.clobbers;
    assert!(!flags.is_empty());
    for shift in [1, 2, 3, 4, 5, 6, 7, 30, 31, 63] {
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
            let product = graph.class_nodes(root).iter().find_map(|&id| {
                let ENode::MulImm(source, factor) = graph.node(id) else {
                    return None;
                };
                (source == input).then_some(factor)
            });
            assert_eq!(product, (!live && shift <= 30).then(|| 1i32 << shift));
        }
        let (before, after, _) = optimize(
            target,
            &[(ENode::ShlImm(EClassId(0), shift), 1)],
            [1, 1, 0],
            [None; 3],
        );
        assert_eq!(before, if shift == 1 { 6 } else { 7 });
        assert_eq!(after, if shift <= 6 { 4 } else { 7 }, "shift {shift}");
    }
}

#[test]
fn a_shared_shift_can_be_cheaper_than_folding_it_twice() {
    // All three results can use four-byte forms. Reusing the untied
    // product beats folding the shift into an address plus a literal.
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
            assert_eq!(before, if shift == 1 { 14 } else { 15 });
            assert_eq!(after, 12, "shift {shift}, offset {offset}");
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
