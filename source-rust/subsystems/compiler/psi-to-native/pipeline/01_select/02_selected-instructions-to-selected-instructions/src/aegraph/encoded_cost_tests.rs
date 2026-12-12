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

fn optimize_with_range(
    target: NativeTarget,
    nodes: &[(ENode, u32)],
    uses: [u32; 3],
    known: [Option<u64>; 3],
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
    let mut next_register = 3;
    let mut scratch = Vec::new();
    let proposal = optimize_pure_region(
        &region,
        None,
        3,
        &uses,
        &known,
        &[input_range, None, None],
        &[false; 3],
        &rows,
        &TargetCostModel::for_architecture(target.architecture),
        class,
        &mut next_instruction,
        &mut next_register,
        &mut scratch,
        &mut RegionScratch::new(3),
        #[cfg(feature = "dag-profile")]
        None,
        #[cfg(feature = "dag-bytes")]
        None,
    );
    let output = match proposal {
        Some((instructions, _)) => instructions,
        None => {
            assert_eq!(next_instruction, region.len() as u32);
            assert_eq!(next_register, 3);
            assert!(scratch.is_empty());
            region
        }
    };
    let after = byte_cost::sequence_bytes(target.architecture, &output).unwrap();
    (before, after, output)
}

#[test]
fn available_and_demanded_multipliers_change_the_cheapest_cover() {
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
                assert_eq!(
                    (before, after),
                    (product_bytes, product_bytes),
                    "{target:?} {factor}"
                );
                let (before, after, _) =
                    optimize(target, &[literal, product], [1, 2, 1], [None; 3]);
                assert_eq!(before, literal_bytes + product_bytes);
                assert_eq!(after, before, "{target:?} {factor}");
                let (_, after, _) = optimize(target, &[literal, product], [1; 3], [None; 3]);
                let minimum = if target.architecture == Architecture::X86_64 {
                    11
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
fn equal_cycle_masks_can_use_shorter_extensions() {
    for width in [8, 16] {
        let (before, after, output) = optimize(
            NativeTarget::linux_x64(),
            &[(ENode::AndMask(EClassId(0), width), 2)],
            [1, 0, 1],
            [None; 3],
        );
        assert_eq!((before, after), (10, 3));
        assert!(matches!(
            output[0].kind,
            SelectedInstructionKind::ZeroExtendU8 | SelectedInstructionKind::ZeroExtendU16
        ));
    }
}
