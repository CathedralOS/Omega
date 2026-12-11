//! Exhaustive reference for tiny scalar graphs. Choose one node per reachable
//! class. Never consult the DP table, estimated sharing or production scheduler
//! to compute the optimum. The fixtures fit in registers and need no copies.
use super::*;
use register_environment::baseline_target_register_environment;
use target::NativeTarget;

#[test]
fn a_rejoined_diamond_emits_one_product_and_two_adds() {
    use selected_instructions::SelectedInstructionKind::*;
    let target = NativeTarget::macos_arm64();
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    // Two separately computed products become one class during graph construction.
    let instructions = [
        (WrappingMultiplyI64, keys.multiply_i64, [0, 1, 4]),
        (WrappingMultiplyI64, keys.multiply_i64, [0, 1, 5]),
        (WrappingAddI64, keys.add_i64, [4, 2, 6]),
        (WrappingAddI64, keys.add_i64, [5, 3, 7]),
        (BitwiseXorI64, keys.subtract_i64, [6, 7, 8]),
    ]
    .into_iter()
    .enumerate()
    .map(|(index, (kind, constraint, registers))| {
        let row = environment.constraint(constraint).unwrap();
        SelectedInstruction {
            id: SelectedInstructionId(index as u32),
            kind,
            constraint,
            operands: make_operands(row, &registers.map(VirtualRegisterId)),
            implicit_uses: row.implicit_uses.clone(),
            implicit_defs: row.implicit_defs.clone(),
            clobbers: row.clobbers.clone(),
            provenance: SelectedInstructionProvenance::default(),
        }
    })
    .collect();
    let (mut function, environment, keys, class) =
        super::tests::build_single_block_fn(target, 4, 5, instructions, VirtualRegisterId(8));
    assert!(optimize_function_aegraph(
        &mut function,
        &environment,
        &keys,
        class,
        None
    ));
    selected_instructions::verify_selected_function_invariants(&function).unwrap();
    let kinds = function.blocks[0]
        .instructions
        .iter()
        .map(|instruction| &instruction.kind)
        .collect::<Vec<_>>();
    assert_eq!(
        kinds,
        [
            &WrappingMultiplyI64,
            &WrappingAddI64,
            &WrappingAddI64,
            &BitwiseXorI64
        ]
    );
}

fn optimum(graph: &AeGraph, model: &TargetCostModel, roots: &[EClassId]) -> u32 {
    fn visit(graph: &AeGraph, model: &TargetCostModel, order: &[EClassId], needed: &[bool]) -> u32 {
        let Some((&class, rest)) = order.split_last() else {
            return 0;
        };
        if !needed[class.0 as usize] {
            return visit(graph, model, rest, needed);
        }
        graph
            .class_nodes(class)
            .iter()
            .map(|&node_id| {
                let node = graph.node(node_id);
                let (children, count) = node.children();
                let mut next = needed.to_vec();
                for &child in &children[..count] {
                    next[graph.find_const(child).0 as usize] = true;
                }
                model.node_latency(node) + visit(graph, model, rest, &next)
            })
            .min()
            .unwrap()
    }
    let order = graph.topological_order();
    assert!(order.len() <= 32);
    assert!(
        order
            .iter()
            .try_fold(1usize, |choices, &class| choices
                .checked_mul(graph.class_nodes(class).len()))
            .is_some_and(|count| count <= 4096)
    );
    let mut needed = vec![false; graph.class_count()];
    for &root in roots {
        needed[graph.find_const(root).0 as usize] = true;
    }
    visit(graph, model, &order, &needed)
}

fn example(
    target: NativeTarget,
    products: u32,
    shifts: u32,
    join: bool,
) -> (AeGraph, Vec<EClassId>) {
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
    let mut graph = AeGraph::with_capacity(32);
    let input = |graph: &mut AeGraph| {
        let register = VirtualRegisterId(graph.class_count() as u32);
        graph.add(ENode::External(register))
    };
    let mut roots = Vec::new();
    if products > 0 {
        let left = input(&mut graph);
        let right = input(&mut graph);
        let product = graph.add(ENode::Mul(left, right));
        for _ in 0..products {
            let bias = input(&mut graph);
            roots.push(graph.add(ENode::Add(product, bias)));
        }
    }
    if shifts > 0 {
        let index = input(&mut graph);
        let shifted = graph.add(ENode::ShlImm(index, 3));
        for _ in 0..shifts {
            let base = input(&mut graph);
            roots.push(graph.add(ENode::Add(shifted, base)));
        }
    }
    if join {
        let result = roots
            .into_iter()
            .reduce(|left, right| graph.add(ENode::Xor(left, right)))
            .unwrap();
        roots = vec![result];
    }
    rewrites::saturate(
        &mut graph,
        rows.rewrite_caps(&[], None),
        MAX_SATURATION_ITERS,
    );
    (graph, roots)
}

fn score(
    graph: &AeGraph,
    model: &TargetCostModel,
    roots: &[EClassId],
    plan: &DpExtraction,
) -> (u32, u32, usize) {
    let mut depths = vec![0; graph.class_count()];
    let mut work = 0;
    let mut count = 0;
    for class in plan.schedule_roots(graph, roots) {
        let node = graph.node(plan.class_cost(graph, class).unwrap().best_node);
        let latency = model.node_latency(node);
        let (children, arity) = node.children();
        depths[class.0 as usize] = latency
            + children[..arity]
                .iter()
                .map(|&child| depths[graph.find_const(child).0 as usize])
                .max()
                .unwrap_or(0);
        work += latency;
        count += usize::from(latency != 0);
    }
    (work, depths.into_iter().max().unwrap(), count)
}

#[test]
fn shared_product_survives_a_single_output_and_independent_shift_folding() {
    let model = TargetCostModel::for_architecture(Architecture::Aarch64);
    for (shifts, join, expected) in [(0, true, (6, 5, 4)), (2, false, (7, 4, 5))] {
        let (graph, roots) = example(NativeTarget::macos_arm64(), 2, shifts, join);
        let plan = DpExtraction::solve_roots(&graph, &model, &roots);
        assert_eq!(optimum(&graph, &model, &roots), expected.0);
        assert_eq!(score(&graph, &model, &roots, &plan), expected);
    }
}

#[test]
fn compare_small_rewritten_graphs_to_exhaustive_selection() {
    let mut failures = Vec::new();
    for target in [NativeTarget::macos_arm64(), NativeTarget::linux_x64()] {
        let model = TargetCostModel::for_architecture(target.architecture);
        let mut cases = 0;
        let mut misses = 0;
        let mut gap = 0;
        for products in 0..=3 {
            for shifts in 0..=3 {
                for join in [false, true] {
                    if products + shifts <= u32::from(join) {
                        continue;
                    }
                    let (graph, roots) = example(target, products, shifts, join);
                    let best = optimum(&graph, &model, &roots);
                    let plan = DpExtraction::solve_roots(&graph, &model, &roots);
                    let actual = score(&graph, &model, &roots, &plan).0;
                    assert!(actual >= best);
                    cases += 1;
                    misses += usize::from(actual > best);
                    gap += actual - best;
                    if actual != best {
                        failures.push((target.architecture, products, shifts, join, actual, best));
                    }
                }
            }
        }
        eprintln!(
            "{:?}: {cases} examples, {misses} misses, total excess {gap}",
            target.architecture
        );
        assert_eq!(cases, 28);
    }
    assert!(
        failures.is_empty(),
        "(architecture, products, shifts, join, actual, optimum): {failures:?}"
    );
}
