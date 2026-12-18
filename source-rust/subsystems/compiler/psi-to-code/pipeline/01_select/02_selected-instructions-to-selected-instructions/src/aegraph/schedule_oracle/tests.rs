// Exhaustive forward-order enumerator that cross-checks `schedule_oracle`'s
// backward branch-and-bound solver across all tile assignments and issue orders.
use super::*;

fn orders(tiles: &[Tile], pending: u16, prefix: &mut Vec<usize>, visit: &mut impl FnMut(&[usize])) {
    if pending == 0 {
        visit(prefix);
        return;
    }
    for (class, tile) in tiles.iter().enumerate() {
        let bit = 1 << class;
        if pending & bit != 0 && tile.inputs & pending == 0 {
            prefix.push(class);
            orders(tiles, pending ^ bit, prefix, visit);
            prefix.pop();
        }
    }
}

// Use explicit lifetime intervals, including external inputs at the entry cut.
// A final read frees a register in time for the result of that instruction.
fn evaluate(
    problem: &Problem,
    model: &TargetCostModel,
    tiles: &[Tile],
    order: &[usize],
) -> [(u32, u32); 2] {
    let mut produced = [0; u16::BITS as usize];
    let mut last_read = produced;
    let mut ready = [0; u16::BITS as usize];
    let mut clock = 0;
    let mut bytes = 0;
    for (position, &class) in order.iter().enumerate() {
        let tile = tiles[class];
        for (input, &finish) in ready.iter().enumerate() {
            if tile.inputs & (1 << input) != 0 {
                last_read[input] = position + 1;
                clock = clock.max(finish);
            }
        }
        produced[class] = position + 1;
        ready[class] = clock + tile.latency;
        clock += tile.spacing;
        bytes += tile.bytes;
    }
    let mut scalar_peak = 0;
    let mut vector_peak = 0;
    for cut in 0..=order.len() {
        let mut live = problem.roots;
        for (class, &birth) in produced.iter().enumerate() {
            if birth > cut {
                live &= !(1 << class);
            } else if last_read[class] > cut {
                live |= 1 << class;
            }
        }
        scalar_peak = scalar_peak.max((live & !problem.vectors).count_ones());
        vector_peak = vector_peak.max((live & problem.vectors).count_ones());
    }
    let scalar_spills = scalar_peak.saturating_sub(u32::from(model.target_reg_budget));
    let vector_spills = vector_peak.saturating_sub(u32::from(model.target_vec_reg_budget));
    let penalty = scalar_spills * model.spill_penalty_per_reg
        + vector_spills * model.vec_spill_penalty_per_reg;
    let makespan = ready.into_iter().fold(clock, u32::max);
    let mut work = [0u32; 2];
    for &class in order {
        let tile = tiles[class];
        work[usize::from(tile.integer_product)] += tile.spacing;
    }
    [
        (makespan + 4 * penalty, bytes),
        (work[0].max(work[1]) + 4 * penalty, bytes),
    ]
}

fn check(problem: &Problem, model: &TargetCostModel) {
    let solutions = problem.solve(model, 100_000).expect("tiny graph must fit");
    let assignments: usize = problem.choices.iter().map(Vec::len).product();
    let mut best = [(u32::MAX, u32::MAX); 2];
    let mut witnessed = [false; 2];
    for mut assignment in 0..assignments {
        let tiles: Vec<_> = problem
            .choices
            .iter()
            .map(|domain| {
                let tile = domain[assignment % domain.len()];
                assignment /= domain.len();
                tile
            })
            .collect();
        // Class numbers in these fixtures are topological. Ignore unused
        // producers, including the product when both consumers fuse it.
        let mut needed = problem.roots;
        let mut pending = 0;
        for (class, tile) in tiles.iter().enumerate().rev() {
            if needed & (1 << class) != 0 {
                needed |= tile.inputs;
                if tile.bytes != 0 {
                    pending |= 1 << class;
                }
            }
        }
        orders(&tiles, pending, &mut Vec::new(), &mut |order| {
            let score = evaluate(problem, model, &tiles, order);
            for (index, solution) in [&solutions.for_latency, &solutions.for_throughput]
                .into_iter()
                .enumerate()
            {
                best[index] = best[index].min(score[index]);
                if order
                    .iter()
                    .map(|&class| tiles[class].id)
                    .eq(solution.order.iter().copied())
                {
                    assert_eq!(score, [solution.latency, solution.throughput]);
                    witnessed[index] = true;
                }
            }
        });
    }
    assert_eq!(
        witnessed,
        [true, true],
        "missing legal schedule: {solutions:?}"
    );
    assert_eq!(
        [
            solutions.for_latency.latency,
            solutions.for_throughput.throughput
        ],
        best,
        "roots={:#x}, vectors={:#x}, tiles={:?}",
        problem.roots,
        problem.vectors,
        problem.choices
    );
}

#[test]
fn forward_enumeration_checks_shared_fusions_and_both_register_banks() {
    let mut model = TargetCostModel::for_architecture(target::Architecture::Aarch64);
    for (scalar_slots, vector_slots) in [(24, 24), (1, 2), (2, 1), (1, 1)] {
        model.target_reg_budget = scalar_slots;
        model.target_vec_reg_budget = vector_slots;
        for variant in 0..64 {
            let mut next_id = 0;
            let mut tile = |inputs, latency, spacing, bytes| {
                let id = ENodeId(next_id);
                next_id += 1;
                Tile {
                    id,
                    integer_product: matches!(id.0, 3 | 5 | 7),
                    inputs,
                    latency,
                    spacing,
                    bytes,
                }
            };
            let left = 1;
            let right = 2;
            let bias = 4;
            let product = 8;
            let first_sum = 16;
            let second_sum = 32;
            let side = 64;
            let joined = 128;
            let product_latency = if variant & 1 == 0 { 12 } else { 4 };
            let fused_spacing = if variant & 2 == 0 { 2 } else { 12 };
            let choices = vec![
                vec![tile(0, 0, 0, 0)],
                vec![tile(0, 0, 0, 0)],
                vec![tile(0, 0, 0, 0)],
                vec![tile(left | right, product_latency, 2, 4)],
                vec![
                    tile(product | bias, 4, 1, 4),
                    tile(left | right | bias, 12, fused_spacing, 4),
                ],
                vec![
                    tile(product | left, 4, 1, 4),
                    tile(left | right, 12, fused_spacing, 4),
                ],
                vec![tile(right | bias, 8, 1, 4)],
                vec![tile(first_sum | second_sum, 4, 1, 4)],
            ];
            let mut roots = if variant & 4 == 0 {
                joined
            } else {
                first_sum | second_sum
            };
            if variant & 8 != 0 {
                roots |= side;
            }
            if variant & 16 != 0 {
                roots |= product;
            }
            if variant & 32 != 0 {
                // An input stays live, and the first sum can also escape
                // independently even if another root still consumes it.
                roots |= right | first_sum;
            }
            let mut problem = Problem {
                choices,
                roots,
                vectors: 0,
            };
            for vectors in [0, 255, left | right | product, bias | side] {
                problem.vectors = vectors;
                check(&problem, &model);
            }
        }
    }
}
