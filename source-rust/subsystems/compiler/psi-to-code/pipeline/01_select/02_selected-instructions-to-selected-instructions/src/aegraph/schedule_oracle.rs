// Exact pre-placement schedule oracle for small pure expression graphs
// (`<= CLASS_LIMIT` classes, `<= NODE_LIMIT` nodes). We search backward from
// demanded roots to definitions, selecting each producer's tile and issue
// position together in quarter-cycle distances while tracking scalar and vector
// peak register pressure and separating integer-product vs. other throughput
// budgets. Incomparable suffixes are pruned by Pareto dominance in a flat
// intrusive `u32` frontier arena keyed by the low bits of the pending bitmask.

// Scope boundary: this oracle runs only in tests and opt-in `dag-profile` runs
// (`OMEGA_DAG_SCHEDULE_ORACLE=1`). It never emits a production plan, does not
// model physical execution-port assignment, and propagates `work_limit`
// exhaustion even when an incumbent exists so it never certifies a partial
// search as optimal.

// Provenance: independent forward-enumeration verification over all tile
// assignments and issue orders lives in `schedule_oracle/tests.rs`.

use super::{
    AeGraph, DpExtraction, EClassId, ENode, EmitRows, RegFileClass, TargetCostModel, byte_cost,
    egraph::ENodeId,
};

#[cfg(test)]
mod tests;

const CLASS_LIMIT: usize = 16;
const NODE_LIMIT: usize = 128;
const WORK_LIMIT: usize = 32_768;

#[derive(Clone, Copy, Debug)]
struct Tile {
    id: ENodeId,
    inputs: u16,  // Bitmask of topological class positions consumed by this tile.
    latency: u32, // Result latency in quarter-cycles (`cost.latency * 4`).
    spacing: u32, // Reciprocal throughput in quarter-cycles (`cycles_per_issue_quarter_cycles`).
    integer_product: bool, // True for `Mul`/`MulImm`/`Madd`, billed to the multiply budget.
    bytes: u32,   // Encoded byte size (`0` iff external live-in).
}

struct Problem {
    choices: Vec<Vec<Tile>>, // Legal tiles per topological class index.
    roots: u16,              // Bitmask of live-out root classes.
    vectors: u16,            // Bitmask of classes living in `RegFileClass::Vec128`.
}

#[derive(Debug)]
struct Solution {
    latency: (u32, u32),
    throughput: (u32, u32),
    order: Vec<ENodeId>,
    peak: [u32; 2],
}

#[derive(Debug)]
struct Optima {
    for_latency: Solution,
    for_throughput: Solution,
}

#[derive(Clone, Copy, Default)]
struct State {
    // A class already defined in the suffix cannot be redefined or read
    // by an earlier instruction. Each pending class needs one definition.
    defined: u16,                 // Classes already placed in the scheduled suffix.
    pending: u16, // Classes currently live at the frontier (need a producer or live-in).
    consumer: [u32; CLASS_LIMIT], // Earliest consumer issue distance (quarter-cycles from exit) per class.
    distance: u32,                // Current frontier distance from exit in quarter-cycles.
    product_work: u32,            // Cumulative multiply-unit spacing in quarter-cycles.
    other_work: u32,              // Cumulative non-multiply spacing in quarter-cycles.
    bytes: u32,                   // Cumulative encoded bytes in the suffix.
    peak: [u32; 2], // `[scalar_peak, vector_peak]` live register counts observed so far.
}

fn indices(mut mask: u16) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let index = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        Some(index)
    })
}

impl State {
    fn observe(&mut self, vectors: u16) {
        // Dying inputs may donate their registers to a result. Measure both
        // banks at each cut, including live-ins at entry and outputs at exit.
        self.peak[0] = self.peak[0].max((self.pending & !vectors).count_ones());
        self.peak[1] = self.peak[1].max((self.pending & vectors).count_ones());
    }

    fn prepend(mut self, class: usize, tile: Tile, vectors: u16) -> Option<Self> {
        let bit = 1u16 << class;
        if self.pending & bit == 0 || tile.inputs & (self.defined | bit) != 0 {
            return None;
        }
        // A start must precede the next issue by its spacing and every
        // consumer by the result latency. There is no benefit to waiting
        // longer with this fixed suffix and nonnegative costs.
        self.distance = (self.distance + tile.spacing).max(self.consumer[class] + tile.latency);
        // Model a stream of independent invocations separately. Integer
        // products compete for multiply capacity, while other operations
        // have a separate budget. Physical port assignment is out of scope.
        if tile.integer_product {
            self.product_work += tile.spacing;
        } else {
            self.other_work += tile.spacing;
        }
        self.bytes += tile.bytes;
        self.defined |= bit;
        self.pending = (self.pending & !bit) | tile.inputs;
        for input in indices(tile.inputs) {
            self.consumer[input] = self.distance;
        }
        self.observe(vectors);
        Some(self)
    }

    fn scores(self, model: &TargetCostModel) -> [(u32, u32); 2] {
        let scalar = self.peak[0].saturating_sub(u32::from(model.target_reg_budget));
        let vector = self.peak[1].saturating_sub(u32::from(model.target_vec_reg_budget));
        let penalty =
            scalar * model.spill_penalty_per_reg + vector * model.vec_spill_penalty_per_reg;
        [
            (self.distance + 4 * penalty, self.bytes),
            (
                self.product_work.max(self.other_work) + 4 * penalty,
                self.bytes,
            ),
        ]
    }

    fn dominates(&self, other: &Self) -> bool {
        // Equal pending and defined sets admit identical prefixes. Keep
        // incomparable deadlines: a shorter suffix alone is insufficient.
        self.defined == other.defined
            && self.pending == other.pending
            && self.distance <= other.distance
            && self.product_work <= other.product_work
            && self.other_work <= other.other_work
            && self.bytes <= other.bytes
            && self.peak[0] <= other.peak[0]
            && self.peak[1] <= other.peak[1]
            && indices(self.pending).all(|index| self.consumer[index] <= other.consumer[index])
    }
}

const NONE_FRONTIER: u32 = u32::MAX;

#[derive(Clone, Copy)]
struct FrontierNode {
    state: State,
    next: u32,
}

struct Search<'a> {
    problem: &'a Problem,
    model: &'a TargetCostModel,
    external: u16,
    remaining: usize,
    // Index by the low bits of the pending set into a flat intrusive u32 arena.
    // Check the full state before pruning, including all pending bits when > 10.
    bucket_head: Vec<u32>,
    bucket_len: Vec<u32>,
    frontier_nodes: Vec<FrontierNode>,
    suffix: Vec<ENodeId>,
    best: Option<Optima>,
}

impl Search<'_> {
    fn visit(&mut self, state: State) -> Result<(), &'static str> {
        let bucket = state.pending as usize % self.bucket_head.len();
        let len = self.bucket_len[bucket] as usize;
        self.remaining = self.remaining.checked_sub(1 + len).ok_or("work_limit")?;
        let mut current = self.bucket_head[bucket];
        while current != NONE_FRONTIER {
            let node = &self.frontier_nodes[current as usize];
            if node.state.dominates(&state) {
                return Ok(());
            }
            current = node.next;
        }
        // Unlink any frontier states dominated by the new state in place.
        let mut prev = NONE_FRONTIER;
        let mut current = self.bucket_head[bucket];
        while current != NONE_FRONTIER {
            let next = self.frontier_nodes[current as usize].next;
            if state.dominates(&self.frontier_nodes[current as usize].state) {
                if prev == NONE_FRONTIER {
                    self.bucket_head[bucket] = next;
                } else {
                    self.frontier_nodes[prev as usize].next = next;
                }
                self.bucket_len[bucket] -= 1;
            } else {
                prev = current;
            }
            current = next;
        }
        let new_index = self.frontier_nodes.len() as u32;
        self.frontier_nodes.push(FrontierNode {
            state,
            next: self.bucket_head[bucket],
        });
        self.bucket_head[bucket] = new_index;
        self.bucket_len[bucket] += 1;

        // Inputs have no issue event. Leaving them pending counts them as
        // live all the way to entry, even when their last use was late.
        if state.pending & !self.external == 0 {
            let [latency, throughput] = state.scores(self.model);
            let solution = || Solution {
                latency,
                throughput,
                order: self.suffix.iter().rev().copied().collect(),
                peak: state.peak,
            };
            if let Some(best) = &mut self.best {
                if latency < best.for_latency.latency {
                    best.for_latency = solution();
                }
                if throughput < best.for_throughput.throughput {
                    best.for_throughput = solution();
                }
            } else {
                self.best = Some(Optima {
                    for_latency: solution(),
                    for_throughput: solution(),
                });
            }
        }
        for class in indices(state.pending) {
            for &tile in &self.problem.choices[class] {
                if tile.bytes == 0 {
                    continue;
                }
                self.remaining = self.remaining.checked_sub(1).ok_or("work_limit")?;
                if let Some(previous) = state.prepend(class, tile, self.problem.vectors) {
                    self.suffix.push(tile.id);
                    self.visit(previous)?;
                    self.suffix.pop();
                }
            }
        }
        Ok(())
    }
}

impl Problem {
    fn initial(&self) -> State {
        let mut state = State {
            pending: self.roots,
            ..State::default()
        };
        state.observe(self.vectors);
        state
    }

    fn external(&self) -> u16 {
        self.choices
            .iter()
            .enumerate()
            .fold(0, |mask, (index, choices)| {
                mask | (u16::from(choices.iter().any(|tile| tile.bytes == 0)) << index)
            })
    }

    fn solve(&self, model: &TargetCostModel, budget: usize) -> Result<Optima, &'static str> {
        let bucket_count = 1 << self.choices.len().min(10);
        let mut search = Search {
            problem: self,
            model,
            external: self.external(),
            remaining: budget,
            bucket_head: vec![NONE_FRONTIER; bucket_count],
            bucket_len: vec![0; bucket_count],
            frontier_nodes: Vec::with_capacity(bucket_count),
            suffix: Vec::with_capacity(self.choices.len()),
            best: None,
        };
        // Propagate exhaustion even if an incumbent already exists.
        search.visit(self.initial())?;
        search.best.ok_or("no_cover")
    }
}

struct Comparison {
    selected: Solution,
    optimal: Optima,
}

fn compare(
    graph: &AeGraph,
    model: &TargetCostModel,
    roots: &[EClassId],
    plan: &DpExtraction,
    schedule: &[EClassId],
    rows: &EmitRows<'_>,
    live_units: &[register_model::RegisterUnitId],
) -> Result<Comparison, &'static str> {
    if graph.class_count() > NODE_LIMIT || roots.len() > NODE_LIMIT {
        return Err("graph_limit");
    }
    let classes = graph.topological_order();
    if classes.len() > CLASS_LIMIT {
        return Err("class_limit");
    }
    let mut positions = vec![usize::MAX; graph.class_count()];
    for (index, class) in classes.iter().enumerate() {
        positions[class.0 as usize] = index;
    }
    let position = |class| {
        let index = positions[graph.find_const(class).0 as usize];
        (index < classes.len())
            .then_some(index)
            .ok_or("unknown_class")
    };
    let mut problem = Problem {
        roots: 0,
        vectors: 0,
        choices: Vec::with_capacity(classes.len()),
    };
    for &root in roots {
        problem.roots |= 1 << position(root)?;
    }
    let mut remaining = NODE_LIMIT;
    for (index, &class) in classes.iter().enumerate() {
        let mut choices = Vec::new();
        let mut bank = None;
        for &id in graph.class_nodes(class) {
            remaining = remaining.checked_sub(1).ok_or("node_limit")?;
            let node = graph.node(id);
            if !rows.can_emit_node(node, live_units) {
                continue;
            }
            let bytes = byte_cost::node_bytes(graph, rows, node).ok_or("unpriced")?;
            let external = matches!(node, ENode::External(_) | ENode::ExternalVec(_));
            if (bytes == 0) != external {
                return Err("unknown_encoding");
            }
            if bank
                .replace(node.reg_class())
                .is_some_and(|previous| previous != node.reg_class())
            {
                return Err("inconsistent_bank");
            }
            let (children, count) = node.children();
            let mut inputs = 0;
            for &child in &children[..count] {
                let operand = position(child)?;
                if operand >= index {
                    return Err("non_topological");
                }
                inputs |= 1 << operand;
            }
            let cost = model.node_cost(node);
            choices.push(Tile {
                id,
                inputs,
                bytes,
                integer_product: matches!(
                    node,
                    ENode::Mul(..) | ENode::MulImm(..) | ENode::Madd { .. }
                ),
                latency: cost.latency * 4,
                spacing: u32::from(cost.cycles_per_issue_quarter_cycles),
            });
        }
        if bank == Some(RegFileClass::Vec128) {
            problem.vectors |= 1 << index;
        }
        problem.choices.push(choices);
    }

    let mut state = problem.initial();
    let mut order = Vec::new();
    let mut live_ins = 0;
    for &class in schedule.iter().rev() {
        let index = position(class)?;
        let chosen = plan
            .class_cost(graph, class)
            .ok_or("missing_selection")?
            .best_node;
        let tile = problem.choices[index]
            .iter()
            .find(|tile| tile.id == chosen)
            .ok_or("illegal_selection")?;
        if tile.bytes == 0 {
            let bit = 1 << index;
            if state.pending & bit == 0 || live_ins & bit != 0 {
                return Err("invalid_schedule");
            }
            live_ins |= bit;
        } else {
            state = state
                .prepend(index, *tile, problem.vectors)
                .ok_or("invalid_schedule")?;
            order.push(chosen);
        }
    }
    if state.pending != live_ins {
        return Err("incomplete_schedule");
    }
    order.reverse();
    let [latency, throughput] = state.scores(model);
    let selected = Solution {
        latency,
        throughput,
        order,
        peak: state.peak,
    };
    let optimal = problem.solve(model, WORK_LIMIT)?;
    if optimal.for_latency.latency > selected.latency
        || optimal.for_throughput.throughput > selected.throughput
    {
        return Err("inconsistent_minimum");
    }
    Ok(Comparison { selected, optimal })
}

#[cfg(feature = "dag-profile")]
pub(super) fn enabled() -> bool {
    static ENABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *ENABLED.get_or_init(|| {
        std::env::var_os("OMEGA_DAG_SCHEDULE_ORACLE").is_some_and(|value| value == "1")
    })
}

#[cfg(feature = "dag-profile")]
pub(super) fn report(
    graph: &AeGraph,
    model: &TargetCostModel,
    roots: &[EClassId],
    plan: &DpExtraction,
    schedule: &[EClassId],
    rows: &EmitRows<'_>,
    live_units: &[register_model::RegisterUnitId],
) {
    let result = compare(graph, model, roots, plan, schedule, rows, live_units);
    match result {
        Ok(Comparison { selected, optimal }) => {
            let operations = |solution: &Solution| {
                solution
                    .order
                    .iter()
                    .map(|&id| graph.node(id))
                    .collect::<Vec<_>>()
            };
            let Optima {
                for_latency: latency,
                for_throughput: throughput,
            } = optimal;
            eprintln!(
                "DAG schedule compared latency_quarter_cycles={} latency_min_quarter_cycles={} throughput_quarter_cycles={} throughput_min_quarter_cycles={} bytes={} latency_bytes={} throughput_bytes={} peaks={:?} selected={:?} latency={:?} throughput={:?}",
                selected.latency.0,
                latency.latency.0,
                selected.throughput.0,
                throughput.throughput.0,
                selected.latency.1,
                latency.latency.1,
                throughput.throughput.1,
                [selected.peak, latency.peak, throughput.peak],
                operations(&selected),
                operations(&latency),
                operations(&throughput)
            );
        }
        Err(reason) => eprintln!("DAG schedule skipped {reason}"),
    }
}

#[cfg(test)]
mod integration {
    use super::*;
    use register_environment::baseline_target_register_environment;
    use selected_instructions::VirtualRegisterId;
    use target::NativeTarget;

    #[test]
    fn arm64_diamond_compares_the_actual_priced_extractor_with_fusion() {
        let target = NativeTarget::macos_arm64();
        let environment = baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
        let model = TargetCostModel::for_architecture(target.architecture);
        let mut graph = AeGraph::with_capacity(10);
        let [left, right, first, second] =
            [0, 1, 2, 3].map(|register| graph.add(ENode::External(VirtualRegisterId(register))));
        let product = graph.add(ENode::Mul(left, right));
        let lower = graph.add(ENode::Add(product, first));
        let upper = graph.add(ENode::Add(product, second));
        let result = graph.add(ENode::Xor(lower, upper));
        super::super::rewrites::saturate(
            &mut graph,
            rows.rewrite_caps(&[], None),
            super::super::MAX_SATURATION_ITERS,
        );
        for roots in [vec![result], vec![result, result], vec![result, product]] {
            let plan = DpExtraction::solve_legal_roots(
                &graph,
                &model,
                &roots,
                |node| rows.can_emit_node(node, &[]),
                |node| byte_cost::node_bytes(&graph, &rows, node),
            )
            .unwrap();
            let schedule = plan.schedule_roots(&graph, &roots);
            let comparison = compare(&graph, &model, &roots, &plan, &schedule, &rows, &[]).unwrap();
            let optimal = comparison.optimal.for_latency;
            let throughput = comparison.optimal.for_throughput;
            assert!(optimal.latency <= comparison.selected.latency);
            assert!(throughput.throughput <= comparison.selected.throughput);
            assert_eq!(optimal.peak, [4, 0]);
            if roots.contains(&product) {
                assert!(
                    optimal
                        .order
                        .iter()
                        .any(|&id| matches!(graph.node(id), ENode::Mul(..)))
                );
            } else {
                // Two independent MADDs issue half a cycle apart. Their
                // dependent XOR finishes after 4.5 cycles in this model.
                assert_eq!(optimal.latency, (18, 12));
                assert_eq!(throughput.throughput, (3, 16));
                assert_eq!(comparison.selected.throughput, (4, 12));
                assert_eq!(optimal.order.len(), 3);
                assert_eq!(comparison.selected.latency, optimal.latency);
            }
        }
    }

    #[test]
    fn a_missing_producer_and_a_large_graph_are_not_comparisons() {
        let target = NativeTarget::macos_arm64();
        let environment = baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
        let model = TargetCostModel::for_architecture(target.architecture);
        let mut graph = AeGraph::with_capacity(CLASS_LIMIT + 1);
        let input = graph.add(ENode::External(VirtualRegisterId(0)));
        let result = graph.add(ENode::Add(input, input));
        let plan = DpExtraction::solve_legal_roots(
            &graph,
            &model,
            &[result],
            |node| rows.can_emit_node(node, &[]),
            |node| byte_cost::node_bytes(&graph, &rows, node),
        )
        .unwrap();
        let refusal =
            |graph: &AeGraph| compare(graph, &model, &[result], &plan, &[], &rows, &[]).err();
        assert_eq!(refusal(&graph), Some("incomplete_schedule"));
        let schedule = plan.schedule_roots(&graph, &[result]);
        assert_eq!(
            compare(&graph, &model, &[result], &plan, &[result], &rows, &[]).err(),
            Some("incomplete_schedule")
        );
        let normal = compare(&graph, &model, &[result], &plan, &schedule, &rows, &[]).unwrap();
        assert_eq!(normal.selected.peak, [1, 0]);
        for index in 2..=CLASS_LIMIT {
            graph.add(ENode::External(VirtualRegisterId(index as u32)));
        }
        assert_eq!(refusal(&graph), Some("class_limit"));
    }

    #[test]
    fn exhaustion_after_a_feasible_plan_never_certifies_an_optimum() {
        let model = TargetCostModel::for_architecture(target::Architecture::Aarch64);
        let constant = |index, latency| Tile {
            id: ENodeId(index),
            inputs: 0,
            latency,
            spacing: 1,
            integer_product: false,
            bytes: 4,
        };
        let mut problem = Problem {
            choices: vec![vec![constant(0, 8), constant(1, 4)]],
            roots: 1,
            vectors: 0,
        };
        assert_eq!(problem.solve(&model, 3).unwrap_err(), "work_limit");
        assert_eq!(
            problem
                .solve(&model, WORK_LIMIT)
                .unwrap()
                .for_latency
                .latency,
            (4, 4)
        );
        problem.choices[0].clear();
        assert_eq!(problem.solve(&model, WORK_LIMIT).unwrap_err(), "no_cover");
    }
}
