// Paired DAG-extraction test harness comparing Omega's production DP extractor
// against NOLTIS (Koes and Goldstein, CGO 2008, section 4, listings 1-4) on
// generated families of shift-plus-literal expression DAGs. Every tile covers
// its root and at most one interior operation (either a literal or a shift of
// a free input), and `Case::build` constructs both the live `AeGraph` and the
// matching `Problem` demand graph so we can compare byte costs directly against
// exact oracles.

// Provenance: implements the two-pass overlap-resolution heuristic from Koes
// and Goldstein (CGO 2008, listings 1-4). Offline minimum-cut and bipartite-
// matching optimality certificates for the same demand graphs live in `cover.rs`.
use super::byte_oracle::{Choice, Graph, solve, verify};
use super::*;
use register_environment::baseline_target_register_environment;
use target::NativeTarget;

const EMPTY_COVER_NODE: u32 = u32::MAX;
const NO_INTERIOR: u32 = u32::MAX;

struct Tiling {
    costs: Vec<i64>,              // Bottom-up tree-DP byte cost per class.
    plan: Vec<Option<usize>>, // Selected choice index for each reachable class (`None` if unreachable).
    cover_head: Vec<u32>, // Head of intrusive linked list of covering roots per class (`EMPTY_COVER_NODE` if empty).
    cover_counts: Vec<u32>, // Number of selected tiles covering each class (>1 marks an overlap).
    cover_nodes: Vec<(u32, u32)>, // Intrusive `(covering_root, next_node)` pool indexed by `cover_head`.
}

// Each class starts with the unfused source operation. Interior entries
// name the source operation swallowed by each alternative. Class numbers
// are in producer-first order. No choice can cut through two operations.
struct Problem {
    graph: Graph,               // Demand graph of priced tile alternatives.
    interior_offsets: Vec<u32>, // CSR offsets into `interior_entries`, one per class plus sentinel.
    interior_entries: Vec<u32>, // Swallowed interior class ID per choice, or `NO_INTERIOR`.
}

impl Problem {
    #[inline]
    fn interior_of(&self, root: usize, choice_index: usize) -> Option<usize> {
        let raw = self.interior_entries[self.interior_offsets[root] as usize + choice_index];
        (raw != NO_INTERIOR).then_some(raw as usize)
    }

    fn tile(&self, fixed: &[bool], reverse_ties: bool) -> Tiling {
        let class_count = self.graph.classes.len();
        let mut costs = Vec::with_capacity(class_count);
        let mut best = Vec::with_capacity(class_count);
        for (root, choices) in self.graph.classes.iter().enumerate() {
            let (index, (cost, _)) = choices
                .iter()
                .enumerate()
                .filter(|(index, _)| {
                    self.interior_of(root, *index)
                        .is_none_or(|node| !fixed[node])
                })
                .map(|(index, tile)| {
                    let inputs = tile.children.iter().map(|&child| costs[child]).sum::<i64>();
                    let priority = if reverse_ties {
                        choices.len() - index
                    } else {
                        index
                    };
                    (index, (i64::from(tile.bytes.unwrap()) + inputs, priority))
                })
                .min_by_key(|&(_, key)| key)
                .unwrap();
            costs.push(cost);
            best.push(index);
        }
        let mut plan = vec![None; class_count];
        let mut cover_head = vec![EMPTY_COVER_NODE; class_count];
        let mut cover_counts = vec![0u32; class_count];
        let mut cover_nodes: Vec<(u32, u32)> = Vec::with_capacity(class_count * 2);
        let mut push_cover = |target: usize, root: usize| {
            let node_id =
                u32::try_from(cover_nodes.len()).expect("noltis cover node count fits in u32");
            assert!(
                node_id != EMPTY_COVER_NODE,
                "noltis cover node sentinel overflow"
            );
            let prev = cover_head[target];
            cover_nodes.push((root as u32, prev));
            cover_head[target] = node_id;
            cover_counts[target] += 1;
        };
        let mut pending: Vec<u32> = self.graph.roots.iter().map(|&root| root as u32).collect();
        while let Some(root_u32) = pending.pop() {
            let root = root_u32 as usize;
            if plan[root].is_some() {
                continue;
            }
            let index = best[root];
            plan[root] = Some(index);
            push_cover(root, root);
            if let Some(node) = self.interior_of(root, index) {
                push_cover(node, root);
            }
            pending.extend(
                self.graph.classes[root][index]
                    .children
                    .iter()
                    .map(|&child| child as u32),
            );
        }
        Tiling {
            costs,
            plan,
            cover_head,
            cover_counts,
            cover_nodes,
        }
    }

    fn noltis(&self, reverse_ties: bool) -> (Vec<Option<usize>>, Vec<bool>) {
        let mut fixed = vec![false; self.graph.classes.len()];
        let first = self.tile(&fixed, reverse_ties);
        for (node, &count) in first.cover_counts.iter().enumerate() {
            if count < 2 {
                continue;
            }
            // Listing 3 reduces to this sum. Descendants of an overlapped
            // node are free inputs. Its own materialization, if selected,
            // is already one of the covers and needs no cut.
            let mut overlap = 0;
            let mut separate = first.costs[node];
            let mut cursor = first.cover_head[node];
            while cursor != EMPTY_COVER_NODE {
                let (root_u32, next) = first.cover_nodes[cursor as usize];
                cursor = next;
                let root = root_u32 as usize;
                let choices = &self.graph.classes[root];
                let selected = &choices[first.plan[root].unwrap()];
                overlap += i64::from(selected.bytes.unwrap());
                if root == node {
                    continue;
                }
                // Listing 4. Signed differences allow the replacement
                // to absorb an operand formerly paid for outside the cut.
                let cut = choices
                    .iter()
                    .filter(|tile| tile.children.contains(&node))
                    .map(|tile| {
                        i64::from(tile.bytes.unwrap())
                            + tile
                                .children
                                .iter()
                                .filter(|&&child| child != node)
                                .map(|&child| first.costs[child])
                                .sum::<i64>()
                    })
                    .min()
                    .unwrap();
                let outside = selected
                    .children
                    .iter()
                    .map(|&child| first.costs[child])
                    .sum::<i64>();
                separate += cut - outside;
            }
            fixed[node] = separate < overlap;
        }
        (self.tile(&fixed, reverse_ties).plan, fixed)
    }
}

#[test]
fn paper_figure_three_removes_the_shared_literal_overlap() {
    let tile = |bytes, children: &[usize]| Choice {
        name: std::sync::Arc::from(""),
        bytes: Some(bytes),
        children: children.to_vec(),
    };
    // x and y are folded into each add. Both alternatives absorb the corresponding register operand.
    let problem = Problem {
        graph: Graph {
            roots: vec![3],
            classes: vec![
                vec![tile(5, &[])],
                vec![tile(1, &[0]), tile(5, &[])],
                vec![tile(1, &[0]), tile(5, &[])],
                vec![tile(1, &[1, 2])],
            ],
        },
        interior_offsets: vec![0, 1, 3, 5, 6],
        interior_entries: vec![NO_INTERIOR, NO_INTERIOR, 0, NO_INTERIOR, 0, NO_INTERIOR],
    };
    let first = problem.tile(&[false; 4], false);
    assert_eq!(verify(&problem.graph, &first.plan), Ok(11));
    let (plan, fixed) = problem.noltis(false);
    assert_eq!(fixed, [true, false, false, false]);
    assert_eq!(verify(&problem.graph, &plan), Ok(8));
    assert_eq!(solve(&problem.graph, 100).unwrap().bytes, 8);
}

#[test]
fn noltis_intrusive_u32_handles_forty_eight_classes() {
    let tile = |bytes, children: &[usize]| Choice {
        name: std::sync::Arc::from(""),
        bytes: Some(bytes),
        children: children.to_vec(),
    };
    // 12 independent Figure-3 4-class gadgets => 48 classes total (> 32).
    let mut classes = Vec::with_capacity(48);
    let mut roots = Vec::with_capacity(12);
    let mut interior_offsets = Vec::with_capacity(49);
    let mut interior_entries = Vec::with_capacity(72);
    interior_offsets.push(0);
    for gadget in 0..12usize {
        let base = gadget * 4;
        classes.push(vec![tile(5, &[])]);
        interior_entries.push(NO_INTERIOR);
        interior_offsets.push(interior_entries.len() as u32);

        classes.push(vec![tile(1, &[base]), tile(5, &[])]);
        interior_entries.push(NO_INTERIOR);
        interior_entries.push(base as u32);
        interior_offsets.push(interior_entries.len() as u32);

        classes.push(vec![tile(1, &[base]), tile(5, &[])]);
        interior_entries.push(NO_INTERIOR);
        interior_entries.push(base as u32);
        interior_offsets.push(interior_entries.len() as u32);

        classes.push(vec![tile(1, &[base + 1, base + 2])]);
        interior_entries.push(NO_INTERIOR);
        interior_offsets.push(interior_entries.len() as u32);
        roots.push(base + 3);
    }
    let problem = Problem {
        graph: Graph { roots, classes },
        interior_offsets,
        interior_entries,
    };
    let first = problem.tile(&[false; 48], false);
    assert_eq!(verify(&problem.graph, &first.plan), Ok(12 * 11));
    let (plan, fixed) = problem.noltis(false);
    for gadget in 0..12usize {
        assert!(fixed[gadget * 4]);
        assert!(!fixed[gadget * 4 + 1]);
        assert!(!fixed[gadget * 4 + 2]);
        assert!(!fixed[gadget * 4 + 3]);
    }
    assert_eq!(verify(&problem.graph, &plan), Ok(12 * 8));
}

pub(super) mod cover;

// A bit in position WIDTH*shift_index + literal_index demands a sum.
// An additional XOR can force a producer to be needed in a register.
#[derive(Debug, Copy, Clone)]
struct Case<const WIDTH: usize> {
    sums: u16,
    forced: u8,
    literals: [i32; WIDTH],
}

impl<const WIDTH: usize> Case<WIDTH> {
    fn build(self, rows: &EmitRows<'_>) -> (AeGraph, Vec<EClassId>, Problem) {
        let mut graph = AeGraph::with_capacity(20);
        let mut roots = Vec::new();
        let inputs: [_; WIDTH] = std::array::from_fn(|number| {
            graph.add(ENode::External(VirtualRegisterId(number as u32)))
        });
        let shifts: [_; WIDTH] = std::array::from_fn(|index| (index + 1) as u8);
        let scaled = std::array::from_fn::<_, WIDTH, _>(|index| {
            graph.add(ENode::ShlImm(inputs[index], shifts[index]))
        });
        let constants = self
            .literals
            .map(|value| graph.add(ENode::Const(value as u64)));
        let mut absorbed = Vec::new();
        for (shift_index, &value) in scaled.iter().enumerate() {
            for (literal_index, &constant) in constants.iter().enumerate() {
                if self.sums & (1 << (WIDTH * shift_index + literal_index)) == 0 {
                    continue;
                }
                let sum = graph.add(ENode::Add(value, constant));
                roots.push(sum);
                let immediate = ENode::AddImm(value, self.literals[literal_index]);
                let shifted = ENode::AddShiftedLeft {
                    base: constant,
                    index: inputs[shift_index],
                    shift: shifts[shift_index],
                };
                for (alternative, interior) in [(immediate, constant), (shifted, value)] {
                    assert!(graph.add_equivalent(sum, alternative));
                    absorbed.push((sum, alternative, interior));
                }
            }
        }
        for (index, operand) in scaled.into_iter().chain(constants).enumerate() {
            if self.forced & (1 << index) != 0 {
                let input = graph.add(ENode::External(VirtualRegisterId((WIDTH + index) as u32)));
                roots.push(graph.add(ENode::Xor(operand, input)));
            }
        }
        let mut classes = Vec::with_capacity(graph.class_count());
        let mut interior_offsets = Vec::with_capacity(graph.class_count() + 1);
        let mut interior_entries = Vec::new();
        interior_offsets.push(0);
        for index in 0..graph.class_count() {
            let class = EClassId(index as u32);
            let mut choices = Vec::new();
            for &node_id in graph.class_nodes(class) {
                let node = graph.node(node_id);
                assert!(rows.can_emit_node(node, &[]));
                let (children, arity) = node.children();
                let children = children[..arity]
                    .iter()
                    .map(|child| child.0 as usize)
                    .collect();
                choices.push(Choice {
                    name: std::sync::Arc::from(format!("{node:?}")),
                    bytes: Some(byte_cost::node_bytes(&graph, rows, node).unwrap()),
                    children,
                });
                let swallowed = absorbed
                    .iter()
                    .find(|&&(root, tile, _)| root == class && tile == node)
                    .map(|&(_, _, child)| child.0);
                assert_eq!(swallowed.is_some(), choices.len() > 1);
                interior_entries.push(swallowed.unwrap_or(NO_INTERIOR));
            }
            classes.push(choices);
            interior_offsets.push(interior_entries.len() as u32);
        }
        let problem = Problem {
            graph: Graph {
                roots: roots.iter().map(|root| root.0 as usize).collect(),
                classes,
            },
            interior_offsets,
            interior_entries,
        };
        (graph, roots, problem)
    }
}

fn production_plan(graph: &AeGraph, roots: &[EClassId], rows: &EmitRows<'_>) -> Vec<Option<usize>> {
    let model = TargetCostModel::for_architecture(rows.arch);
    let selection = DpExtraction::solve_legal_roots(
        graph,
        &model,
        roots,
        |node| rows.can_emit_node(node, &[]),
        |node| byte_cost::node_bytes(graph, rows, node),
    )
    .unwrap();
    indices(graph, roots, &selection)
}

fn recorded_plan(
    graph: &AeGraph,
    roots: &[EClassId],
    rows: &EmitRows<'_>,
    report: Option<&mut super::dp_extract::ExtractionRoute>,
) -> Vec<Option<usize>> {
    let model = TargetCostModel::for_architecture(rows.arch);
    let selection = DpExtraction::solve_recorded(
        graph,
        &model,
        roots,
        |node| rows.can_emit_node(node, &[]),
        |node| byte_cost::node_bytes(graph, rows, node),
        report,
    )
    .unwrap();
    indices(graph, roots, &selection)
}

fn indices(graph: &AeGraph, roots: &[EClassId], selection: &DpExtraction) -> Vec<Option<usize>> {
    let mut production = vec![None; graph.class_count()];
    for class in selection.schedule_roots(graph, roots) {
        let chosen = selection.class_cost(graph, class).unwrap().best_node;
        let position = graph
            .class_nodes(class)
            .iter()
            .position(|&node| node == chosen)
            .unwrap();
        assert!(production[class.0 as usize].replace(position).is_none());
    }
    production
}

fn compare(case: Case<2>, rows: &EmitRows<'_>) -> [u64; 4] {
    let (graph, roots, problem) = case.build(rows);
    let production = production_plan(&graph, &roots, rows);
    let exact = solve(&problem.graph, 100_000).unwrap();
    assert_eq!(cover::certificate(&problem.graph).unwrap().1, exact.bytes);
    assert_eq!(verify(&problem.graph, &production).unwrap(), exact.bytes);
    let score = |plan: &[Option<usize>]| {
        let bytes = verify(&problem.graph, plan).unwrap();
        assert!(bytes >= exact.bytes);
        // Only the output instructions and their producers have nonzero
        // prices. Separate their contributions even if they offset.
        let outputs = problem
            .graph
            .roots
            .iter()
            .map(|&root| {
                u64::from(
                    problem.graph.classes[root][plan[root].unwrap()]
                        .bytes
                        .unwrap(),
                )
            })
            .sum::<u64>();
        (bytes, bytes - outputs)
    };
    let (minimum, producers) = score(&exact.plan);
    assert_eq!(minimum, exact.bytes);
    let mut costs = [minimum; 4];
    for (index, plan) in [production, problem.noltis(false).0, problem.noltis(true).0]
        .iter()
        .enumerate()
    {
        let (bytes, materialized) = score(plan);
        costs[index + 1] = bytes;
        if bytes > minimum {
            let excess = bytes - minimum;
            let extra_producers = materialized as i64 - producers as i64;
            let extra_outputs = excess as i64 - extra_producers;
            println!(
                "{:?} {case:?} selector={index} excess={excess} producers={extra_producers} outputs={extra_outputs}",
                rows.arch
            );
        }
    }
    costs
}

// Each row fixes the sum mask. Each hexadecimal digit records excess
// bytes for one of the sixteen forced-use masks, from 0 through 15.
// Preserve the individual cases so swaps cannot hide behind a total.
const SUM_MASKS: [u16; 7] = [6, 7, 9, 11, 13, 14, 15];
const X86_NOLTIS: [[&str; 7]; 3] = [
    [
        "0000000000000000",
        "0055000000150000",
        "0000000000000000",
        "0055001500000000",
        "3515330088158800",
        "3515881533008800",
        "8a6a881588158800",
    ],
    [
        "0000000003030303",
        "2055202073887373",
        "0000000000330033",
        "33117351336673a6",
        "0015000000480033",
        "0331033103360336",
        "7366735173bb73a6",
    ],
    [
        "0000003303030336",
        "0331033606340639",
        "0000030300330336",
        "0331063403360639",
        "0331033603640369",
        "0331036403360369",
        "066206670667066c",
    ],
];
const ARM_OMEGA: [&str; 7] = [
    "0000000000000000",
    "0000000040004040",
    "0000000000000000",
    "0000400000004040",
    "0000000040004400",
    "0000400000004400",
    "0000400040008440",
];
const ARM_NOLTIS: [&str; 7] = [
    "0000000000000000",
    "0044000000040000",
    "0000000000000000",
    "0044000400000000",
    "0404000000040000",
    "0404000400000000",
    "0448000400040000",
];

#[test]
fn paired_extraction() {
    for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
        let environment = baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
        let mut counts = [[0; 4]; 2];
        let mut totals = [0; 4];
        for (family, literals) in [[5, 11], [5, 511], [513, 515]].into_iter().enumerate() {
            for (row, sums) in SUM_MASKS.into_iter().enumerate() {
                for forced in 0..16 {
                    let case = Case {
                        sums,
                        forced,
                        literals,
                    };
                    let costs = compare(case, &rows);
                    let [minimum, omega, forward, reverse] = costs;
                    let gap = |table: &[&str; 7]| {
                        let digit = char::from(table[row].as_bytes()[usize::from(forced)]);
                        u64::from(digit.to_digit(16).unwrap())
                    };
                    let (omega_limit, expected, reversed) = if rows.arch == Architecture::X86_64 {
                        let excess = gap(&X86_NOLTIS[family]);
                        (0, excess, excess)
                    } else {
                        (gap(&ARM_OMEGA), gap(&ARM_NOLTIS), gap(&ARM_OMEGA))
                    };
                    // A production improvement is welcome. A changed reference
                    // result needs investigation even when its total is unchanged.
                    assert!(
                        omega - minimum <= omega_limit,
                        "{target:?} {case:?} {costs:?}"
                    );
                    assert_eq!(
                        (forward - minimum, reverse - minimum),
                        (expected, reversed),
                        "{target:?} {case:?}"
                    );
                    for (total, bytes) in totals.iter_mut().zip(costs) {
                        *total += bytes;
                    }
                    for (table, noltis) in counts.iter_mut().zip([forward, reverse]) {
                        table[2 * usize::from(omega > minimum) + usize::from(noltis > minimum)] +=
                            1;
                    }
                }
            }
        }
        println!("{:?} counts={counts:?} totals={totals:?}", rows.arch);
    }
}

// Pricing is all-or-nothing. An unknown price on an unselected
// alternative must not turn a latency decision into a byte certificate.
#[test]
fn incomplete_prices_keep_the_latency_plan() {
    let target = NativeTarget::linux_arm64();
    let environment = baseline_target_register_environment(target).unwrap();
    let keys = environment.selected_keys();
    let rows = EmitRows::resolve(&environment, &keys, target.architecture).unwrap();
    let (graph, roots, _) = Case {
        sums: 15,
        forced: 0,
        literals: [5, 11],
    }
    .build(&rows);
    let model = TargetCostModel::for_architecture(rows.arch);
    let solve = |report| {
        DpExtraction::solve_recorded(
            &graph,
            &model,
            &roots,
            |node| rows.can_emit_node(node, &[]),
            |node| {
                if matches!(node, ENode::Add(..)) {
                    None
                } else {
                    byte_cost::node_bytes(&graph, &rows, node)
                }
            },
            report,
        )
        .unwrap()
    };
    let baseline = solve(None);
    let mut route = Err("unreported");
    let candidate = solve(Some(&mut route));
    assert_eq!(route, Err("unknown_price"));
    let schedule = baseline.schedule_roots(&graph, &roots);
    assert_eq!(candidate.schedule_roots(&graph, &roots), schedule);
    for class in schedule {
        assert_eq!(
            baseline.class_cost(&graph, class).unwrap().best_node,
            candidate.class_cost(&graph, class).unwrap().best_node
        );
    }
}
