//! Offline min-sum elimination for validated, acyclic byte graphs. See
//! ../noltis/README.md for the reduction and certificate boundary.
use super::{Graph, verify};

const IMPOSSIBLE: u64 = u64::MAX;

#[derive(Clone, Copy)]
struct State {
    choice: Option<usize>,
    price: u64,
    needs: u64,
}

fn bit(class: usize) -> u64 {
    1u64 << class
}

fn members(mut mask: u64) -> impl Iterator<Item = usize> {
    std::iter::from_fn(move || {
        if mask == 0 {
            return None;
        }
        let class = mask.trailing_zeros() as usize;
        mask &= mask - 1;
        Some(class)
    })
}

// An operand can be unavoidable even if it occurs at different depths
// under different alternatives. A free leaf can always be provided.
fn mandatory(graph: &Graph) -> Option<u64> {
    let mut closure = vec![0; graph.classes.len()];
    let mut pending = (0..graph.classes.len()).fold(0, |mask, class| mask | bit(class));
    let mut required = 0;
    while pending != 0 {
        let previous = pending;
        'classes: for class in members(previous) {
            let mut common = u64::MAX;
            for tile in &graph.classes[class] {
                let mut dependencies = 0;
                for &child in &tile.children {
                    if *closure.get(child)? == 0 {
                        continue 'classes;
                    }
                    dependencies |= closure[child];
                }
                common &= dependencies;
                if tile.bytes? == 0 && tile.children.is_empty() {
                    required |= bit(class);
                }
            }
            closure[class] = common | bit(class);
            pending &= !bit(class);
        }
        if pending == previous {
            return None;
        }
    }
    for &root in &graph.roots {
        required |= *closure.get(root)?;
    }
    Some(required)
}

fn domains(graph: &Graph, required: u64, prune: bool) -> Vec<Vec<State>> {
    graph
        .classes
        .iter()
        .enumerate()
        .map(|(class, tiles)| {
            let mut states: Vec<_> = tiles
                .iter()
                .enumerate()
                .map(|(index, tile)| State {
                    choice: Some(index),
                    price: u64::from(tile.bytes.unwrap()),
                    needs: tile
                        .children
                        .iter()
                        .fold(0, |mask, &child| mask | bit(child))
                        & !required,
                })
                .collect();
            if prune {
                let alternatives = states.clone();
                // A substitute must need a subset. Break equal-price, identical
                // requirements by original position so one witness survives.
                states.retain(|state| {
                    !alternatives.iter().any(|other| {
                        other.needs & !state.needs == 0
                            && (other.price, other.needs.count_ones(), other.choice)
                                < (state.price, state.needs.count_ones(), state.choice)
                    })
                });
            }
            if required & bit(class) == 0 {
                states.push(State {
                    choice: None,
                    price: 0,
                    needs: 0,
                });
            }
            states
        })
        .collect()
}

struct Table {
    boundary: Vec<usize>,
    costs: Vec<u64>,
}

fn row(boundary: &[usize], domains: &[Vec<State>], assignment: &[usize]) -> usize {
    boundary.iter().fold(0, |index, &class| {
        index * domains[class].len() + assignment[class]
    })
}

struct Step {
    class: usize,
    boundary: Vec<usize>,
    choices: Vec<usize>,
}

pub(super) struct Certificate {
    pub(super) bytes: u64,
    pub(super) width: usize,
    pub(super) peak: usize,
}

pub(super) fn certificate(graph: &Graph, prune: bool) -> Option<Certificate> {
    // At most 64 classes, 16 states including absence, 256 rows per table.
    if graph.classes.len() > 64
        || graph
            .classes
            .iter()
            .any(|tiles| tiles.is_empty() || tiles.len() > 15)
    {
        return None;
    }
    let required = mandatory(graph)?;
    let domains = domains(graph, required, prune);
    let mut pending = required;
    let mut active = 0;
    let mut tables = Vec::new();
    while let Some(parent) = members(pending).next() {
        active |= bit(parent);
        let optional = domains[parent]
            .iter()
            .fold(0, |mask, state| mask | state.needs);
        pending = (pending | optional) & !active;
        for child in members(optional) {
            let mut costs = Vec::new();
            for source in &domains[parent] {
                for target in &domains[child] {
                    costs.push(
                        if source.needs & bit(child) != 0 && target.choice.is_none() {
                            IMPOSSIBLE
                        } else {
                            0
                        },
                    );
                }
            }
            tables.push(Table {
                boundary: vec![parent, child],
                costs,
            });
        }
    }

    let mut assignment = vec![0; domains.len()];
    let mut steps = Vec::new();
    let mut bytes = 0u64;
    let mut width = 0;
    let mut peak = 0;
    while active != 0 {
        let mut neighbors = vec![0u64; domains.len()];
        for table in &tables {
            if let &[left, right] = table.boundary.as_slice() {
                neighbors[left] |= bit(right);
                neighbors[right] |= bit(left);
            }
        }
        let class = members(active).min_by_key(|&class| neighbors[class].count_ones())?;
        let boundary: Vec<_> = members(neighbors[class]).collect();
        if boundary.len() > 2 {
            return None;
        }
        active &= !bit(class);
        let (bucket, rest): (Vec<_>, Vec<_>) = tables
            .into_iter()
            .partition(|table| table.boundary.contains(&class));
        tables = rest;
        let rows = boundary
            .iter()
            .map(|&neighbor| domains[neighbor].len())
            .product::<usize>();
        width = width.max(boundary.len());
        peak = peak.max(rows);
        let mut costs = Vec::with_capacity(rows);
        let mut choices = Vec::with_capacity(rows);
        for mut index in 0..rows {
            for &neighbor in boundary.iter().rev() {
                assignment[neighbor] = index % domains[neighbor].len();
                index /= domains[neighbor].len();
            }
            let (cost, choice) = domains[class]
                .iter()
                .enumerate()
                .map(|(position, state)| {
                    assignment[class] = position;
                    let cost = bucket.iter().fold(state.price, |total, table| {
                        total.saturating_add(
                            table.costs[row(&table.boundary, &domains, &assignment)],
                        )
                    });
                    (cost, position)
                })
                .min()?;
            costs.push(cost);
            choices.push(choice);
        }
        if boundary.is_empty() {
            bytes = bytes.checked_add(costs[0])?;
        } else {
            tables.push(Table {
                boundary: boundary.clone(),
                costs,
            });
        }
        steps.push(Step {
            class,
            boundary,
            choices,
        });
    }
    for step in steps.iter().rev() {
        assignment[step.class] = step.choices[row(&step.boundary, &domains, &assignment)];
    }
    let mut plan = vec![None; domains.len()];
    let mut demanded = graph.roots.clone();
    while let Some(class) = demanded.pop() {
        if plan[class].is_none() {
            let choice = domains[class][assignment[class]].choice?;
            plan[class] = Some(choice);
            demanded.extend_from_slice(&graph.classes[class][choice].children);
        }
    }
    assert_eq!(verify(graph, &plan), Ok(bytes));
    Some(Certificate { bytes, width, peak })
}

#[test]
fn shared_constants_reduce_from_width_three_to_two() {
    // Arm64 dungeon_crawler_models. The three OR classes share both high
    // halves and reach 256 through three distinct low-byte computations.
    let mut graph = super::graph(
        include_str!("../../../../tests/fixtures/byte_oracle/positive/shared_constants/graph.txt")
            .trim(),
    );
    assert!(certificate(&graph, false).is_none());
    let answer = certificate(&graph, true).unwrap();
    assert_eq!((answer.width, answer.bytes), (2, 28));
    assert_eq!(super::solve(&graph, 100_000).unwrap().bytes, answer.bytes);
    // Synthetic prices only. The same topology no longer reduces when
    // constructing the low bytes from 256 can beat each direct constant.
    for class in [4, 7, 8] {
        graph.classes[class][0].bytes = Some(8);
    }
    assert!(certificate(&graph, true).is_none());
    assert_eq!(super::solve(&graph, 100_000).unwrap().bytes, 28);
}

#[test]
fn each_producer_is_paid_once_across_roots_and_repeated_operands() {
    let graph = super::graph("0,1,0 Direct~1@7;Use~1@1,2,2|Direct~1@7;Use~1@1,2|Shared~1@8");
    let answer = certificate(&graph, true).unwrap();
    assert_eq!((answer.width, answer.bytes), (1, 10));
    assert_eq!(super::solve(&graph, 1000).unwrap().bytes, answer.bytes);
}

#[test]
fn a_common_operand_can_be_required_at_different_depths() {
    let graph = super::graph("0 Direct~1@5,2;Use~1@2,1|Via~1@1,2|Base~1@4");
    assert_eq!(mandatory(&graph), Some(bit(0) | bit(2)));
    assert_eq!(certificate(&graph, true).unwrap().bytes, 7);
}

#[test]
fn incomparable_choices_can_still_leave_a_width_three_core() {
    let graph = super::graph(
        "0,1,2 A~1@1,3;B~1@1,4;C~1@1,5|A~1@1,3;B~1@1,4;C~1@1,5|A~1@1,3;B~1@1,4;C~1@1,5|A~1@4|B~1@4|C~1@4",
    );
    assert_eq!(super::solve(&graph, 1000).unwrap().bytes, 7);
    assert!(certificate(&graph, true).is_none());
}

#[test]
fn reject_unknown_prices_and_cycles_before_pruning() {
    for key in ["0 Known~1@1;Unknown~1@?", "0 Direct~1@1;Loop~1@2,0"] {
        assert!(certificate(&super::graph(key), true).is_none());
    }
}

#[test]
fn overlapping_producer_sets_match_enumeration() {
    // Every combination of three optional producers per demand, with
    // a direct alternative. Include ties, shared work and unused classes.
    for masks in 0u64..512 {
        let mut graph = super::graph(
            "0,1,2 Direct~1@5;Use~1@1|Direct~1@7;Use~1@2|Direct~1@9;Use~1@3|Left~1@2|Center~1@3|Right~1@4",
        );
        for (class, choices) in graph.classes.iter_mut().take(3).enumerate() {
            choices[1].children = members((masks >> (class * 3)) & 7)
                .map(|child| child + 3)
                .collect();
        }
        let exact = super::solve(&graph, 1000).unwrap();
        // With just one missing edge the two degree-two endpoints
        // eliminate to a four-clique. All nine edges also exceed width two.
        if masks.count_ones() >= 8 {
            assert!(certificate(&graph, true).is_none());
        } else {
            let result = certificate(&graph, true).unwrap();
            assert_eq!(result.bytes, exact.bytes, "{masks}");
        }
    }
}
