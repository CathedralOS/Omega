// Offline branch-and-bound reference solver and independent verifier for the minimum
// encoded byte cost of a shared e-graph DAG, charging each demanded class once across roots.

#[derive(Debug, Clone, PartialEq, Eq, Ord, PartialOrd)]
pub(super) struct Choice {
    pub(super) name: std::sync::Arc<str>, // Trace label (`opcode~latency`), ignored by cost search.
    pub(super) bytes: Option<u32>, // None blocks an exact certificate even on losing branches.
    pub(super) children: Vec<usize>, // Child class indices in 0..graph.classes.len().
}

#[derive(Debug, Clone, PartialEq, Eq, Ord, PartialOrd)]
pub(super) struct Graph {
    pub(super) roots: Vec<usize>, // Demanded root classes; duplicates are allowed.
    pub(super) classes: Vec<Vec<Choice>>, // Indexed by dense class ID; reachable classes must be non-empty.
}

#[derive(Debug, Clone, PartialEq, Eq, Ord, PartialOrd)]
pub(super) struct Solution {
    pub(super) bytes: u64, // Certified total bytes (base choices plus any placement premium).
    pub(super) plan: Vec<Option<usize>>, // Chosen alternative per class, or None if not demanded.
}

// Cap both allocation and traversal independently of the requested budget.
// A plan contains at most MAX_CLASSES u32 costs, so every sum fits in u64.
const MAX_CLASSES: usize = 65_536;
const MAX_ITEMS: usize = 1_048_576;
const MAX_STEPS: usize = 2_000_000;

fn check_size(graph: &Graph) -> Result<(), &'static str> {
    if graph.classes.len() > MAX_CLASSES || graph.roots.len() > MAX_ITEMS {
        return Err("graph_limit");
    }
    Ok(())
}

// Kept to 16 bytes (pinned by test) so deep iterative DFS stacks stay compact.
#[derive(Clone, Copy)]
struct SearchFrame {
    next_choice: u32, // Next alternative index to try for `order[depth]`.
    checkpoint: u32,  // `order.len()` before this frame's choice pushed newly demanded children.
    lower_bound: u64, // Sum of chosen costs above this frame plus minimums for pending classes.
}

/// Validate every alternative reachable from a root before pruning anything.
/// A missing cost on a losing branch still prevents an exact certificate.
/// Peel the union of the directed edges to detect cycles independently of the
/// order in which the compiler numbered the classes.
fn minimum_costs(graph: &Graph) -> Result<Vec<u32>, &'static str> {
    check_size(graph)?;
    let class_count = graph.classes.len();
    let mut minimum = vec![0u32; class_count];
    let mut reached = vec![false; class_count];
    let mut incoming = vec![0u32; class_count];
    let mut pending = Vec::with_capacity(graph.roots.len());
    for &root in &graph.roots {
        if root >= class_count {
            return Err("invalid_graph");
        }
        pending.push(root as u32);
    }
    let mut remaining_classes = 0u32;
    let mut remaining = MAX_ITEMS;
    while let Some(class_u32) = pending.pop() {
        let class = class_u32 as usize;
        let choices = &graph.classes[class];
        if std::mem::replace(&mut reached[class], true) {
            continue;
        }
        remaining_classes += 1;
        if choices.is_empty() {
            return Err("invalid_graph");
        }
        remaining = remaining.checked_sub(choices.len()).ok_or("graph_limit")?;
        minimum[class] = u32::MAX;
        for choice in choices {
            minimum[class] = minimum[class].min(choice.bytes.ok_or("unknown_bytes")?);
            remaining = remaining
                .checked_sub(choice.children.len())
                .ok_or("graph_limit")?;
            for &child in &choice.children {
                *incoming.get_mut(child).ok_or("invalid_graph")? += 1;
                pending.push(child as u32);
            }
        }
    }
    pending.extend(
        (0..class_count)
            .filter(|&class| reached[class] && incoming[class] == 0)
            .map(|class| class as u32),
    );
    while let Some(class_u32) = pending.pop() {
        let class = class_u32 as usize;
        remaining_classes -= 1;
        for choice in &graph.classes[class] {
            for &child in &choice.children {
                incoming[child] -= 1;
                if incoming[child] == 0 {
                    pending.push(child as u32);
                }
            }
        }
    }
    if remaining_classes != 0 {
        return Err("cycle");
    }
    Ok(minimum)
}

/// Search only the demanded classes. The bound charges the cheapest candidate
/// for every pending class and zero for undiscovered classes. Committing a
/// choice replaces that class's minimum and adds only newly demanded children.
/// An exhausted search never returns its incumbent as a certified answer.
pub(super) fn solve(graph: &Graph, budget: usize) -> Result<Solution, &'static str> {
    search(graph, budget, u64::MAX, |_, _| Ok(Some((0, ()))))?
        .map(|(solution, ())| solution)
        .ok_or("invalid_graph")
}

/// Find a complete plan below an exclusive ceiling. The base cost is a
/// lower bound because placement charges only additional copies. Price each
/// complete cover before pruning its competitors, including equal-cost ones.
/// Returning None from price means no placement fits the remaining bytes.
pub(super) fn search<Witness>(
    graph: &Graph,
    budget: usize,
    mut ceiling: u64,
    mut price: impl FnMut(&[Option<usize>], u64) -> Result<Option<(u64, Witness)>, &'static str>,
) -> Result<Option<(Solution, Witness)>, &'static str> {
    let minimum = minimum_costs(graph)?;
    let mut demanded = vec![false; graph.classes.len()];
    let mut order: Vec<u32> = Vec::new();
    let mut bound = 0u64;
    for &root in &graph.roots {
        if !std::mem::replace(&mut demanded[root], true) {
            order.push(root as u32);
            bound += u64::from(minimum[root]);
        }
    }
    let mut plan = vec![None; graph.classes.len()];
    if bound >= ceiling {
        return Ok(None);
    }
    if order.is_empty() {
        return Ok(price(&plan, ceiling)?
            .filter(|(bytes, _)| *bytes < ceiling)
            .map(|(bytes, witness)| (Solution { bytes, plan }, witness)));
    }

    // Each frame owns one position in the demand list. Removing a suffix
    // undoes precisely the new demands made by the previous choice.
    let mut stack = vec![SearchFrame {
        next_choice: 0,
        checkpoint: order.len() as u32,
        lower_bound: bound,
    }];
    let mut remaining = budget.min(MAX_STEPS);
    let mut best = None;
    while !stack.is_empty() {
        let depth = stack.len() - 1;
        let frame = &mut stack[depth];
        for removed in order.drain(frame.checkpoint as usize..) {
            demanded[removed as usize] = false;
        }
        let class = order[depth] as usize;
        plan[class] = None;
        let index = frame.next_choice as usize;
        let Some(choice) = graph.classes[class].get(index) else {
            stack.pop();
            continue;
        };
        frame.next_choice += 1;
        // One step for an ordinary node (up to three inputs). Charge for
        // unexpectedly wide inputs and bulk witness copies as well.
        remaining = remaining
            .checked_sub(1 + choice.children.len() / 4)
            .ok_or("budget")?;
        let extra = choice.bytes.ok_or("unknown_bytes")? - minimum[class];
        let mut next_bound = frame.lower_bound + u64::from(extra);
        for &child in &choice.children {
            if !std::mem::replace(&mut demanded[child], true) {
                order.push(child as u32);
                next_bound += u64::from(minimum[child]);
            }
        }
        if next_bound >= ceiling {
            continue;
        }
        plan[class] = Some(index);
        if order.len() == stack.len() {
            remaining = remaining.checked_sub(plan.len() / 64).ok_or("budget")?;
            let room = ceiling - next_bound;
            let Some((premium, witness)) = price(&plan, room)? else {
                continue;
            };
            if premium >= room {
                continue;
            }
            ceiling = next_bound + premium;
            best = Some((
                Solution {
                    bytes: ceiling,
                    plan: plan.clone(),
                },
                witness,
            ));
            if ceiling == bound {
                break;
            }
        } else {
            stack.push(SearchFrame {
                next_choice: 0,
                checkpoint: order.len() as u32,
                lower_bound: next_bound,
            });
        }
    }
    Ok(best)
}

/// Replay the supplied witness independently. Follow only its chosen edges,
/// distinguish an active ancestor from a completed shared dependency, and
/// reject choices for any class that traversal did not demand.
pub(super) fn verify(graph: &Graph, plan: &[Option<usize>]) -> Result<u64, &'static str> {
    check_size(graph)?;
    let class_count = graph.classes.len();
    if class_count != plan.len() {
        return Err("invalid_plan");
    }
    let mut active = vec![false; plan.len()];
    let mut complete = vec![false; plan.len()];
    let mut stack: Vec<(u32, bool)> = Vec::new();
    let mut bytes = 0u64;
    let mut remaining = MAX_ITEMS;
    for &root in &graph.roots {
        if root >= class_count {
            return Err("invalid_graph");
        }
        stack.push((root as u32, false));
        while let Some((class_u32, leaving)) = stack.pop() {
            let class = class_u32 as usize;
            let choices = &graph.classes[class];
            if leaving {
                complete[class] = true;
                active[class] = false;
                continue;
            }
            if complete[class] {
                continue;
            }
            if std::mem::replace(&mut active[class], true) {
                return Err("cycle");
            }
            let index = plan[class].ok_or("invalid_plan")?;
            let choice = choices.get(index).ok_or("invalid_plan")?;
            remaining = remaining
                .checked_sub(choice.children.len())
                .ok_or("graph_limit")?;
            bytes += u64::from(choice.bytes.ok_or("unknown_bytes")?);
            stack.push((class_u32, true));
            for &child in &choice.children {
                if child >= class_count {
                    return Err("invalid_graph");
                }
                stack.push((child as u32, false));
            }
        }
    }
    if plan
        .iter()
        .zip(complete)
        .any(|(choice, used)| choice.is_some() != used)
    {
        return Err("invalid_plan");
    }
    Ok(bytes)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn choice(bytes: u32, children: &[usize]) -> Choice {
        Choice {
            name: std::sync::Arc::from("fixture"),
            bytes: Some(bytes),
            children: children.to_vec(),
        }
    }

    #[test]
    fn sharing_can_reverse_the_best_single_root_decision() {
        // One consumer prefers a four-byte standalone instruction to a
        // one-byte use plus a four-byte shared definition. Two prefer sharing.
        let mut graph = Graph {
            roots: vec![0],
            classes: vec![
                vec![choice(4, &[]), choice(1, &[2])],
                vec![choice(4, &[]), choice(1, &[2])],
                vec![choice(4, &[3, 3])],
                vec![choice(0, &[])],
            ],
        };
        let single = solve(&graph, 100).unwrap();
        assert_eq!(single.bytes, 4);
        assert_eq!(single.plan, [Some(0), None, None, None]);
        graph.roots = vec![1, 0, 1];
        let shared = solve(&graph, 100).unwrap();
        assert_eq!(shared.bytes, 6);
        assert_eq!(shared.plan, [Some(1), Some(1), Some(0), Some(0)]);
        assert_eq!(verify(&graph, &shared.plan), Ok(shared.bytes));
        assert_eq!(verify(&graph, &[Some(0), Some(0), None, None]), Ok(8));
    }

    #[test]
    fn rejected_and_unreachable_alternatives_are_distinct() {
        let mut graph = Graph {
            roots: vec![0],
            classes: vec![
                vec![choice(0, &[])],
                vec![Choice {
                    name: std::sync::Arc::from("unpriced"),
                    bytes: None,
                    children: vec![],
                }],
            ],
        };
        let result = solve(&graph, 1).unwrap();
        assert_eq!(result.bytes, 0);
        assert_eq!(verify(&graph, &result.plan), Ok(0));
        graph.classes[0].push(choice(10, &[1]));
        assert_eq!(solve(&graph, 100), Err("unknown_bytes"));
        assert_eq!(verify(&graph, &[Some(1), Some(0)]), Err("unknown_bytes"));
        graph.classes[1][0] = choice(1, &[0]);
        assert_eq!(solve(&graph, 100), Err("cycle"));
        assert_eq!(verify(&graph, &[Some(1), Some(0)]), Err("cycle"));
        graph.classes[1][0] = choice(1, &[2]);
        assert_eq!(solve(&graph, 100), Err("invalid_graph"));
        assert_eq!(verify(&graph, &[Some(1), Some(0)]), Err("invalid_graph"));
        graph.classes[1].clear();
        assert_eq!(solve(&graph, 100), Err("invalid_graph"));
        graph.roots = vec![2];
        assert_eq!(solve(&graph, 100), Err("invalid_graph"));
    }

    #[test]
    fn a_partial_incumbent_is_not_a_certificate() {
        let graph = Graph {
            roots: vec![0],
            classes: vec![vec![choice(8, &[]), choice(1, &[1])], vec![choice(1, &[])]],
        };
        assert_eq!(solve(&graph, 1), Err("budget"));
        let answer = solve(&graph, 3).unwrap();
        assert_eq!(answer.bytes, 2);
        assert_eq!(verify(&graph, &answer.plan), Ok(2));
        assert_eq!(verify(&graph, &[Some(1), None]), Err("invalid_plan"));
        assert_eq!(verify(&graph, &[Some(0), Some(0)]), Err("invalid_plan"));
        assert_eq!(verify(&graph, &[Some(2), None]), Err("invalid_plan"));
        assert_eq!(verify(&graph, &[Some(0)]), Err("invalid_plan"));
    }

    #[test]
    fn cross_dependent_siblings_are_charged_once_in_either_order() {
        for children in [[1, 2], [2, 1]] {
            let graph = Graph {
                roots: vec![0, 2],
                classes: vec![
                    vec![choice(1, &children)],
                    vec![choice(u32::MAX, &[2])],
                    vec![choice(u32::MAX, &[])],
                ],
            };
            let result = solve(&graph, 10).unwrap();
            assert_eq!(result.bytes, 2 * u64::from(u32::MAX) + 1);
            assert_eq!(verify(&graph, &result.plan), Ok(result.bytes));
        }
    }

    #[test]
    fn deep_chains_do_not_use_the_native_call_stack() {
        let length = 4096;
        let mut classes = vec![vec![choice(0, &[])]];
        for class in 1..length {
            classes.push(vec![choice(1, &[class - 1])]);
        }
        let graph = Graph {
            roots: vec![length - 1],
            classes,
        };
        let result = solve(&graph, 10_000).unwrap();
        assert_eq!(result.bytes, 4095);
        assert_eq!(verify(&graph, &result.plan), Ok(4095));
        let oversized = Graph {
            roots: Vec::new(),
            classes: vec![Vec::new(); MAX_CLASSES + 1],
        };
        assert_eq!(solve(&oversized, 1), Err("graph_limit"));
    }

    #[test]
    fn compact_search_frame_and_300_class_shared_diamond() {
        assert_eq!(std::mem::size_of::<SearchFrame>(), 16);
        // Classes 0..297 form a 297-class chain (class 0 = 0B leaf, class k = 1B -> k-1).
        // Classes 297 and 298 are two consumers that either emit standalone 4B or share
        // class 296 via 1B edges; class 299 joins both consumers (0B).
        let mut classes = vec![vec![choice(0, &[])]];
        for class in 1..297 {
            classes.push(vec![choice(1, &[class - 1])]);
        }
        classes.push(vec![choice(4, &[]), choice(1, &[296])]);
        classes.push(vec![choice(4, &[]), choice(1, &[296])]);
        classes.push(vec![choice(0, &[297, 298])]);
        // Only root 299: standalone 4 + 4 = 8 beats 1 + 1 + 296 = 298.
        let graph = Graph {
            roots: vec![299],
            classes,
        };
        let standalone = solve(&graph, 2000).unwrap();
        assert_eq!(standalone.bytes, 8);
        assert_eq!(verify(&graph, &standalone.plan), Ok(8));

        // When root 296 is also demanded, sharing reverses both decisions: 296 + 1 + 1 = 298 vs 296 + 8 = 304.
        let mut shared_graph = graph;
        shared_graph.roots = vec![299, 296];
        let shared = solve(&shared_graph, 2000).unwrap();
        assert_eq!(shared.bytes, 298);
        assert_eq!(shared.plan[297], Some(1));
        assert_eq!(shared.plan[298], Some(1));
        assert_eq!(verify(&shared_graph, &shared.plan), Ok(298));
    }
}
