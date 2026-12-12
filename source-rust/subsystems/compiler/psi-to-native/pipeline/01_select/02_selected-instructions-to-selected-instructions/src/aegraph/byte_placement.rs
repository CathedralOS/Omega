//! Independent placement witness for a lower-bound solution. This works
//! solely on captured alternative data. No production scheduler calls.
use super::byte_oracle::{Graph, Solution};

/// A direct output can overwrite any input with cutoff zero. Pick a
/// distinct mandatory input per root. At most one of these roots can
/// write directly. Every other read must already have been saved, or
/// computed into a temporary, costing at least one copy per root.
/// A root with an input and a literal may pay the cheaper premium to
/// reconstruct the literal instead. Ignore all other ambiguous reads.
pub(super) fn placement_floor(graph: &Graph, cutoffs: &str, copy: u32) -> Option<u64> {
    let mut limits = cutoffs.strip_prefix(',')?.split(',');
    // The scalar proof assumes a single register bank.
    if graph
        .classes
        .iter()
        .flatten()
        .any(|choice| choice.name.starts_with("vector~") || choice.name.starts_with("Vec"))
    {
        return None;
    }
    let mut exposed = vec![false; graph.classes.len()];
    let mut required_input = vec![None; graph.classes.len()];
    let mut literal_premium = vec![None; graph.classes.len()];
    for (class, choices) in graph.classes.iter().enumerate() {
        for choice in choices {
            if choice.name.starts_with("input~") || choice.name.starts_with("vector~") {
                let cutoff = limits.next()?.parse::<usize>().ok()?;
                if cutoff > graph.roots.len() {
                    return None;
                }
                if choices.len() == 1 {
                    required_input[class] = Some(cutoff);
                }
                exposed[class] = choices.len() == 1 && cutoff == 0;
                if cutoff == 0
                    && choices.len() == 2
                    && let Some(literal) = choices
                        .iter()
                        .find(|other| other.name.starts_with("Const(") && other.children.is_empty())
                {
                    literal_premium[class] =
                        Some(copy.min(literal.bytes?.saturating_sub(choice.bytes?)));
                }
            }
        }
    }
    if limits.next().is_some() {
        return None;
    }
    let mut counted = vec![false; graph.classes.len()];
    let mut total = 0u64;
    let mut largest = 0u32;
    for &root in &graph.roots {
        if std::mem::replace(&mut counted[root], true) {
            continue;
        }
        if let Some(premium) = literal_premium[root] {
            total += u64::from(premium);
            largest = largest.max(premium);
            continue;
        }
        let [choice] = graph.classes[root].as_slice() else {
            continue;
        };
        if let Some(input) = std::iter::once(root)
            .chain(choice.children.iter().copied())
            .find(|&class| exposed[class])
        {
            exposed[input] = false;
            total += u64::from(copy);
            largest = copy;
        }
    }
    // The last reader need not move. Give it the largest saving.
    let mut floor = total - u64::from(largest);
    // In a parallel assignment of distinct inputs, at most k destinations
    // precede output k. If more than k+1 inputs can overlap that output
    // and all later ones, each additional input needs a preservation copy.
    // Count only distinct roots forced to copy an external input. Extra
    // computations or duplicate outputs cannot increase the k slots.
    // Both bounds can charge the same move, so take their maximum.
    let mut mandatory = required_input
        .into_iter()
        .zip(counted)
        .filter_map(|(cutoff, root)| cutoff.filter(|_| root))
        .collect::<Vec<_>>();
    mandatory.sort_unstable();
    for (index, cutoff) in mandatory.into_iter().enumerate() {
        floor = floor.max(index.saturating_sub(cutoff) as u64 * u64::from(copy));
    }
    Some(floor)
}

/// An external input records the first output whose destination could reuse
/// its home. Later destinations could reuse it too. A witness must finish
/// all reads of that input before writing any such destination. The action
/// doing the write may itself read the input first.
pub(super) fn witness(
    graph: &Graph,
    solution: &Solution,
    cutoffs: &str,
    saves: usize,
) -> Option<(Vec<usize>, Vec<usize>)> {
    if graph.classes.len() > 64 || cutoffs.is_empty() {
        return None;
    }
    let mut limits = cutoffs.strip_prefix(',')?.split(',');
    let mut inputs = vec![None; graph.classes.len()];
    for (class, alternatives) in graph.classes.iter().enumerate() {
        for (index, choice) in alternatives.iter().enumerate() {
            if choice.name.starts_with("input~") || choice.name.starts_with("vector~") {
                let cutoff = limits.next()?.parse::<usize>().ok()?;
                if cutoff > graph.roots.len() {
                    return None;
                }
                if solution.plan[class] == Some(index) {
                    inputs[class] = Some(cutoff);
                }
            }
        }
    }
    if limits.next().is_some() {
        return None;
    }

    let mut first = vec![None; graph.classes.len()];
    for (position, &root) in graph.roots.iter().enumerate() {
        first[root].get_or_insert(position);
    }
    // Enumerate which rooted inputs to save before any writes. Each
    // saved input pays one extra copy, and its destination is filled
    // from scratch after all raw reads. Exhaustion proves nothing.
    let candidates = (0..inputs.len())
        .filter(|&class| inputs[class].is_some() && first[class].is_some())
        .collect::<Vec<_>>();
    if saves > candidates.len() {
        return None;
    }
    let mut indices = (0..saves).collect::<Vec<_>>();
    for _ in 0..4096 {
        let saved = indices
            .iter()
            .map(|&index| candidates[index])
            .collect::<Vec<_>>();
        if let Some(order) = direct_order(graph, solution, &inputs, &first, &saved) {
            return Some((saved, order));
        }
        let pivot = (0..saves)
            .rev()
            .find(|&index| indices[index] < candidates.len() - saves + index)?;
        indices[pivot] += 1;
        for index in pivot + 1..saves {
            indices[index] = indices[index - 1] + 1;
        }
    }
    None
}

fn direct_order(
    graph: &Graph,
    solution: &Solution,
    inputs: &[Option<usize>],
    first: &[Option<usize>],
    saved: &[usize],
) -> Option<Vec<usize>> {
    let mut written = vec![false; graph.classes.len()];
    for &class in saved {
        written[class] = true;
    }
    let mut pending = Vec::new();
    for (class, &chosen) in solution.plan.iter().enumerate() {
        if let Some(index) = chosen
            && !written[class]
            && (inputs[class].is_none() || first[class].is_some())
        {
            pending.push((class, &graph.classes[class][index]));
        }
    }
    // Issue a ready computation, or a copy from an external input into
    // its first destination. Every other result copy reads this live
    // destination after all raw inputs are consumed. The oracle already
    // charged these copies. A deadlock leaves the placement unproved.
    let mut order = Vec::with_capacity(pending.len());
    while !pending.is_empty() {
        let ready = pending.iter().position(|&(class, choice)| {
            choice
                .children
                .iter()
                .all(|&child| inputs[child].is_some() || written[child])
                && !pending.iter().any(|&(other, user)| {
                    // A read of this very copy, or of an earlier live
                    // output, no longer needs the original input home.
                    other != class
                        && std::iter::once(other)
                            .chain(user.children.iter().copied())
                            .any(|input| {
                                input != class
                                    && !written[input]
                                    && inputs[input]
                                        .zip(first[class])
                                        .is_some_and(|(cutoff, position)| cutoff <= position)
                            })
                })
        })?;
        let (class, _) = pending.remove(ready);
        written[class] = true;
        order.push(class);
    }
    Some(order)
}

#[test]
fn a_cycle_between_later_inputs_requires_preservation() {
    let graph = Graph {
        roots: vec![0, 1, 2, 3],
        classes: vec![
            vec![super::byte_oracle::Choice {
                name: "input~0".into(),
                bytes: Some(3),
                children: Vec::new(),
            }];
            4
        ],
    };
    assert_eq!(placement_floor(&graph, ",0,1,2,2", 3), Some(3));
    assert_eq!(placement_floor(&graph, ",0,1,2,3", 3), Some(0));
}

#[test]
fn an_input_must_be_read_before_an_overlapping_result() {
    use super::byte_oracle::{Choice, solve};
    let mut graph = Graph {
        roots: vec![0, 1],
        classes: ["Const(7)~1", "input~0"]
            .map(|name| {
                vec![Choice {
                    name: name.to_owned(),
                    bytes: Some(4),
                    children: Vec::new(),
                }]
            })
            .to_vec(),
    };
    let best = solve(&graph, 20).unwrap();
    assert_eq!(witness(&graph, &best, ",0", 0), Some((vec![], vec![1, 0])));
    assert_eq!(witness(&graph, &best, ",2", 0), Some((vec![], vec![0, 1])));
    assert_eq!(witness(&graph, &best, "", 0), None);
    graph.classes[0][0].name = "input~0".into();
    assert_eq!(witness(&graph, &best, ",0,0", 0), None);
    assert_eq!(placement_floor(&graph, ",0,0", 4), Some(4));
    assert_eq!(placement_floor(&graph, ",0,1", 4), Some(0));
    assert_eq!(placement_floor(&graph, ",0", 4), None);
    graph.roots.push(0);
    assert_eq!(placement_floor(&graph, ",0,0", 4), Some(4));
    graph.classes[0].push(Choice {
        name: "Const(7)~1".into(),
        bytes: Some(4),
        children: Vec::new(),
    });
    assert_eq!(placement_floor(&graph, ",0,0", 4), Some(0));
    graph.classes[0][1].bytes = Some(6);
    assert_eq!(placement_floor(&graph, ",0,0", 4), Some(2));
}
