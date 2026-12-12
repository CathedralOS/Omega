//! Independent placement witness for a lower-bound solution. This works
//! solely on captured alternative data. No production scheduler calls.
use super::byte_oracle::{Graph, Solution};

/// An external input records the first output whose destination could reuse
/// its home. Later destinations could reuse it too. A witness must finish
/// all reads of that input before writing any such destination. The action
/// doing the write may itself read the input first.
pub(super) fn witness(graph: &Graph, solution: &Solution, cutoffs: &str) -> Option<Vec<usize>> {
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
    let mut pending = Vec::new();
    for (class, &chosen) in solution.plan.iter().enumerate() {
        if let Some(index) = chosen
            && (inputs[class].is_none() || first[class].is_some())
        {
            let choice = &graph.classes[class][index];
            let earliest = choice
                .children
                .iter()
                .filter_map(|&child| inputs[child])
                .chain(inputs[class])
                .min();
            pending.push((class, choice, earliest));
        }
    }
    // Issue a ready computation, or a copy from an external input into
    // its first destination. Every other result copy reads this live
    // destination after all raw inputs are consumed. The oracle already
    // charged these copies. A deadlock leaves the placement unproved.
    let mut written = vec![false; graph.classes.len()];
    let mut order = Vec::with_capacity(pending.len());
    while !pending.is_empty() {
        let ready = pending.iter().position(|&(class, choice, _)| {
            choice
                .children
                .iter()
                .all(|&child| inputs[child].is_some() || written[child])
                && !pending.iter().any(|&(other, _, earliest)| {
                    other != class
                        && earliest
                            .zip(first[class])
                            .is_some_and(|(cutoff, position)| cutoff <= position)
                })
        })?;
        let (class, _, _) = pending.remove(ready);
        written[class] = true;
        order.push(class);
    }
    Some(order)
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
    assert_eq!(witness(&graph, &best, ",0"), Some(vec![1, 0]));
    assert_eq!(witness(&graph, &best, ",2"), Some(vec![0, 1]));
    assert_eq!(witness(&graph, &best, ""), None);
    graph.classes[0][0].name = "input~0".into();
    assert_eq!(witness(&graph, &best, ",0,0"), None);
}
