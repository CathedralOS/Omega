//! Close ranges over loops of simultaneous scalar copies. Visit strongly
//! connected components in dependency order, only after ordinary forwarding
//! stalls. All inputs that enter a component must be proved independently.

use super::{Forwarding, ValueDefinitionSite, ValueRange};

pub(super) fn resolve(graph: &mut Forwarding) {
    if !graph.entries.iter().any(|entry| {
        entry.pending != 0
            && matches!(
                entry.parameter.definition,
                ValueDefinitionSite::BlockParameter { .. }
            )
    }) {
        return;
    }

    let (order, inputs) = pending_graph(graph);
    let mut owner = vec![None; graph.entries.len()];
    let mut group = Vec::new();
    for root in order.into_iter().rev() {
        if owner[root].is_some() {
            continue;
        }
        // Walk the transpose in reverse finish order. Assign a component
        // even if a previous one has already made this node ready.
        group.clear();
        group.push(root);
        owner[root] = Some(root);
        let mut next = 0;
        while next < group.len() {
            let node = group[next];
            next += 1;
            for &parent in &inputs[node] {
                if owner[parent].is_none() {
                    owner[parent] = Some(root);
                    group.push(parent);
                }
            }
        }
        if graph.entries[root].pending == 0 {
            continue;
        }
        let Some(bound) = invariant(graph, &inputs, &owner, &group) else {
            continue;
        };
        // Publish the whole group before a dependent call reads any member.
        for &node in &group {
            let entry = &mut graph.entries[node];
            entry.range = entry.range.intersect(bound).expect("checked component");
            entry.pending = 0;
        }
        graph.propagate(&mut group);
    }
}

// Only pending edges participate. Every resolved edge already contributed
// its actual, possibly guarded, range to the destination's incoming union.
// Use an explicit stack so a long chain cannot exhaust the compiler stack.
fn pending_graph(graph: &Forwarding) -> (Vec<usize>, Vec<Vec<usize>>) {
    let mut inputs = vec![Vec::new(); graph.entries.len()];
    let mut seen = vec![false; graph.entries.len()];
    let mut order = Vec::new();
    let mut stack = Vec::new();
    for (root, entry) in graph.entries.iter().enumerate() {
        if entry.pending == 0 || seen[root] {
            continue;
        }
        stack.push((root, false));
        while let Some((node, finished)) = stack.pop() {
            if finished {
                order.push(node);
            } else if !seen[node] {
                seen[node] = true;
                stack.push((node, true));
                for (child, _) in super::outgoing(&graph.edges, graph.entries[node].parameter) {
                    inputs[child].push(node);
                    stack.push((child, false));
                }
            }
        }
    }
    (order, inputs)
}

fn invariant(
    graph: &Forwarding,
    inputs: &[Vec<usize>],
    owner: &[Option<usize>],
    group: &[usize],
) -> Option<ValueRange> {
    let root = group[0];
    let first = graph.entries[root].parameter;
    for &node in group {
        let entry = &graph.entries[node];
        let ValueDefinitionSite::BlockParameter { .. } = entry.parameter.definition else {
            // A recursive call is not a block transfer.
            return None;
        };
        if entry.parameter.machine != first.machine || entry.parameter.scalar != first.scalar {
            return None;
        }
        if inputs[node]
            .iter()
            .any(|&parent| owner[parent] != Some(root) && graph.entries[parent].pending != 0)
        {
            return None;
        }
    }
    // Each internal transfer copies a member's prior value. The hull of
    // all external inputs contains the initial values and is preserved by
    // every such copy. Without an external input there is no base case.
    let bound = group
        .iter()
        .filter_map(|&node| graph.entries[node].incoming)
        .reduce(ValueRange::union)?;
    group
        .iter()
        .all(|&node| graph.entries[node].range.intersect(bound).is_some())
        .then_some(bound)
}
