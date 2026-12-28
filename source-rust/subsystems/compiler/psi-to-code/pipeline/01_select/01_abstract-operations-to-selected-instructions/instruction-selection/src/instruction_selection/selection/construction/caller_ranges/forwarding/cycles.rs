// Closes value ranges over strongly connected components of simultaneous
// block-parameter scalar copies after acyclic `Forwarding::propagate` stalls.

use super::{Forwarding, NO_ENTRY, ValueDefinitionSite, ValueRange};

// Compressed sparse row (CSR) table of pending incoming parent edges per entry.
struct InputCsr {
    offsets: Vec<u32>, // Length `entry_count + 1`; node `i`'s parents live in `sources[offsets[i]..offsets[i+1]]`.
    sources: Vec<u32>,
}

impl InputCsr {
    fn of(&self, node: u32) -> &[u32] {
        let start = self.offsets[node as usize] as usize;
        let end = self.offsets[node as usize + 1] as usize;
        &self.sources[start..end]
    }
}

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

    let Some((order, inputs)) = pending_graph(graph) else {
        return;
    };
    let mut owner = vec![NO_ENTRY; graph.entries.len()];
    let mut group: Vec<u32> = Vec::new();
    for root in order.into_iter().rev() {
        if owner[root as usize] != NO_ENTRY {
            continue;
        }
        // Walk the transpose in reverse finish order. Assign a component
        // even if a previous one has already made this node ready.
        group.clear();
        group.push(root);
        owner[root as usize] = root;
        let mut next = 0;
        while next < group.len() {
            let node = group[next];
            next += 1;
            for &parent in inputs.of(node) {
                if owner[parent as usize] == NO_ENTRY {
                    owner[parent as usize] = root;
                    group.push(parent);
                }
            }
        }
        if graph.entries[root as usize].pending == 0 {
            continue;
        }
        let Some(bound) = invariant(graph, &inputs, &owner, &group) else {
            continue;
        };
        // Publish the whole group before a dependent call reads any member.
        for &node in &group {
            let entry = &mut graph.entries[node as usize];
            entry.range = entry.range.intersect(bound).expect("checked component");
            entry.pending = 0;
        }
        graph.propagate(&mut group);
    }
}

// Only pending edges participate. Every resolved edge already contributed
// its actual, possibly guarded, range to the destination's incoming union.
// Use an explicit stack so a long chain cannot exhaust the compiler stack.
fn pending_graph(graph: &Forwarding) -> Option<(Vec<u32>, InputCsr)> {
    let entry_count = graph.entries.len();
    if entry_count >= NO_ENTRY as usize {
        return None;
    }
    let mut offsets = vec![0u32; entry_count + 1];
    let mut raw_edges: Vec<(u32, u32)> = Vec::new();
    let mut seen = vec![false; entry_count];
    let mut order: Vec<u32> = Vec::new();
    let mut stack: Vec<(u32, bool)> = Vec::new();
    for (root_index, entry) in graph.entries.iter().enumerate() {
        if entry.pending == 0 || seen[root_index] {
            continue;
        }
        stack.push((root_index as u32, false));
        while let Some((node, finished)) = stack.pop() {
            if finished {
                order.push(node);
            } else if !seen[node as usize] {
                seen[node as usize] = true;
                stack.push((node, true));
                for (child, _) in
                    super::outgoing(&graph.edges, graph.entries[node as usize].parameter)
                {
                    offsets[child as usize + 1] = offsets[child as usize + 1].checked_add(1)?;
                    raw_edges.push((child, node));
                    stack.push((child, false));
                }
            }
        }
    }
    let mut running = 0u32;
    for offset in &mut offsets[1..] {
        running = running.checked_add(*offset)?;
        *offset = running;
    }
    let mut cursors = offsets[..entry_count].to_vec();
    let mut sources = vec![0u32; running as usize];
    for (child, parent) in raw_edges {
        let slot = cursors[child as usize] as usize;
        sources[slot] = parent;
        cursors[child as usize] += 1;
    }
    Some((order, InputCsr { offsets, sources }))
}

fn invariant(
    graph: &Forwarding,
    inputs: &InputCsr,
    owner: &[u32],
    group: &[u32],
) -> Option<ValueRange> {
    let root = group[0];
    let first = graph.entries[root as usize].parameter;
    for &node in group {
        let entry = &graph.entries[node as usize];
        let ValueDefinitionSite::BlockParameter { .. } = entry.parameter.definition else {
            // A recursive call is not a block transfer.
            return None;
        };
        if entry.parameter.machine != first.machine || entry.parameter.scalar != first.scalar {
            return None;
        }
        if inputs.of(node).iter().any(|&parent| {
            owner[parent as usize] != root && graph.entries[parent as usize].pending != 0
        }) {
            return None;
        }
    }
    // Each internal transfer copies a member's prior value. The hull of
    // all external inputs contains the initial values and is preserved by
    // every such copy. Without an external input there is no base case.
    let bound = group
        .iter()
        .filter_map(|&node| graph.entries[node as usize].incoming)
        .reduce(ValueRange::union)?;
    group
        .iter()
        .all(|&node| {
            graph.entries[node as usize]
                .range
                .intersect(bound)
                .is_some()
        })
        .then_some(bound)
}
