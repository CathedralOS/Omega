//! Independent, bounded reference for the sum of reachable node latencies.
//! This intentionally ignores scheduling, copies, spills and legality at emission.
use super::*;

pub(super) fn optimum(graph: &AeGraph, model: &TargetCostModel, roots: &[EClassId]) -> Option<u32> {
    fn visit(
        graph: &AeGraph,
        model: &TargetCostModel,
        order: &[EClassId],
        pos_of_class: &[u8],
        needed_mask: u32,
    ) -> u32 {
        let Some((&class, rest)) = order.split_last() else {
            return 0;
        };
        let bit = 1u32 << rest.len();
        if (needed_mask & bit) == 0 {
            return visit(graph, model, rest, pos_of_class, needed_mask);
        }
        let mut best = u32::MAX;
        for &node_id in graph.class_nodes(class) {
            let node = graph.node(node_id);
            let (children, count) = node.children();
            let mut next_mask = needed_mask;
            for &child in &children[..count] {
                let canonical = graph.find_const(child).0 as usize;
                let pos = pos_of_class.get(canonical).copied().unwrap_or(u8::MAX);
                if (pos as usize) < rest.len() {
                    next_mask |= 1u32 << pos;
                }
            }
            let cost = model.node_latency(node).saturating_add(visit(
                graph,
                model,
                rest,
                pos_of_class,
                next_mask,
            ));
            if cost < best {
                best = cost;
            }
        }
        best
    }
    let order = graph.topological_order();
    if order.len() > 32 {
        return None;
    }
    let total_choices = order.iter().try_fold(1usize, |choices, &class| {
        let count = graph.class_nodes(class).len();
        (count > 0).then(|| choices.checked_mul(count)).flatten()
    })?;
    if total_choices > 4096 {
        return None;
    }
    let class_count = graph.class_count();
    let mut stack_pos = [u8::MAX; 64];
    let mut heap_pos: Vec<u8> = Vec::new();
    let pos_of_class: &mut [u8] = if class_count <= stack_pos.len() {
        &mut stack_pos[..class_count]
    } else {
        heap_pos.resize(class_count, u8::MAX);
        heap_pos.as_mut_slice()
    };
    for (idx, &class) in order.iter().enumerate() {
        pos_of_class[class.0 as usize] = idx as u8;
    }
    let mut needed_mask = 0u32;
    for &root in roots {
        let canonical = graph.find_const(root).0 as usize;
        let pos = pos_of_class.get(canonical).copied().unwrap_or(u8::MAX);
        if (pos as usize) >= order.len() {
            return None;
        }
        needed_mask |= 1u32 << pos;
    }
    Some(visit(graph, model, &order, pos_of_class, needed_mask))
}
