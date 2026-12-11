//! Independent, bounded reference for the sum of reachable node latencies.
//! This intentionally ignores scheduling, copies, spills and legality at emission.
use super::*;

pub(super) fn optimum(graph: &AeGraph, model: &TargetCostModel, roots: &[EClassId]) -> Option<u32> {
    fn visit(graph: &AeGraph, model: &TargetCostModel, order: &[EClassId], needed: &[bool]) -> u32 {
        let Some((&class, rest)) = order.split_last() else {
            return 0;
        };
        if !needed[class.0 as usize] {
            return visit(graph, model, rest, needed);
        }
        graph
            .class_nodes(class)
            .iter()
            .map(|&node_id| {
                let node = graph.node(node_id);
                let (children, count) = node.children();
                let mut next = needed.to_vec();
                for &child in &children[..count] {
                    next[graph.find_const(child).0 as usize] = true;
                }
                model.node_latency(node) + visit(graph, model, rest, &next)
            })
            .min()
            .unwrap()
    }
    let order = graph.topological_order();
    if order.len() > 32
        || order.iter().try_fold(1usize, |choices, &class| {
            choices.checked_mul(graph.class_nodes(class).len())
        })? > 4096
    {
        return None;
    }
    let mut needed = vec![false; graph.class_count()];
    for &root in roots {
        needed[graph.find_const(root).0 as usize] = true;
    }
    Some(visit(graph, model, &order, &needed))
}
