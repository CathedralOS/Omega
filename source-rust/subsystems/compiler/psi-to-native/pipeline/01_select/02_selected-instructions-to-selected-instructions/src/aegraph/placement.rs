//! Schedule the first write of each live result alongside its computation.
//! Later destinations of the same class can copy that live result at the end.
use super::{AeGraph, DpExtraction, EClassId, ENode, VirtualRegisterId};

#[derive(Clone, Copy, Default)]
struct Action {
    predecessors: u64,
    dependencies: u64,
    consumers: u64,
    destination_position: Option<usize>,
    input_last_use: Option<usize>,
}

pub(super) struct Placement {
    pub(super) order: Vec<EClassId>,
    pub(super) deferred: Vec<bool>,
    pub(super) literals: Vec<Option<u64>>,
}

/// The caller makes all external inputs available before issuing any action.
/// A rooted input's action is its output copy, so a consumer of the raw input
/// may precede that action. Unrooted inputs appear first and emit no code.
///
/// Use one machine word per predecessor set to bound the pairwise hazard
/// checks. Larger regions use the scratch fallback.
pub(super) fn schedule(
    graph: &AeGraph,
    dp: &DpExtraction,
    order: &[EClassId],
    outputs: &[(VirtualRegisterId, usize)],
    roots: &[EClassId],
    last_use: &[Option<usize>],
    literal: impl Fn(VirtualRegisterId) -> Option<u64>,
) -> Option<Placement> {
    if order.len() > u64::BITS as usize || outputs.len() != roots.len() {
        return None;
    }
    let mut slots = vec![None; graph.class_count()];
    let mut actions = vec![Action::default(); order.len()];
    for (index, &class) in order.iter().enumerate() {
        let slot = &mut slots[graph.find_const(class).0 as usize];
        if slot.replace(index).is_some() {
            return None;
        }
        let node = graph.node(dp.class_cost(graph, class)?.best_node);
        if let ENode::External(source) | ENode::ExternalVec(source) = node {
            actions[index].input_last_use = Some((*last_use.get(source.0 as usize)?)?);
        }
    }
    let slot_of = |class| slots[graph.find_const(class).0 as usize];
    for (&root, &(_, position)) in roots.iter().zip(outputs) {
        actions[slot_of(root)?]
            .destination_position
            .get_or_insert(position);
    }

    let mut result = Vec::with_capacity(order.len());
    let mut pending = 0u64;
    for (index, &class) in order.iter().enumerate() {
        let action = actions[index];
        if action.input_last_use.is_some() && action.destination_position.is_none() {
            result.push(class);
            continue;
        }
        pending |= 1 << index;
        // Only the copy must protect a rooted input. Earlier consumers
        // can still read the source because the copy blocks every writer
        // that might destroy it. Later ones read the live copy through
        // class_vreg, even when that copy was made into a temporary.
        let mut earliest = action.input_last_use;
        let (children, count) = graph
            .node(dp.class_cost(graph, class)?.best_node)
            .children();
        for &child in &children[..count] {
            let dependency = slot_of(child)?;
            if let Some(position) = actions[dependency].input_last_use {
                if actions[dependency].destination_position.is_some() {
                    actions[dependency].consumers |= 1 << index;
                } else {
                    earliest = Some(earliest.map_or(position, |prior| prior.min(position)));
                }
            } else {
                actions[index].dependencies |= 1 << dependency;
            }
        }
        // A destination can overlap an input that died at or before its
        // original definition. Finish all such reads before the write. The
        // same instruction reads its operands before defining its result.
        if let Some(last) = earliest {
            for (writer, other) in actions.iter_mut().enumerate() {
                if writer != index && other.destination_position.is_some_and(|pos| last <= pos) {
                    other.predecessors |= 1 << index;
                }
            }
        }
    }

    // Break a write hazard by issuing a ready computation into a fresh
    // temporary. Never break a true data dependency. Prefer a reader
    // that unblocks other writes over a constant that cannot help.
    let mut deferred = vec![false; graph.class_count()];
    let mut literals = vec![None; graph.class_count()];
    while pending != 0 {
        let ready = |index: usize| {
            pending & (1 << index) != 0 && pending & actions[index].dependencies == 0
        };
        let index = if let Some(index) = (0..actions.len())
            .find(|&index| ready(index) && pending & actions[index].predecessors == 0)
        {
            index
        } else {
            let blockers = actions
                .iter()
                .enumerate()
                .filter(|(index, _)| pending & (1 << index) != 0)
                .fold(0u64, |mask, (_, action)| mask | action.predecessors);
            // A proved literal can remove a blocking copy's raw read.
            // Keep the hazard if a consumer can still read the raw input.
            let blocking = |index| ready(index) && blockers & (1 << index) != 0;
            if let Some((reader, value)) = (0..actions.len())
                .filter(|&index| blocking(index) && actions[index].consumers & pending == 0)
                .find_map(|index| {
                    let node = graph.node(dp.class_cost(graph, order[index])?.best_node);
                    let ENode::External(source) = node else {
                        return None;
                    };
                    Some((index, literal(source)?))
                })
            {
                literals[graph.find_const(order[reader]).0 as usize] = Some(value);
                for action in &mut actions {
                    action.predecessors &= !(1 << reader);
                }
                continue;
            }
            // Preserve a late destination first. Earlier destinations
            // overlap fewer raw inputs and can break the remaining cycle.
            let index = (0..actions.len())
                .filter(|&index| blocking(index))
                .max_by_key(|&index| actions[index].destination_position)?;
            deferred[graph.find_const(order[index]).0 as usize] = true;
            index
        };
        pending &= !(1 << index);
        result.push(order[index]);
    }
    Some(Placement {
        order: result,
        deferred,
        literals,
    })
}

#[cfg(test)]
mod tests {
    use super::super::{Architecture, TargetCostModel};
    use super::*;

    fn placed(
        graph: &AeGraph,
        roots: &[EClassId],
        last_use: &[Option<usize>],
    ) -> Option<Vec<EClassId>> {
        let outputs = (0..roots.len())
            .map(|position| {
                (
                    VirtualRegisterId((position + last_use.len()) as u32),
                    position,
                )
            })
            .collect::<Vec<_>>();
        let model = TargetCostModel::for_architecture(Architecture::X86_64);
        let dp = DpExtraction::solve_roots(graph, &model, roots);
        let order = dp.schedule_roots(graph, roots);
        schedule(graph, &dp, &order, &outputs, roots, last_use, |_| None)
            .filter(|plan| !plan.deferred.contains(&true))
            .map(|plan| plan.order)
    }

    #[test]
    fn an_input_copy_can_precede_an_independent_constant() {
        let mut graph = AeGraph::with_capacity(2);
        let constant = graph.add(ENode::Const(1));
        let input = graph.add(ENode::External(VirtualRegisterId(0)));
        let roots = [constant, input, input];
        assert_eq!(
            placed(&graph, &roots, &[Some(0)]),
            Some(vec![input, constant])
        );
        assert_eq!(
            placed(&graph, &roots, &[Some(1)]),
            Some(vec![constant, input])
        );
        assert_eq!(placed(&graph, &roots, &[None]), None);
    }

    #[test]
    fn consumers_can_read_before_or_after_a_rooted_input_copy() {
        let mut graph = AeGraph::with_capacity(4);
        let input = graph.add(ENode::External(VirtualRegisterId(0)));
        let other = graph.add(ENode::External(VirtualRegisterId(1)));
        let sum = graph.add(ENode::Add(input, other));
        let difference = graph.add(ENode::Sub(sum, sum));
        assert_eq!(
            placed(&graph, &[input, difference], &[Some(0), Some(1)]),
            Some(vec![other, input, sum, difference])
        );
        assert_eq!(
            placed(&graph, &[input, difference], &[Some(0), Some(0)]),
            Some(vec![other, sum, input, difference])
        );
    }

    #[test]
    fn mutually_overlapping_output_copies_require_preservation() {
        let mut graph = AeGraph::with_capacity(2);
        let first = graph.add(ENode::ExternalVec(VirtualRegisterId(0)));
        let second = graph.add(ENode::ExternalVec(VirtualRegisterId(1)));
        let roots = [first, second];
        assert_eq!(placed(&graph, &roots, &[Some(0), Some(0)]), None);
        let model = TargetCostModel::for_architecture(Architecture::X86_64);
        let dp = DpExtraction::solve_roots(&graph, &model, &roots);
        let outputs = [(VirtualRegisterId(2), 0), (VirtualRegisterId(3), 1)];
        let plan = schedule(
            &graph,
            &dp,
            &roots,
            &outputs,
            &roots,
            &[Some(0), Some(0)],
            |_| None,
        )
        .unwrap();
        assert_eq!(
            plan.deferred.iter().filter(|&&deferred| deferred).count(),
            1
        );
        assert_eq!(
            placed(&graph, &roots, &[Some(2), Some(0)]),
            Some(vec![second, first])
        );
    }

    #[test]
    fn the_full_predecessor_mask_is_usable_and_larger_schedules_fall_back() {
        let mut graph = AeGraph::with_capacity(65);
        let roots = (0..65)
            .map(|value| graph.add(ENode::Const(value)))
            .collect::<Vec<_>>();
        assert_eq!(placed(&graph, &roots[..64], &[]).unwrap(), roots[..64]);
        assert_eq!(placed(&graph, &roots, &[]), None);
    }
}
