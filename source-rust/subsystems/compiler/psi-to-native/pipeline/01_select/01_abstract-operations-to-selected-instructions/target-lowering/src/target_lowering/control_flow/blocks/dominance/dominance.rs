use std::collections::VecDeque;
use terminal_semantics::control_graph::immediate_dominators;

pub(crate) fn schedule(
    incoming: &[Vec<usize>],
    outgoing: &[Vec<usize>],
    entry: usize,
) -> Option<Vec<(usize, Option<usize>)>> {
    let solver_order = reverse_postorder(outgoing, entry)?;
    let mut roots = vec![false; incoming.len()];
    *roots.get_mut(entry)? = true;
    let parents = immediate_dominators(incoming, &solver_order, &roots)?;

    let mut order = Vec::with_capacity(incoming.len());
    let mut visited = roots;
    let mut pending = VecDeque::from([entry]);
    while let Some(position) = pending.pop_front() {
        order.push((position, parents[position]));
        for &target in &outgoing[position] {
            if !std::mem::replace(&mut visited[target], true) {
                pending.push_back(target);
            }
        }
    }
    Some(order)
}

// Block numbers can run opposite to control flow. Use graph order for
// convergence while keeping the returned lowering schedule breadth-first.
fn reverse_postorder(outgoing: &[Vec<usize>], entry: usize) -> Option<Vec<usize>> {
    let mut reached = vec![false; outgoing.len()];
    let mut pending = vec![(entry, false)];
    let mut postorder = Vec::with_capacity(outgoing.len());
    while let Some((position, finished)) = pending.pop() {
        if finished {
            postorder.push(position);
        } else if !std::mem::replace(reached.get_mut(position)?, true) {
            let successors = outgoing.get(position)?;
            pending.push((position, true));
            pending.extend(successors.iter().rev().map(|target| (*target, false)));
        }
    }
    postorder.reverse();
    Some(postorder)
}

#[cfg(test)]
mod tests;
