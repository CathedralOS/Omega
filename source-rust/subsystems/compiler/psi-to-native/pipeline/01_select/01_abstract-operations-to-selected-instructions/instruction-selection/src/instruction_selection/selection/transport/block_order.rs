use super::super::SelectedInstructionError;

pub(crate) fn derive(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
) -> Result<Vec<usize>, SelectedInstructionError> {
    let entry = source
        .block_index(source.entry_block)
        .ok_or(SelectedInstructionError::custody())?;
    let mut outgoing = Vec::with_capacity(source.blocks.len());
    for block in &source.blocks {
        outgoing.push(
            super::super::structural_successors(&block.terminator)
                .map(|(target, _)| {
                    source
                        .block_index(target)
                        .ok_or(SelectedInstructionError::custody())
                })
                .collect::<Result<Vec<_>, _>>()?,
        );
    }
    ordered_blocks(&outgoing, entry).ok_or(SelectedInstructionError::custody())
}

// Keep the existing preference for the lowest ready block. Cycles still use
// the first unselected block in the authored depth-first fallback order.
fn ordered_blocks(outgoing: &[Vec<usize>], entry: usize) -> Option<Vec<usize>> {
    let mut remaining = vec![0usize; outgoing.len()];
    for targets in outgoing {
        for target in targets {
            *remaining.get_mut(*target)? += 1;
        }
    }
    let mut visited = vec![false; outgoing.len()];
    let mut pending = vec![(entry, false)];
    let mut postorder = Vec::with_capacity(outgoing.len());
    while let Some((block, expanded)) = pending.pop() {
        if expanded {
            postorder.push(block);
            continue;
        }
        if *visited.get(block)? {
            continue;
        }
        visited[block] = true;
        pending.push((block, true));
        pending.extend(outgoing[block].iter().rev().map(|target| (*target, false)));
    }
    if postorder.len() != outgoing.len() {
        return None;
    }
    postorder.reverse();
    let mut ready: std::collections::BinaryHeap<std::cmp::Reverse<usize>> = remaining
        .iter()
        .enumerate()
        .filter_map(|(block, count)| (*count == 0).then_some(std::cmp::Reverse(block)))
        .collect();
    let mut selected = vec![false; outgoing.len()];
    let mut order = Vec::with_capacity(outgoing.len());
    let mut fallback_position = 0;
    let mut next = entry;
    loop {
        selected[next] = true;
        order.push(next);
        // Count and retire parallel edges together. A predecessor is done
        // only after all of its outgoing edges have been accounted for.
        for &target in &outgoing[next] {
            remaining[target] -= 1;
            if remaining[target] == 0 && !selected[target] {
                ready.push(std::cmp::Reverse(target));
            }
        }
        if order.len() == outgoing.len() {
            return Some(order);
        }
        let mut next_ready = None;
        while let Some(std::cmp::Reverse(block)) = ready.pop() {
            if !selected[block] {
                next_ready = Some(block);
                break;
            }
        }
        next = if let Some(block) = next_ready {
            block
        } else {
            while selected[*postorder.get(fallback_position)?] {
                fallback_position += 1;
            }
            postorder[fallback_position]
        };
    }
}

#[cfg(test)]
mod tests;
