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
    let mut ready: Vec<usize> = remaining
        .iter()
        .enumerate()
        .filter_map(|(block, count)| (*count == 0).then_some(block))
        .collect();
    // Store ready blocks in descending order so the lowest ready block sits at the tail.
    ready.reverse();
    let mut selected = vec![false; outgoing.len()];
    let mut order = Vec::with_capacity(outgoing.len());
    let mut fallback_position = 0;
    let mut next = entry;
    loop {
        selected[next] = true;
        if let Ok(pos) = ready.binary_search_by(|block| next.cmp(block)) {
            ready.remove(pos);
        }
        order.push(next);
        // Count and retire parallel edges together. A predecessor is done
        // only after all of its outgoing edges have been accounted for.
        for &target in &outgoing[next] {
            remaining[target] -= 1;
            if remaining[target] == 0
                && !selected[target]
                && let Err(pos) = ready.binary_search_by(|block| target.cmp(block))
            {
                ready.insert(pos, target);
            }
        }
        if order.len() == outgoing.len() {
            return Some(order);
        }
        next = if let Some(&block) = ready.last() {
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
