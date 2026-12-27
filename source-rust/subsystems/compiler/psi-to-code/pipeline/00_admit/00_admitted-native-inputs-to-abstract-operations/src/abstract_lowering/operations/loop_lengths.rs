// Support module in `operations` that hoists leading loop-invariant descriptor length reads out of read-only loop headers into their unconditional preheader edge.

//! Move the leading descriptor measurements of a loop header to its unconditional
//! incoming edge. Even a zero-trip loop executes these reads in the original order.
use abstract_operations::{AbstractFunction, AbstractOperation};
use semantic_vocabulary::BlockId;
use terminal_psi::{StructuralAccess, StructuralPathSegment};

use super::loop_fusion::{Predecessors, build_predecessor_map, is_pure_header_op};

fn invariant_input(function: &AbstractFunction, operation: &AbstractOperation) -> bool {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset query over full 104-variant AbstractOperation catalog"
    )]
    let (place, path) = match operation {
        AbstractOperation::ByteSequenceLength { source, .. }
        | AbstractOperation::ElementViewLength { source, .. }
            if source.access == StructuralAccess::SharedBorrow =>
        {
            (source.place, &source.path)
        }
        AbstractOperation::StructuralByteSequenceFieldLength { source, path, .. } => {
            (*source, path)
        }
        _ => return false,
    };
    path.iter()
        .all(|segment| matches!(segment, StructuralPathSegment::Field(_)))
        && function
            .structural_parameter(place)
            .is_some_and(|parameter| parameter.access == StructuralAccess::SharedBorrow)
}

fn read_only(operation: &AbstractOperation) -> bool {
    #[allow(
        clippy::wildcard_enum_match_arm,
        reason = "subset query over full 104-variant AbstractOperation catalog"
    )]
    match operation {
        AbstractOperation::Jump {
            structural_bindings,
            cleanup_actions,
            ..
        } => structural_bindings.is_empty() && cleanup_actions.is_empty(),
        AbstractOperation::Conditional {
            when_true,
            when_false,
            ..
        } => [when_true, when_false]
            .iter()
            .all(|edge| edge.structural_bindings.is_empty() && edge.cleanup_actions.is_empty()),
        AbstractOperation::ByteSequenceRead { .. }
        | AbstractOperation::ElementViewRead { .. }
        | AbstractOperation::StructuralByteSequenceFieldLength { .. }
        | AbstractOperation::StructuralByteSequenceFieldRead { .. } => true,
        _ => is_pure_header_op(operation),
    }
}

// `BlockId`s are 1-based and usually dense in `function.blocks`; probe the
// expected slot in O(1) before falling back to binary search after CFG edits.
fn block_index(function: &AbstractFunction, block_id: BlockId) -> Option<usize> {
    if let Some(slot) = usize::try_from(block_id.get())
        .ok()
        .and_then(|value| value.checked_sub(1))
        && function
            .blocks
            .get(slot)
            .is_some_and(|block| block.block == block_id)
    {
        return Some(slot);
    }
    function
        .blocks
        .binary_search_by_key(&block_id, |block| block.block)
        .ok()
}

fn preheader(
    function: &AbstractFunction,
    header: BlockId,
    preds: &Predecessors,
    pending: &mut Vec<BlockId>,
    visited: &mut [usize],
    epoch: &mut usize,
) -> Option<usize> {
    let [first_predecessor, second_predecessor] = preds.get(&header)? else {
        return None;
    };
    'candidate: for (incoming, latch) in [
        (*first_predecessor, *second_predecessor),
        (*second_predecessor, *first_predecessor),
    ] {
        let incoming_index = block_index(function, incoming)?;
        let Some(jump @ AbstractOperation::Jump { target, .. }) =
            function.blocks[incoming_index].operations.last()
        else {
            continue;
        };
        if incoming == header || incoming == latch || *target != header || !read_only(jump) {
            continue;
        }
        // Walk every path into the backedge. Reaching the function entrance or
        // preheader before the header would admit a path bypassing the moved load.
        pending.clear();
        pending.push(latch);
        // Each block starts at most two searches, so epochs fit in usize.
        *epoch += 1;
        let mut reached_header = false;
        while let Some(block_id) = pending.pop() {
            if block_id == header {
                reached_header = true;
                continue;
            }
            let current_index = block_index(function, block_id)?;
            if std::mem::replace(&mut visited[current_index], *epoch) == *epoch {
                continue;
            }
            if block_id == function.entry
                || block_id == incoming
                || !function.blocks[current_index]
                    .operations
                    .iter()
                    .all(read_only)
            {
                continue 'candidate;
            }
            pending.extend(preds.get(&block_id)?);
        }
        if reached_header {
            return Some(incoming_index);
        }
    }
    None
}

pub(super) fn hoist(function: &mut AbstractFunction) {
    if function.blocks.len() < 2 {
        return;
    }
    let mut preds = None;
    let mut pending = Vec::new();
    let mut visited = Vec::new();
    let mut epoch = 0;
    for block_position in 0..function.blocks.len() {
        let block = &function.blocks[block_position];
        if block.block == function.entry {
            continue;
        }
        let count = block
            .operations
            .iter()
            .take_while(|operation| invariant_input(function, operation))
            .count();
        if count == 0 || !block.operations[count..].iter().all(read_only) {
            continue;
        }
        let Some(predecessors) = preds.get_or_insert_with(|| {
            visited.resize(function.blocks.len(), 0);
            build_predecessor_map(function)
        }) else {
            return;
        };
        if let Some(target_position) = preheader(
            function,
            block.block,
            predecessors,
            &mut pending,
            &mut visited,
            &mut epoch,
        ) {
            if block_position < target_position {
                let (left, right) = function.blocks.split_at_mut(target_position);
                let source_operations = &mut left[block_position].operations;
                let destination_operations = &mut right[0].operations;
                let insert_at = destination_operations.len() - 1;
                destination_operations
                    .splice(insert_at..insert_at, source_operations.drain(..count));
            } else {
                let (left, right) = function.blocks.split_at_mut(block_position);
                let destination_operations = &mut left[target_position].operations;
                let source_operations = &mut right[0].operations;
                let insert_at = destination_operations.len() - 1;
                destination_operations
                    .splice(insert_at..insert_at, source_operations.drain(..count));
            }
        }
    }
}
