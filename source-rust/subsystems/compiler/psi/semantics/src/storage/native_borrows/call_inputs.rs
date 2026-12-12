//! Follow a borrowed address back to callers that had to supply that address.
//! A scalar can be forwarded, compared or discarded after its owner returns.
//! Only the operation that forms a borrow imposes a live-storage requirement.
use super::{NativeAddressOrigin, address_origin};
use arena::IdTable;
use semantic_vocabulary::{BlockId, InvocationSite, MachineId, ValueId};
use terminal_psi::{StructuralArgument, TerminalMachine, TerminalModule};

enum BlockLookup {
    Dense(IdTable<BlockId, usize>),
    Sparse(Vec<(BlockId, usize)>),
}

impl BlockLookup {
    fn new(machine: &TerminalMachine) -> Self {
        let max_span = machine.blocks.len().saturating_mul(4).max(64);
        if let Ok(table) = IdTable::from_rows_with_gaps(
            machine.blocks.iter().enumerate().map(|(i, b)| (b.id, i)),
            max_span,
        ) {
            return Self::Dense(table);
        }
        let mut pairs: Vec<_> = machine
            .blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (b.id, i))
            .collect();
        if pairs.len() > 1 && !pairs.is_sorted_by_key(|&(id, _)| id) {
            pairs.sort_unstable_by_key(|&(id, _)| id);
        }
        Self::Sparse(pairs)
    }

    fn get(&self, id: BlockId) -> Option<usize> {
        match self {
            Self::Dense(table) => table.get(id).copied(),
            Self::Sparse(pairs) => pairs
                .binary_search_by_key(&id, |&(key, _)| key)
                .ok()
                .map(|i| pairs[i].1),
        }
    }
}

fn sole_parameter(origin: &NativeAddressOrigin<StructuralArgument>) -> Option<ValueId> {
    let [formal] = origin.parameters.as_slice() else {
        return None;
    };
    (origin.exact && !origin.opaque && !origin.expired && origin.sources.is_empty())
        .then_some(*formal)
}

// An address may be irrelevant on a branch that returns, crashes or loops.
// A predecessor requires the borrow only after all of its successors do.
fn necessary_block(machine: &TerminalMachine, block: BlockId) -> bool {
    if machine.entry == block {
        return true;
    }
    let lookup = BlockLookup::new(machine);
    let (Some(entry_idx), Some(target_idx)) = (lookup.get(machine.entry), lookup.get(block)) else {
        return false;
    };
    let block_count = machine.blocks.len();
    let mut predecessor_offsets = vec![0usize; block_count + 1];
    let mut remaining = vec![0usize; block_count];
    for (block_index, body) in machine.blocks.iter().enumerate() {
        for target in body.terminator.successor_target_iter() {
            remaining[block_index] += 1;
            if let Some(target_slot) = lookup.get(target) {
                predecessor_offsets[target_slot + 1] += 1;
            }
        }
    }
    for block_index in 0..block_count {
        predecessor_offsets[block_index + 1] += predecessor_offsets[block_index];
    }
    let mut predecessor_slots = vec![0usize; predecessor_offsets[block_count]];
    let mut write_cursors = predecessor_offsets[..block_count].to_vec();
    for (block_index, body) in machine.blocks.iter().enumerate() {
        for target in body.terminator.successor_target_iter() {
            if let Some(target_slot) = lookup.get(target) {
                let write_slot = write_cursors[target_slot];
                predecessor_slots[write_slot] = block_index;
                write_cursors[target_slot] = write_slot + 1;
            }
        }
    }
    let mut processed = vec![false; block_count];
    let mut required = vec![target_idx];
    while let Some(known) = required.pop() {
        if processed[known] {
            continue;
        }
        processed[known] = true;
        let preds = &predecessor_slots[predecessor_offsets[known]..predecessor_offsets[known + 1]];
        for &predecessor in preds {
            remaining[predecessor] -= 1;
            if remaining[predecessor] == 0 {
                if predecessor == entry_idx {
                    return true;
                }
                required.push(predecessor);
            }
        }
    }
    false
}

pub fn receives_expired_address(
    module: &TerminalModule,
    borrower: &TerminalMachine,
    block: BlockId,
    origin: &NativeAddressOrigin<StructuralArgument>,
) -> bool {
    let Some(formal) = sole_parameter(origin) else {
        return false;
    };
    if !necessary_block(borrower, block) {
        return false;
    }
    let mut incoming = Vec::new();
    for caller in &module.machines {
        for block in &caller.blocks {
            for call in block.module_invocations() {
                if matches!(
                    call.site,
                    InvocationSite::Operation(_) | InvocationSite::InvokeNoNormal(_)
                ) {
                    incoming.push((call.inputs.callee, caller, block.id, call.inputs.arguments));
                }
            }
        }
    }
    if incoming.is_empty() {
        return false;
    }
    if !incoming.is_sorted_by_key(|&(callee, _, _, _)| callee) {
        incoming.sort_unstable_by_key(|&(callee, _, _, _)| callee);
    }
    let mut visited: Vec<(MachineId, ValueId)> = Vec::new();
    let mut pending = vec![(borrower, formal)];
    while let Some((callee, formal)) = pending.pop() {
        let key = (callee.id, formal);
        if visited.last().is_some_and(|&last| last < key) {
            visited.push(key);
        } else {
            match visited.binary_search(&key) {
                Ok(_) => continue,
                Err(position) => visited.insert(position, key),
            }
        }
        let Some(ordinal) = callee.parameters.iter().position(|p| p.id == formal) else {
            continue;
        };
        let first = incoming.partition_point(|&(target, _, _, _)| target < callee.id);
        for &(_, caller, block, arguments) in incoming[first..]
            .iter()
            .take_while(|&&(target, _, _, _)| target == callee.id)
        {
            let Some(&value) = arguments.get(ordinal) else {
                continue;
            };
            let actual = address_origin(module, caller, value);
            if actual.only_expired_storage() {
                return true;
            }
            if let Some(input) = sole_parameter(&actual)
                && necessary_block(caller, block)
            {
                pending.push((caller, input));
            }
        }
    }
    false
}
