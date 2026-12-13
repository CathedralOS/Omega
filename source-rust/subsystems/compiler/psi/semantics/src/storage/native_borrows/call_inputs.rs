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
            machine
                .blocks
                .iter()
                .enumerate()
                .map(|(position, block)| (block.id, position)),
            max_span,
        ) {
            return Self::Dense(table);
        }
        let mut pairs: Vec<_> = machine
            .blocks
            .iter()
            .enumerate()
            .map(|(position, block)| (block.id, position))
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
                .map(|position| pairs[position].1),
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
        return machine.block(&block).is_some();
    }
    let lookup = BlockLookup::new(machine);
    let (Some(entry), Some(target)) = (lookup.get(machine.entry), lookup.get(block)) else {
        return false;
    };
    all_paths_reach(machine.blocks.len(), entry, target, |position| {
        machine.blocks[position]
            .terminator
            .successor_target_iter()
            .map(|successor| lookup.get(successor))
    })
}

#[derive(Clone, Copy, Default)]
struct PredecessorRow {
    start: usize,
    remaining_successors: usize,
}

fn all_paths_reach<Successors: Iterator<Item = Option<usize>>>(
    block_count: usize,
    entry: usize,
    target: usize,
    successors: impl Fn(usize) -> Successors,
) -> bool {
    if entry == target {
        return true;
    }
    let mut rows = vec![PredecessorRow::default(); block_count + 1];
    for source in 0..block_count {
        for destination in successors(source) {
            // An unresolved successor still prevents the source from becoming necessary.
            rows[source].remaining_successors += 1;
            if let Some(destination) = destination {
                rows[destination].start += 1;
            }
        }
    }
    // Prefix sums give exclusive ends. Fill each row backwards so its
    // cursor becomes the final start offset, leaving the sentinel at the end.
    let mut edge_count = 0;
    for row in &mut rows {
        edge_count += row.start;
        row.start = edge_count;
    }
    let mut predecessors = vec![0usize; edge_count];
    for source in 0..block_count {
        for destination in successors(source).flatten() {
            rows[destination].start -= 1;
            predecessors[rows[destination].start] = source;
        }
    }

    // The target is necessary even when it loops. Every other block enters
    // the worklist only on the transition from one remaining successor to zero.
    rows[target].remaining_successors = 0;
    let mut required = Vec::with_capacity(block_count);
    required.push(target);
    while let Some(known) = required.pop() {
        for &predecessor in &predecessors[rows[known].start..rows[known + 1].start] {
            let remaining = &mut rows[predecessor].remaining_successors;
            if *remaining == 0 {
                continue;
            }
            *remaining -= 1;
            if *remaining == 0 {
                if predecessor == entry {
                    return true;
                }
                required.push(predecessor);
            }
        }
    }
    false
}

#[test]
fn necessary_block_matches_forward_fixed_point_on_three_blocks() {
    // Enumerate all directed graphs, including self-loops and empty exits.
    for graph in 0..512usize {
        let outgoing = |source: usize| (graph >> (3 * source)) & 7;
        for target in 0..3 {
            let mut necessary = 1usize << target;
            for _ in 0..2 {
                let previous = necessary;
                for source in 0..3 {
                    let edges = outgoing(source);
                    if edges != 0 && edges & !previous == 0 {
                        necessary |= 1 << source;
                    }
                }
            }
            for entry in 0..3 {
                let found = all_paths_reach(3, entry, target, |source| {
                    let edges = outgoing(source);
                    (0..3)
                        .filter(move |&destination| edges & (1usize << destination) != 0)
                        .map(Some)
                });
                assert_eq!(
                    found,
                    necessary & (1 << entry) != 0,
                    "graph {graph}, entry {entry}, target {target}"
                );
            }
        }
    }
}

#[test]
fn necessary_block_counts_parallel_edges_and_keeps_unresolved_exits() {
    let mut edges = [vec![Some(1), Some(1)], vec![Some(2)], vec![Some(2)]];
    assert!(all_paths_reach(3, 0, 2, |source| edges[source]
        .iter()
        .copied()));
    edges[0].push(None);
    assert!(!all_paths_reach(3, 0, 2, |source| edges[source]
        .iter()
        .copied()));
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
