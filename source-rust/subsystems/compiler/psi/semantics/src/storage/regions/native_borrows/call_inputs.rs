// Walks callers backwards from a necessary borrow block to detect when a
// scalar parameter can only receive an expired-storage address.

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

const VISITED_CALL_INPUT_INLINE_LIMIT: usize = 16;
const EMPTY_VISITED_CALL_INPUT_SLOT: u32 = u32::MAX;

fn hash_call_input_key(key: (MachineId, ValueId)) -> u64 {
    use std::hash::BuildHasher as _;
    arena::BuildIndexHasher.hash_one(key)
}

#[derive(Default)]
struct VisitedCallInputSet {
    entries: Vec<(MachineId, ValueId)>,
    slots: Option<std::sync::Arc<[u32]>>,
}

impl VisitedCallInputSet {
    fn encode_slot(entry_index: usize) -> u32 {
        u32::try_from(entry_index)
            .ok()
            .filter(|&slot| slot != EMPTY_VISITED_CALL_INPUT_SLOT)
            .expect("VisitedCallInputSet entry index fits in u32 slot")
    }

    fn insert(&mut self, key: (MachineId, ValueId)) -> bool {
        if self.slots.is_none() {
            if self.entries.contains(&key) {
                return false;
            }
            self.entries.push(key);
            if self.entries.len() > VISITED_CALL_INPUT_INLINE_LIMIT {
                self.rebuild_slots((VISITED_CALL_INPUT_INLINE_LIMIT * 2).next_power_of_two() * 2);
            }
            return true;
        }
        if let Some(slots) = &self.slots
            && (self.entries.len() + 1) * 10 > slots.len() * 7
        {
            self.rebuild_slots(slots.len() * 2);
        }
        let slots = std::sync::Arc::get_mut(self.slots.as_mut().expect("promoted slots exist"))
            .expect("VisitedCallInputSet slots uniquely owned");
        let mask = slots.len() - 1;
        let mut slot_position = (hash_call_input_key(key) as usize) & mask;
        loop {
            let slot_value = slots[slot_position];
            if slot_value == EMPTY_VISITED_CALL_INPUT_SLOT {
                let entry_index = self.entries.len();
                self.entries.push(key);
                slots[slot_position] = Self::encode_slot(entry_index);
                return true;
            }
            if self.entries[slot_value as usize] == key {
                return false;
            }
            slot_position = (slot_position + 1) & mask;
        }
    }

    fn rebuild_slots(&mut self, capacity: usize) {
        let mut slots = vec![EMPTY_VISITED_CALL_INPUT_SLOT; capacity];
        let mask = capacity - 1;
        for (entry_index, &entry_key) in self.entries.iter().enumerate() {
            let mut slot_position = (hash_call_input_key(entry_key) as usize) & mask;
            while slots[slot_position] != EMPTY_VISITED_CALL_INPUT_SLOT {
                slot_position = (slot_position + 1) & mask;
            }
            slots[slot_position] = Self::encode_slot(entry_index);
        }
        self.slots = Some(std::sync::Arc::from(slots));
    }
}

#[test]
fn visited_call_input_set_promotes_past_inline_threshold() {
    let mut visited = VisitedCallInputSet::default();
    for step in 1..=48u64 {
        let key = (
            MachineId::new((step / 3) + 1).unwrap(),
            ValueId::new(step * 5 + 1).unwrap(),
        );
        assert!(visited.insert(key));
        assert!(!visited.insert(key));
    }
    assert!(visited.slots.is_some());
    for step in 1..=48u64 {
        let key = (
            MachineId::new((step / 3) + 1).unwrap(),
            ValueId::new(step * 5 + 1).unwrap(),
        );
        assert!(!visited.insert(key));
    }
    assert!(visited.insert((MachineId::new(99).unwrap(), ValueId::new(100).unwrap())));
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
    let mut visited = VisitedCallInputSet::default();
    let mut pending = vec![(borrower, formal)];
    while let Some((callee, formal)) = pending.pop() {
        if !visited.insert((callee.id, formal)) {
            continue;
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
