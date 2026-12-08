use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterClassId, RegisterOperandAccess};
use selected_instructions::{
    LocalStorageSlotId, SelectedFunction, SelectedInstruction, SelectedInstructionId,
    SelectedInstructionKind, VirtualRegister, VirtualRegisterId,
};
use semantic_vocabulary::{IeeeFloatFormat, ScalarType};

use super::{BitsConversion, RuntimeSpillError, StorageDefinition, StoragePosition};
pub(crate) mod reaching;

#[derive(Debug, Default)]
pub(crate) struct BlockUsePositions {
    pub unpinned: Vec<usize>,
    pub pinned: Vec<usize>,
    pub dedicated: Vec<usize>,
    pub end_of_block: bool,
}

impl BlockUsePositions {
    pub(crate) fn record_use(
        &mut self,
        instruction_index: usize,
        fixed_view: bool,
        flexible: &mut bool,
    ) {
        let recorded = if fixed_view {
            &mut self.pinned
        } else {
            *flexible = true;
            &mut self.unpinned
        };
        if recorded.last() != Some(&instruction_index) {
            recorded.push(instruction_index);
        }
    }
}

pub(crate) fn instruction_block(
    function: &SelectedFunction,
    instruction: SelectedInstructionId,
) -> Option<usize> {
    function.blocks.instruction_block(instruction).or_else(|| {
        function
            .blocks
            .iter()
            .position(|block| super::control(&block.terminator).0.id == instruction)
    })
}

#[derive(Debug)]
pub(crate) struct Assignment {
    pub stores: Vec<LocalStorageSlotId>,
    pub loads: Vec<BlockLoads>,
    pub declares_private: bool,
    pub private: LocalStorageSlotId,
}

#[derive(Debug, Default)]
pub(crate) struct BlockLoads {
    pub instructions: std::collections::BTreeMap<usize, LocalStorageSlotId>,
    pub end_of_block: Option<LocalStorageSlotId>,
}

impl Assignment {
    pub(crate) fn store_slot(&self, definition: usize) -> LocalStorageSlotId {
        self.stores[definition]
    }

    pub(crate) fn load_slot(&self, block: usize, index: usize) -> LocalStorageSlotId {
        self.loads
            .get(block)
            .and_then(|loads| loads.instructions.get(&index).copied())
            .unwrap_or(self.private)
    }

    pub(crate) fn end_of_block_slot(&self, block: usize) -> LocalStorageSlotId {
        self.loads
            .get(block)
            .and_then(|loads| loads.end_of_block)
            .unwrap_or(self.private)
    }
}

const EXISTING: u8 = 1;
const NEW: u8 = 2;

#[derive(Debug, Clone, Copy)]
enum Event {
    ExistingStore,
    ExistingLoad,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum StorePosition {
    Boundary,
    Instruction(usize),
}

struct CandidateAccesses {
    flat_accesses: Vec<(usize, Event)>,
    block_spans: Vec<(usize, u32, u32)>,
    terminal_load_blocks: Vec<usize>,
    store_blocks: Vec<(usize, usize)>,
    load_blocks: Vec<usize>,
    needs_entry_clean_blocks: Vec<usize>,
    is_entry_insensitive: bool,
}

impl CandidateAccesses {
    #[inline]
    fn block_accesses(&self, block_index: usize) -> &[(usize, Event)] {
        match self
            .block_spans
            .binary_search_by_key(&block_index, |&(b, _, _)| b)
        {
            Ok(pos) => {
                let (_, start, end) = self.block_spans[pos];
                &self.flat_accesses[start as usize..end as usize]
            }
            Err(_) => &[],
        }
    }

    #[inline]
    fn has_terminal_load(&self, block_index: usize) -> bool {
        self.terminal_load_blocks
            .binary_search(&block_index)
            .is_ok()
    }

    #[inline]
    fn needs_entry_clean(&self, block_index: usize) -> bool {
        !self.needs_entry_clean_blocks.is_empty()
            && self
                .needs_entry_clean_blocks
                .binary_search(&block_index)
                .is_ok()
    }
}

struct WindowSummary {
    boundary_store: Vec<bool>,
    anchored_stores: Vec<Vec<usize>>,
    last_store: Vec<Option<StorePosition>>,
    has_loads: Vec<bool>,
    needs_entry_new: Vec<bool>,
    store_blocks: Vec<usize>,
    load_blocks: Vec<usize>,
    active_blocks: Vec<usize>,
    is_entry_insensitive: bool,
}

impl WindowSummary {
    fn new(block_count: usize) -> Self {
        Self {
            boundary_store: vec![false; block_count],
            anchored_stores: vec![Vec::new(); block_count],
            last_store: vec![None; block_count],
            has_loads: vec![false; block_count],
            needs_entry_new: vec![false; block_count],
            store_blocks: Vec::new(),
            load_blocks: Vec::new(),
            active_blocks: Vec::new(),
            is_entry_insensitive: true,
        }
    }

    fn reset(&mut self) {
        for &b in &self.active_blocks {
            self.boundary_store[b] = false;
            self.anchored_stores[b].clear();
            self.last_store[b] = None;
            self.has_loads[b] = false;
            self.needs_entry_new[b] = false;
        }
        self.store_blocks.clear();
        self.load_blocks.clear();
        self.active_blocks.clear();
        self.is_entry_insensitive = true;
    }
}

const SCRATCH_ENTRY_MASK: u8 = 0x03;
const SCRATCH_EXIT_SHIFT: u8 = 2;
const SCRATCH_EXIT_MASK: u8 = 0x0C;
const SCRATCH_HAS_EXIT: u8 = 0x10;
const SCRATCH_QUEUED: u8 = 0x20;
const SCRATCH_DIRTY: u8 = 0x40;

struct ShareableScratch {
    state: Vec<u8>,
    touched: Vec<usize>,
    pending: std::collections::VecDeque<usize>,
}

impl ShareableScratch {
    fn new(block_count: usize) -> Self {
        Self {
            state: vec![0; block_count],
            touched: Vec::new(),
            pending: std::collections::VecDeque::with_capacity(block_count.min(64)),
        }
    }

    #[inline]
    fn mark_touched(&mut self, block: usize) {
        if (self.state[block] & SCRATCH_DIRTY) == 0 {
            self.state[block] |= SCRATCH_DIRTY;
            self.touched.push(block);
        }
    }

    #[inline]
    fn set_exit_and_queue(&mut self, block: usize, exit: u8) {
        self.mark_touched(block);
        let s = &mut self.state[block];
        *s = (*s & !SCRATCH_EXIT_MASK) | ((exit & 0x03) << SCRATCH_EXIT_SHIFT) | SCRATCH_HAS_EXIT;
        if (*s & SCRATCH_QUEUED) == 0 {
            *s |= SCRATCH_QUEUED;
            self.pending.push_back(block);
        }
    }

    #[inline]
    fn entry(&self, block: usize) -> u8 {
        self.state[block] & SCRATCH_ENTRY_MASK
    }

    #[inline]
    fn exit_or_entry(&self, block: usize) -> u8 {
        let s = self.state[block];
        if (s & SCRATCH_HAS_EXIT) != 0 {
            (s & SCRATCH_EXIT_MASK) >> SCRATCH_EXIT_SHIFT
        } else {
            s & SCRATCH_ENTRY_MASK
        }
    }

    fn reset(&mut self) {
        self.pending.clear();
        for b in self.touched.drain(..) {
            self.state[b] = 0;
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn assign(
    function: &SelectedFunction,
    victim: VirtualRegisterId,
    definitions: &[StorageDefinition],
    uses: &[BlockUsePositions],
    shared_reload: &[bool],
    span_closes: &[Vec<usize>],
    reuse_slots: bool,
    excluded_slots: &[LocalStorageSlotId],
) -> Assignment {
    let private = LocalStorageSlotId::Spill { register: victim };
    let block_count = function.blocks.len();
    let mut candidate_slots: Vec<LocalStorageSlotId> = Vec::new();
    if reuse_slots {
        for slot in &function.local_storage_slots {
            if slot.byte_size == 8
                && slot.alignment == 8
                && matches!(slot.id, LocalStorageSlotId::Spill { register } if register != victim)
                && !excluded_slots.contains(&slot.id)
                && !candidate_slots.contains(&slot.id)
            {
                candidate_slots.push(slot.id);
            }
        }
    }
    if candidate_slots.is_empty() {
        let mut any_emitted_load = false;
        if definitions.is_empty() {
            for (block_index, block) in function.blocks.iter().enumerate() {
                let positions = &uses[block_index];
                if positions.end_of_block {
                    any_emitted_load = true;
                    break;
                }
                if positions.unpinned.is_empty()
                    && positions.pinned.is_empty()
                    && positions.dedicated.is_empty()
                {
                    continue;
                }
                for &index in positions
                    .unpinned
                    .iter()
                    .chain(&positions.pinned)
                    .chain(&positions.dedicated)
                {
                    if index < block.instructions.len()
                        && loads_before(uses, shared_reload, span_closes, block_index, index)
                    {
                        any_emitted_load = true;
                        break;
                    }
                }
                if any_emitted_load {
                    break;
                }
            }
        }
        return Assignment {
            stores: vec![private; definitions.len()],
            loads: Vec::new(),
            declares_private: !definitions.is_empty() || any_emitted_load,
            private,
        };
    }
    let mut emitted: Vec<Vec<usize>> = vec![Vec::new(); block_count];
    for (block_index, block) in function.blocks.iter().enumerate() {
        let positions = &uses[block_index];
        if positions.unpinned.is_empty()
            && positions.pinned.is_empty()
            && positions.dedicated.is_empty()
        {
            continue;
        }
        let row = &mut emitted[block_index];
        for &index in positions
            .unpinned
            .iter()
            .chain(&positions.pinned)
            .chain(&positions.dedicated)
        {
            if index < block.instructions.len()
                && loads_before(uses, shared_reload, span_closes, block_index, index)
            {
                row.push(index);
            }
        }
        row.sort_unstable();
        row.dedup();
    }
    let mut anchored: Vec<Vec<(usize, usize)>> = vec![Vec::new(); block_count];
    let mut boundary: Vec<Vec<usize>> = vec![Vec::new(); block_count];
    let mut def_blocks: Vec<usize> = Vec::with_capacity(definitions.len());
    for (definition, storage) in definitions.iter().enumerate() {
        match storage.position {
            StoragePosition::BlockStart => {
                if boundary[storage.block_index].is_empty()
                    && anchored[storage.block_index].is_empty()
                {
                    def_blocks.push(storage.block_index);
                }
                boundary[storage.block_index].push(definition);
            }
            StoragePosition::AfterInstruction(anchor)
            | StoragePosition::AfterUseDef {
                instruction: anchor,
                ..
            } => {
                if let Some(index) = function
                    .blocks
                    .instruction_index_in_block(storage.block_index, anchor)
                {
                    if boundary[storage.block_index].is_empty()
                        && anchored[storage.block_index].is_empty()
                    {
                        def_blocks.push(storage.block_index);
                    }
                    anchored[storage.block_index].push((index, definition));
                }
            }
        }
    }
    def_blocks.sort_unstable();
    for &b in &def_blocks {
        if anchored[b].len() > 1 {
            anchored[b].sort_by_key(|&(inst_idx, _)| inst_idx);
        }
    }
    let max_block_id = function
        .blocks
        .iter()
        .map(|block| block.id.0 as usize)
        .max()
        .unwrap_or(0);
    let mut block_positions = vec![u32::MAX; max_block_id + 1];
    for (block_index, block) in function.blocks.iter().enumerate() {
        block_positions[block.id.0 as usize] = block_index as u32;
    }
    let mut successors: Vec<BlockSuccessors> = Vec::with_capacity(block_count);
    for block in &function.blocks {
        let mut row = BlockSuccessors::default();
        for successor in super::control(&block.terminator).1.into_iter().flatten() {
            if let Some(&pos) = block_positions.get(successor.block.0 as usize)
                && pos != u32::MAX
            {
                row.push(pos);
            }
        }
        successors.push(row);
    }
    let last_definitions: Vec<_> = (0..block_count)
        .map(|block| {
            anchored[block]
                .last()
                .map(|&(_, def)| def)
                .or_else(|| boundary[block].last().copied())
        })
        .collect();
    let entries =
        reaching::DefinitionEntries::compute_with(definitions.len(), &last_definitions, |block| {
            successors[block].as_slice().iter().map(|&pos| pos as usize)
        });
    fn union(parent: &mut [usize], left: usize, right: usize) {
        let left = find(parent, left);
        let right = find(parent, right);
        parent[left] = right;
    }
    fn merge(parent: &mut [usize], state: &[u64]) -> Option<usize> {
        let mut members = reaching::members(state);
        let first = members.next()?;
        for other in members {
            union(parent, first, other);
        }
        Some(first)
    }
    let mut parent: Vec<usize> = (0..definitions.len()).collect();
    let mut window_of_position: Vec<(usize, usize, Option<usize>)> = Vec::new();
    let mut window_of_end: Vec<Option<usize>> = vec![None; block_count];
    let mut state = entries.scratch();
    let mut sampled: Vec<usize> = Vec::new();
    let mut event_positions: Vec<usize> = Vec::new();
    for (block_index, block) in function.blocks.iter().enumerate() {
        let positions = &uses[block_index];
        if positions.unpinned.is_empty()
            && positions.pinned.is_empty()
            && positions.dedicated.is_empty()
            && !positions.end_of_block
        {
            continue;
        }
        sampled.clear();
        sampled.extend(
            positions
                .unpinned
                .iter()
                .chain(&positions.pinned)
                .chain(&positions.dedicated)
                .copied(),
        );
        sampled.sort_unstable();
        sampled.dedup();
        entries.copy_into(block_index, &mut state);
        for &definition in &boundary[block_index] {
            reaching::replace(&mut state, definition);
        }
        event_positions.clear();
        event_positions.extend(
            sampled
                .iter()
                .copied()
                .chain(anchored[block_index].iter().map(|&(idx, _)| idx))
                .filter(|index| *index < block.instructions.len()),
        );
        event_positions.sort_unstable();
        event_positions.dedup();
        let anchored_slice = anchored[block_index].as_slice();
        let mut anchor_pos = 0usize;
        for &index in &event_positions {
            if sampled.binary_search(&index).is_ok() {
                window_of_position.push((block_index, index, merge(&mut parent, &state)));
            }
            while anchor_pos < anchored_slice.len() && anchored_slice[anchor_pos].0 < index {
                anchor_pos += 1;
            }
            while anchor_pos < anchored_slice.len() && anchored_slice[anchor_pos].0 == index {
                reaching::replace(&mut state, anchored_slice[anchor_pos].1);
                anchor_pos += 1;
            }
        }
        if positions.end_of_block {
            window_of_end[block_index] = merge(&mut parent, &state);
        }
    }
    for (_, _, mapped) in &mut window_of_position {
        *mapped = mapped.map(|definition| find(&mut parent, definition));
    }
    for mapped in &mut window_of_end {
        *mapped = mapped.map(|definition| find(&mut parent, definition));
    }
    let mut windows: Vec<std::collections::BTreeSet<usize>> = Vec::new();
    let mut window_index: Vec<usize> = vec![usize::MAX; definitions.len()];
    for definition in 0..definitions.len() {
        let root = find(&mut parent, definition);
        let window = if window_index[root] != usize::MAX {
            window_index[root]
        } else {
            windows.push(std::collections::BTreeSet::new());
            let w = windows.len() - 1;
            window_index[root] = w;
            w
        };
        windows[window].insert(definition);
    }
    let windowless = windows.len();
    windows.push(std::collections::BTreeSet::new());
    let mut assignment = Assignment {
        stores: vec![private; definitions.len()],
        loads: (0..block_count).map(|_| BlockLoads::default()).collect(),
        declares_private: false,
        private,
    };
    let mut window_slot: Vec<LocalStorageSlotId> = vec![private; windows.len()];
    let mut classified_slots: Option<RawCandidateSlots> = None;
    let mut scratch = ShareableScratch::new(block_count);
    let mut load_marks: Vec<Vec<usize>> = vec![Vec::new(); block_count];
    let mut touched_load_blocks: Vec<usize> = Vec::new();
    let mut end_marks = vec![false; block_count];
    let mut touched_end_blocks: Vec<usize> = Vec::new();
    let mut summary = WindowSummary::new(block_count);
    let mut summary_blocks: Vec<usize> = Vec::new();
    for (window, window_definitions) in windows.iter().enumerate() {
        for b in touched_load_blocks.drain(..) {
            load_marks[b].clear();
        }
        for b in touched_end_blocks.drain(..) {
            end_marks[b] = false;
        }
        for &(block_index, index, mapped) in &window_of_position {
            let member = mapped
                .and_then(|root| window_index.get(root).copied())
                .filter(|&w| w != usize::MAX)
                .unwrap_or(windowless);
            if member == window && emitted[block_index].binary_search(&index).is_ok() {
                if load_marks[block_index].is_empty() {
                    touched_load_blocks.push(block_index);
                }
                load_marks[block_index].push(index);
            }
        }
        for &b in &touched_load_blocks {
            let marks = &mut load_marks[b];
            if marks.len() > 1 {
                marks.sort_unstable();
                marks.dedup();
            }
        }
        for (block_index, &mapped) in window_of_end.iter().enumerate() {
            if !uses[block_index].end_of_block {
                continue;
            }
            let member = mapped
                .and_then(|root| window_index.get(root).copied())
                .filter(|&w| w != usize::MAX)
                .unwrap_or(windowless);
            if member == window {
                end_marks[block_index] = true;
                touched_end_blocks.push(block_index);
            }
        }
        let has_loads = !touched_load_blocks.is_empty() || !touched_end_blocks.is_empty();
        if window_definitions.is_empty() && !has_loads {
            window_slot[window] = private;
            continue;
        }
        let mut chosen = None;
        if !candidate_slots.is_empty() {
            let classified = classified_slots
                .get_or_insert_with(|| RawCandidateSlots::scan(function, &candidate_slots));
            summarize_window(
                function,
                &boundary,
                &anchored,
                &def_blocks,
                &touched_load_blocks,
                &touched_end_blocks,
                &mut summary_blocks,
                window_definitions,
                &load_marks,
                &end_marks,
                &mut summary,
            );
            for (slot_idx, &slot) in candidate_slots.iter().enumerate() {
                let Some(accesses) = classified.get(slot_idx) else {
                    continue;
                };
                if shareable(
                    accesses,
                    &summary,
                    &successors,
                    &load_marks,
                    &end_marks,
                    &mut scratch,
                ) {
                    chosen = Some(slot);
                    break;
                }
            }
        }
        let chosen = match chosen {
            Some(slot) => slot,
            None => {
                assignment.declares_private = true;
                private
            }
        };
        window_slot[window] = chosen;
    }
    for (definition, store) in assignment.stores.iter_mut().enumerate() {
        let root = find(&mut parent, definition);
        let window = window_index
            .get(root)
            .copied()
            .filter(|&w| w != usize::MAX)
            .unwrap_or(windowless);
        *store = window_slot[window];
    }
    for &(block_index, index, mapped) in &window_of_position {
        let window = mapped
            .and_then(|root| window_index.get(root).copied())
            .filter(|&w| w != usize::MAX)
            .unwrap_or(windowless);
        assignment.loads[block_index]
            .instructions
            .insert(index, window_slot[window]);
    }
    for (block_index, &mapped) in window_of_end.iter().enumerate() {
        if uses[block_index].end_of_block {
            let window = mapped
                .and_then(|root| window_index.get(root).copied())
                .filter(|&w| w != usize::MAX)
                .unwrap_or(windowless);
            assignment.loads[block_index].end_of_block = Some(window_slot[window]);
        }
    }
    assignment
}

fn find(parent: &mut [usize], member: usize) -> usize {
    let mut root = member;
    while parent[root] != root {
        root = parent[root];
    }
    let mut next = member;
    while parent[next] != next {
        let up = parent[next];
        parent[next] = root;
        next = up;
    }
    root
}

#[allow(clippy::too_many_arguments)]
fn summarize_window(
    function: &SelectedFunction,
    boundary: &[Vec<usize>],
    anchored: &[Vec<(usize, usize)>],
    def_blocks: &[usize],
    touched_load_blocks: &[usize],
    touched_end_blocks: &[usize],
    summary_blocks: &mut Vec<usize>,
    window_definitions: &std::collections::BTreeSet<usize>,
    load_marks: &[Vec<usize>],
    end_marks: &[bool],
    summary: &mut WindowSummary,
) {
    summary.reset();
    summary_blocks.clear();
    summary_blocks.extend_from_slice(def_blocks);
    summary_blocks.extend_from_slice(touched_load_blocks);
    summary_blocks.extend_from_slice(touched_end_blocks);
    summary_blocks.sort_unstable();
    summary_blocks.dedup();
    for &block_index in summary_blocks.iter() {
        let block = &function.blocks[block_index];
        let has_boundary = !boundary[block_index].is_empty()
            && boundary[block_index]
                .iter()
                .any(|definition| window_definitions.contains(definition));
        let block_has_loads = !load_marks[block_index].is_empty() || end_marks[block_index];
        if !has_boundary && anchored[block_index].is_empty() && !block_has_loads {
            continue;
        }
        summary.boundary_store[block_index] = has_boundary;
        let stores = &mut summary.anchored_stores[block_index];
        let inst_len = block.instructions.len();
        for &(index, definition) in &anchored[block_index] {
            if index < inst_len
                && window_definitions.contains(&definition)
                && stores.last() != Some(&index)
            {
                stores.push(index);
            }
        }
        let block_last_store = stores
            .last()
            .copied()
            .map(StorePosition::Instruction)
            .or_else(|| has_boundary.then_some(StorePosition::Boundary));
        summary.last_store[block_index] = block_last_store;
        if block_last_store.is_some() {
            summary.store_blocks.push(block_index);
        }
        summary.has_loads[block_index] = block_has_loads;
        if block_has_loads {
            summary.load_blocks.push(block_index);
            if !has_boundary
                && !stores.first().is_some_and(|&s_idx| {
                    load_marks[block_index]
                        .first()
                        .is_none_or(|&l_idx| s_idx < l_idx)
                })
            {
                summary.needs_entry_new[block_index] = true;
                summary.is_entry_insensitive = false;
            }
        }
        if block_last_store.is_some() || block_has_loads {
            summary.active_blocks.push(block_index);
        }
    }
}

struct RawCandidateSlots {
    invalid: Vec<bool>,
    accesses: Vec<Vec<(usize, usize, Event)>>,
    terminal_loads: Vec<Vec<usize>>,
    finalized: Vec<Option<CandidateAccesses>>,
}

impl RawCandidateSlots {
    fn scan(function: &SelectedFunction, candidates: &[LocalStorageSlotId]) -> Self {
        let count = candidates.len();
        let block_count = function.blocks.len();
        if count == 0 {
            return Self {
                invalid: Vec::new(),
                accesses: Vec::new(),
                terminal_loads: Vec::new(),
                finalized: Vec::new(),
            };
        }
        let max_spill_reg = candidates
            .iter()
            .filter_map(|slot| match slot {
                LocalStorageSlotId::Spill { register } => Some(register.0 as usize),
                _ => None,
            })
            .max()
            .unwrap_or(0);
        let mut slot_lookup = vec![u32::MAX; max_spill_reg + 1];
        for (idx, &slot) in candidates.iter().enumerate() {
            if let LocalStorageSlotId::Spill { register } = slot {
                slot_lookup[register.0 as usize] = idx as u32;
            }
        }
        let lookup_slot = |slot: LocalStorageSlotId| -> Option<usize> {
            match slot {
                LocalStorageSlotId::Spill { register } => slot_lookup
                    .get(register.0 as usize)
                    .copied()
                    .filter(|&idx| idx != u32::MAX)
                    .map(|idx| idx as usize),
                _ => None,
            }
        };

        let mut invalid = vec![false; count];
        let mut accesses: Vec<Vec<(usize, usize, Event)>> = vec![Vec::new(); count];
        let mut terminal_loads: Vec<Vec<usize>> = vec![Vec::new(); count];
        const NO_OWNER: u32 = u32::MAX;
        const MULTI_OWNER: u32 = u32::MAX - 1;
        let mut address_owner: Vec<u32> = Vec::new();
        let mut owner_bits: Vec<u64> = Vec::new();
        let mut first_owner_word = usize::MAX;

        let invalidate = |slot: LocalStorageSlotId, invalid: &mut [bool]| {
            if let Some(idx) = lookup_slot(slot) {
                invalid[idx] = true;
            }
        };

        for block_index in 0..block_count {
            let Some(summary) = function.blocks.block_slot_summary(block_index) else {
                continue;
            };
            for &event in &summary.events {
                match event {
                    selected_instructions::BlockSlotEvent::Store {
                        slot: target,
                        index,
                    } => {
                        if let Some(slot_idx) = lookup_slot(target)
                            && !invalid[slot_idx]
                        {
                            accesses[slot_idx].push((block_index, index, Event::ExistingStore));
                        }
                    }
                    selected_instructions::BlockSlotEvent::Load {
                        slot: target,
                        index,
                    } => {
                        if let Some(slot_idx) = lookup_slot(target)
                            && !invalid[slot_idx]
                        {
                            if index == usize::MAX {
                                terminal_loads[slot_idx].push(block_index);
                            } else {
                                accesses[slot_idx].push((block_index, index, Event::ExistingLoad));
                            }
                        }
                    }
                    selected_instructions::BlockSlotEvent::FrameAddress {
                        slot: target,
                        register,
                    } => {
                        let reg_idx = register.0 as usize;
                        if reg_idx >= address_owner.len() {
                            address_owner.resize(reg_idx + 1, NO_OWNER);
                        }
                        let entry = &mut address_owner[reg_idx];
                        if let Some(slot_idx) = lookup_slot(target)
                            && !invalid[slot_idx]
                        {
                            if *entry == NO_OWNER {
                                *entry = slot_idx as u32;
                                let word = reg_idx >> 6;
                                if word >= owner_bits.len() {
                                    owner_bits.resize(word + 1, 0);
                                }
                                owner_bits[word] |= 1u64 << (reg_idx & 63);
                                first_owner_word = first_owner_word.min(word);
                            } else if *entry != slot_idx as u32 {
                                if *entry < MULTI_OWNER {
                                    invalid[*entry as usize] = true;
                                }
                                invalid[slot_idx] = true;
                                *entry = MULTI_OWNER;
                            }
                        } else {
                            if *entry < MULTI_OWNER {
                                invalid[*entry as usize] = true;
                            }
                            *entry = MULTI_OWNER;
                        }
                    }
                    selected_instructions::BlockSlotEvent::Invalidate { slot: target } => {
                        invalidate(target, &mut invalid);
                    }
                }
            }
        }

        if first_owner_word != usize::MAX {
            let active_owner_bits = &owner_bits[first_owner_word..];
            for block_index in 0..block_count {
                let Some(summary) = function.blocks.block_slot_summary(block_index) else {
                    continue;
                };
                for &(word_idx, non_load_word) in summary.non_load_register_words() {
                    let w = word_idx as usize;
                    if w < first_owner_word {
                        continue;
                    }
                    let Some(&owner_word) = active_owner_bits.get(w - first_owner_word) else {
                        break;
                    };
                    let mut hit = non_load_word & owner_word;
                    while hit != 0 {
                        let bit = hit.trailing_zeros() as usize;
                        hit &= hit - 1;
                        let reg_idx = (w << 6) | bit;
                        let owner = address_owner[reg_idx];
                        if owner < MULTI_OWNER {
                            invalid[owner as usize] = true;
                        }
                    }
                }
                let has_owner_load =
                    summary
                        .loads_register_words()
                        .iter()
                        .any(|&(word_idx, load_w)| {
                            let w = word_idx as usize;
                            w >= first_owner_word
                                && active_owner_bits
                                    .get(w - first_owner_word)
                                    .is_some_and(|&owner_w| (load_w & owner_w) != 0)
                        });
                if !has_owner_load {
                    continue;
                }
                for &(reg, index) in &summary.loads {
                    let Some(&owner) = address_owner.get(reg.0 as usize) else {
                        continue;
                    };
                    if owner >= MULTI_OWNER {
                        continue;
                    };
                    let slot_idx = owner as usize;
                    if invalid[slot_idx] {
                        continue;
                    }
                    if index == usize::MAX {
                        terminal_loads[slot_idx].push(block_index);
                    } else {
                        accesses[slot_idx].push((block_index, index, Event::ExistingLoad));
                    }
                }
            }
        }

        Self {
            invalid,
            accesses,
            terminal_loads,
            finalized: (0..count).map(|_| None).collect(),
        }
    }

    fn get(&mut self, slot_idx: usize) -> Option<&CandidateAccesses> {
        if self.invalid[slot_idx] {
            return None;
        }
        if self.finalized[slot_idx].is_none() {
            let mut raw_accesses = std::mem::take(&mut self.accesses[slot_idx]);
            let mut terminal_load_blocks = std::mem::take(&mut self.terminal_loads[slot_idx]);
            if raw_accesses.len() > 1 {
                raw_accesses.sort_by_key(|&(block_index, idx, _)| (block_index, idx));
                raw_accesses.dedup_by(|a, b| {
                    if a.0 == b.0 && a.1 == b.1 {
                        b.2 = a.2;
                        true
                    } else {
                        false
                    }
                });
            }
            if terminal_load_blocks.len() > 1 {
                terminal_load_blocks.sort_unstable();
                terminal_load_blocks.dedup();
            }
            let mut flat_accesses = Vec::with_capacity(raw_accesses.len());
            let mut block_spans = Vec::new();
            let mut store_blocks = Vec::new();
            let mut load_blocks = Vec::new();
            let mut needs_entry_clean_blocks = Vec::new();
            let mut is_entry_insensitive = true;

            let mut i = 0usize;
            let mut t_i = 0usize;
            while i < raw_accesses.len() {
                let block_index = raw_accesses[i].0;
                while t_i < terminal_load_blocks.len() && terminal_load_blocks[t_i] < block_index {
                    let b = terminal_load_blocks[t_i];
                    load_blocks.push(b);
                    needs_entry_clean_blocks.push(b);
                    is_entry_insensitive = false;
                    t_i += 1;
                }
                let term_load =
                    t_i < terminal_load_blocks.len() && terminal_load_blocks[t_i] == block_index;
                if term_load {
                    t_i += 1;
                }
                let start = flat_accesses.len() as u32;
                let mut last_store = None;
                let mut has_existing_load = false;
                while i < raw_accesses.len() && raw_accesses[i].0 == block_index {
                    let (_, idx, event) = raw_accesses[i];
                    match event {
                        Event::ExistingStore => last_store = Some(idx),
                        Event::ExistingLoad => has_existing_load = true,
                    }
                    flat_accesses.push((idx, event));
                    i += 1;
                }
                let end = flat_accesses.len() as u32;
                block_spans.push((block_index, start, end));
                if let Some(s_idx) = last_store {
                    store_blocks.push((block_index, s_idx));
                }
                if term_load || has_existing_load {
                    load_blocks.push(block_index);
                    if !matches!(flat_accesses[start as usize].1, Event::ExistingStore) {
                        needs_entry_clean_blocks.push(block_index);
                        is_entry_insensitive = false;
                    }
                }
            }
            while t_i < terminal_load_blocks.len() {
                let b = terminal_load_blocks[t_i];
                load_blocks.push(b);
                needs_entry_clean_blocks.push(b);
                is_entry_insensitive = false;
                t_i += 1;
            }
            self.finalized[slot_idx] = Some(CandidateAccesses {
                flat_accesses,
                block_spans,
                terminal_load_blocks,
                store_blocks,
                load_blocks,
                needs_entry_clean_blocks,
                is_entry_insensitive,
            });
        }
        self.finalized[slot_idx].as_ref()
    }
}

#[derive(Clone, Copy, Default)]
struct BlockSuccessors {
    targets: [u32; 2],
    len: u8,
}

impl BlockSuccessors {
    #[inline]
    fn push(&mut self, target: u32) {
        self.targets[self.len as usize] = target;
        self.len += 1;
    }

    #[inline]
    fn as_slice(&self) -> &[u32] {
        &self.targets[..self.len as usize]
    }
}

fn shareable(
    candidate: &CandidateAccesses,
    window: &WindowSummary,
    successors: &[BlockSuccessors],
    load_marks: &[Vec<usize>],
    end_marks: &[bool],
    scratch: &mut ShareableScratch,
) -> bool {
    let check_block = |block_index: usize, initial_state: u8| -> bool {
        let mut state = initial_state;
        if window.boundary_store[block_index] {
            state = NEW;
        }
        let loads = &load_marks[block_index];
        let cand = candidate.block_accesses(block_index);
        let stores = &window.anchored_stores[block_index];
        let mut i_load = 0;
        let mut i_cand = 0;
        let mut i_store = 0;
        loop {
            let next_load = loads.get(i_load).copied().unwrap_or(usize::MAX);
            let next_store = stores.get(i_store).copied().unwrap_or(usize::MAX);
            let next_victim = next_load.min(next_store);
            if state == EXISTING && i_cand < cand.len() && cand[i_cand].0 < next_victim {
                if next_victim == usize::MAX {
                    i_cand = cand.len();
                } else {
                    i_cand += cand[i_cand..].partition_point(|&(idx, _)| idx < next_victim);
                }
            }
            let next_cand = cand.get(i_cand).map(|&(idx, _)| idx).unwrap_or(usize::MAX);
            let index = next_victim.min(next_cand);
            if index == usize::MAX {
                break;
            }
            if next_load == index {
                if state != NEW {
                    return false;
                }
                i_load += 1;
            }
            if next_cand == index {
                match cand[i_cand].1 {
                    Event::ExistingStore => state = EXISTING,
                    Event::ExistingLoad => {
                        if state & NEW != 0 {
                            return false;
                        }
                    }
                }
                i_cand += 1;
            }
            if next_store == index {
                state = NEW;
                i_store += 1;
            }
        }
        if end_marks[block_index] && state != NEW {
            return false;
        }
        if candidate.has_terminal_load(block_index) && state & NEW != 0 {
            return false;
        }
        true
    };

    if window.is_entry_insensitive && candidate.is_entry_insensitive {
        for &block_index in &window.active_blocks {
            if candidate.block_accesses(block_index).is_empty()
                && !candidate.has_terminal_load(block_index)
            {
                continue;
            }
            if !check_block(block_index, 0) {
                return false;
            }
        }
        return true;
    }

    // A block entry cannot simultaneously carry the victim's value (`NEW`) for
    // `window` and keep the slot clean (`EXISTING`) for `candidate`.
    if candidate
        .needs_entry_clean_blocks
        .iter()
        .any(|&block_index| window.needs_entry_new[block_index])
    {
        return false;
    }

    scratch.reset();
    for &block_index in &window.store_blocks {
        scratch.set_exit_and_queue(block_index, NEW);
    }
    for &(block_index, e_idx) in &candidate.store_blocks {
        let exit = match window.last_store[block_index] {
            Some(StorePosition::Instruction(w_idx)) => {
                if e_idx > w_idx {
                    EXISTING
                } else {
                    NEW
                }
            }
            Some(StorePosition::Boundary) | None => EXISTING,
        };
        scratch.set_exit_and_queue(block_index, exit);
    }
    while let Some(block) = scratch.pending.pop_front() {
        scratch.state[block] &= !SCRATCH_QUEUED;
        let exit = scratch.exit_or_entry(block);
        for &destination in successors[block].as_slice() {
            let destination = destination as usize;
            let prev_state = scratch.state[destination];
            let prev_entry = prev_state & SCRATCH_ENTRY_MASK;
            let merged = prev_entry | exit;
            if merged == prev_entry {
                continue;
            }
            if (merged & EXISTING) != 0 && window.needs_entry_new[destination] {
                return false;
            }
            if (merged & NEW) != 0 && candidate.needs_entry_clean(destination) {
                return false;
            }
            scratch.mark_touched(destination);
            scratch.state[destination] =
                (scratch.state[destination] & !SCRATCH_ENTRY_MASK) | merged;
            if (scratch.state[destination] & (SCRATCH_HAS_EXIT | SCRATCH_QUEUED)) == 0 {
                scratch.state[destination] |= SCRATCH_QUEUED;
                scratch.pending.push_back(destination);
            }
        }
    }
    for &block_index in &window.load_blocks {
        if !check_block(block_index, scratch.entry(block_index)) {
            return false;
        }
    }
    for &block_index in &candidate.load_blocks {
        if window.has_loads[block_index] {
            continue;
        }
        if !check_block(block_index, scratch.entry(block_index)) {
            return false;
        }
    }
    true
}

fn loads_before(
    uses: &[BlockUsePositions],
    shared_reload: &[bool],
    span_closes: &[Vec<usize>],
    block_index: usize,
    index: usize,
) -> bool {
    let positions = &uses[block_index];
    if positions.pinned.contains(&index) || positions.dedicated.contains(&index) {
        return true;
    }
    if !positions.unpinned.contains(&index) {
        return false;
    }
    if !shared_reload[block_index] {
        return true;
    }
    let Some(&previous) = positions
        .unpinned
        .iter()
        .rev()
        .find(|&point| *point < index)
    else {
        return true;
    };
    let closes = &span_closes[block_index];
    closes[closes.partition_point(|&c| c < previous)..]
        .first()
        .is_some_and(|&c| c < index)
}

pub(crate) fn bits_transport<'source>(
    environment: &'source ValidatedTargetRegisterEnvironment,
    victim: &VirtualRegister,
    carrier_class: RegisterClassId,
) -> Result<BitsConversion<'source>, RuntimeSpillError> {
    let keys = environment.selected_keys();
    let (to_key, from_key, to_kind, from_kind) = match victim.scalar_type {
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary32) => (
            keys.float32_to_bits,
            keys.bits_to_float32,
            SelectedInstructionKind::Float32ToBits,
            SelectedInstructionKind::BitsToFloat32,
        ),
        ScalarType::IeeeFloat(IeeeFloatFormat::Binary64) => (
            keys.float64_to_bits,
            keys.bits_to_float64,
            SelectedInstructionKind::Float64ToBits,
            SelectedInstructionKind::BitsToFloat64,
        ),
        _ => return Err(RuntimeSpillError::UnsupportedValue),
    };
    let to_bits = environment
        .constraint(to_key.ok_or(RuntimeSpillError::UnsupportedValue)?)
        .ok_or(RuntimeSpillError::UnsupportedValue)?;
    let from_bits = environment
        .constraint(from_key.ok_or(RuntimeSpillError::UnsupportedValue)?)
        .ok_or(RuntimeSpillError::UnsupportedValue)?;
    for (row, classes) in [
        (to_bits, [victim.class, carrier_class]),
        (from_bits, [carrier_class, victim.class]),
    ] {
        if row.operands.len() != 2 || !row.implicit_defs.is_empty() || !row.clobbers.is_empty() {
            return Err(RuntimeSpillError::UnsupportedValue);
        }
        for (ordinal, (operand, class)) in row.operands.iter().zip(classes).enumerate() {
            if usize::from(operand.operand) != ordinal
                || operand.access
                    != if ordinal == 0 {
                        RegisterOperandAccess::Use
                    } else {
                        RegisterOperandAccess::Def
                    }
                || operand.class != class
                || operand.fixed_view.is_some()
                || operand.tied_to.is_some()
                || operand.early_clobber
            {
                return Err(RuntimeSpillError::UnsupportedValue);
            }
        }
    }
    Ok(BitsConversion {
        to_bits,
        from_bits,
        to_kind,
        from_kind,
    })
}

pub(crate) fn entry_definitions(entry: usize, victim: &VirtualRegister) -> Vec<StorageDefinition> {
    vec![StorageDefinition {
        block_index: entry,
        position: StoragePosition::BlockStart,
        register: victim.id,
    }]
}

pub(crate) fn physical_definition(
    function: &SelectedFunction,
    argument: VirtualRegisterId,
) -> Result<(usize, &SelectedInstruction), RuntimeSpillError> {
    let mut definitions = function
        .blocks
        .iter()
        .enumerate()
        .filter_map(|(owner, block)| {
            let (start_idx, end_idx) = function
                .blocks
                .block_register_instruction_span(owner, argument)?;
            Some((owner, &block.instructions[start_idx..=end_idx]))
        })
        .flat_map(|(owner, instructions)| {
            instructions.iter().flat_map(move |candidate| {
                candidate
                    .operands
                    .iter()
                    .filter(move |operand| {
                        operand.virtual_register == argument
                            && operand.access != RegisterOperandAccess::Use
                    })
                    .map(move |_| (owner, candidate))
            })
        });
    let Some(definition) = definitions.next() else {
        return Err(RuntimeSpillError::UnsupportedValue);
    };
    if definitions.next().is_some() {
        return Err(RuntimeSpillError::UnsupportedUse);
    }
    Ok(definition)
}
