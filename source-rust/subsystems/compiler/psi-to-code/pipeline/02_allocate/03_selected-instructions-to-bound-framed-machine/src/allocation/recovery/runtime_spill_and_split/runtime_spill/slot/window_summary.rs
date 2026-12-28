// Window summary construction, candidate-slot scanning, and shareability dataflow.

use super::*;

pub(super) struct WindowSummaryInputs<'a> {
    pub(super) function: &'a SelectedFunction,
    pub(super) boundary: &'a SparseBlockTable<usize>,
    pub(super) anchored: &'a SparseBlockTable<(usize, usize)>,
    pub(super) def_blocks: &'a [usize],
    pub(super) window_definitions: &'a [usize],
    pub(super) load_marks: &'a BlockLoadMarks,
}

pub(super) fn summarize_window(
    inputs: &WindowSummaryInputs<'_>,
    blocks: &mut [ReuseBlockSlot],
    summary_blocks: &mut Vec<usize>,
    summary: &mut WindowSummary,
) {
    let WindowSummaryInputs {
        function,
        boundary,
        anchored,
        def_blocks,
        window_definitions,
        load_marks,
    } = *inputs;
    summary.reset(blocks);
    summary_blocks.clear();
    summary_blocks.extend_from_slice(def_blocks);
    summary_blocks.extend_from_slice(load_marks.touched_blocks());
    summary_blocks.sort_unstable();
    summary_blocks.dedup();
    for &block_index in summary_blocks.iter() {
        let block = &function.blocks[block_index];
        let block_boundary = boundary.block_slice(block_index);
        let block_anchored = anchored.block_slice(block_index);
        let block_loads = load_marks.block_slice(blocks, block_index);
        let has_boundary = !block_boundary.is_empty()
            && block_boundary
                .iter()
                .any(|definition| window_definitions.binary_search(definition).is_ok());
        let block_has_loads = !block_loads.is_empty() || blocks[block_index].load_mark.end_of_block;
        if !has_boundary && block_anchored.is_empty() && !block_has_loads {
            continue;
        }
        let store_start = summary.anchored_store_items.len();
        let instruction_length = block.instructions.len();
        for &(index, definition) in block_anchored {
            if index < instruction_length
                && window_definitions.binary_search(&definition).is_ok()
                && (summary.anchored_store_items.len() == store_start
                    || summary.anchored_store_items.last() != Some(&index))
            {
                summary.anchored_store_items.push(index);
            }
        }
        let store_end = summary.anchored_store_items.len();
        let anchored_stores = if store_end > store_start {
            (store_start as u32, store_end as u32)
        } else {
            (0, 0)
        };
        let block_stores = &summary.anchored_store_items[store_start..store_end];
        let block_last_store = block_stores
            .last()
            .copied()
            .map(StorePosition::Instruction)
            .or_else(|| has_boundary.then_some(StorePosition::Boundary));
        let mut flags = 0u8;
        if has_boundary {
            flags |= WINDOW_BLOCK_BOUNDARY_STORE;
        }
        if block_has_loads {
            flags |= WINDOW_BLOCK_HAS_LOADS;
            if !has_boundary
                && !block_stores
                    .first()
                    .is_some_and(|&s_idx| block_loads.first().is_none_or(|&l_idx| s_idx < l_idx))
            {
                flags |= WINDOW_BLOCK_NEEDS_ENTRY_NEW;
                summary.is_entry_insensitive = false;
            }
        }
        blocks[block_index].window = WindowBlockSummary {
            anchored_stores,
            last_store: block_last_store,
            flags,
        };
        if block_last_store.is_some() || block_has_loads {
            summary.active_blocks.push(block_index);
        }
    }
}

impl RawCandidateSlots {
    pub(super) fn scan(function: &SelectedFunction, candidates: &[CandidateSlotEntry]) -> Self {
        let count = candidates.len();
        let block_count = function.blocks.len();
        if count == 0 {
            return Self {
                slot_lookup: Vec::new(),
                slots: Vec::new(),
                access_items: Vec::new(),
            };
        }
        let max_spill_register = candidates
            .iter()
            .filter_map(|entry| match entry.slot {
                LocalStorageSlotId::Spill { register } => Some(register.0 as usize),
                LocalStorageSlotId::InvocationResult { .. }
                | LocalStorageSlotId::InvocationArgument { .. }
                | LocalStorageSlotId::StructuralParameter { .. }
                | LocalStorageSlotId::StructuralBlockParameter { .. }
                | LocalStorageSlotId::Structural { .. }
                | LocalStorageSlotId::StructuralCallArgument { .. }
                | LocalStorageSlotId::EdgeSnapshot { .. }
                | LocalStorageSlotId::Boundary { .. }
                | LocalStorageSlotId::BoundaryResult { .. }
                | LocalStorageSlotId::Inlined { .. }
                | LocalStorageSlotId::WideScalar { .. }
                | LocalStorageSlotId::WideScratch { .. } => None,
            })
            .max()
            .unwrap_or(0);
        let mut slot_lookup = vec![u32::MAX; max_spill_register + 1];
        for (candidate_index, entry) in candidates.iter().enumerate() {
            if let LocalStorageSlotId::Spill { register } = entry.slot {
                slot_lookup[register.0 as usize] = candidate_index as u32;
            }
        }
        let lookup_slot = |slot: LocalStorageSlotId| -> Option<usize> {
            match slot {
                LocalStorageSlotId::Spill { register } => slot_lookup
                    .get(register.0 as usize)
                    .copied()
                    .filter(|&candidate_index| candidate_index != u32::MAX)
                    .map(|candidate_index| candidate_index as usize),
                LocalStorageSlotId::InvocationResult { .. }
                | LocalStorageSlotId::InvocationArgument { .. }
                | LocalStorageSlotId::StructuralParameter { .. }
                | LocalStorageSlotId::StructuralBlockParameter { .. }
                | LocalStorageSlotId::Structural { .. }
                | LocalStorageSlotId::StructuralCallArgument { .. }
                | LocalStorageSlotId::EdgeSnapshot { .. }
                | LocalStorageSlotId::Boundary { .. }
                | LocalStorageSlotId::BoundaryResult { .. }
                | LocalStorageSlotId::Inlined { .. }
                | LocalStorageSlotId::WideScalar { .. }
                | LocalStorageSlotId::WideScratch { .. } => None,
            }
        };

        let mut invalid = vec![false; count];
        let mut raw_accesses: Vec<(u32, usize, usize, Event)> = Vec::new();
        const NO_OWNER: u32 = u32::MAX;
        const MULTI_OWNER: u32 = u32::MAX - 1;
        let mut address_owner: Vec<u32> = Vec::new();
        let mut owner_bits: Vec<u64> = Vec::new();
        let mut first_owner_word = usize::MAX;

        let invalidate = |slot: LocalStorageSlotId, invalid: &mut [bool]| {
            if let Some(candidate_index) = lookup_slot(slot) {
                invalid[candidate_index] = true;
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
                            raw_accesses.push((
                                slot_idx as u32,
                                block_index,
                                index,
                                Event::ExistingStore,
                            ));
                        }
                    }
                    selected_instructions::BlockSlotEvent::Load {
                        slot: target,
                        index,
                    } => {
                        if let Some(slot_idx) = lookup_slot(target)
                            && !invalid[slot_idx]
                        {
                            let event_kind = if index == usize::MAX {
                                Event::TerminalLoad
                            } else {
                                Event::ExistingLoad
                            };
                            raw_accesses.push((slot_idx as u32, block_index, index, event_kind));
                        }
                    }
                    selected_instructions::BlockSlotEvent::FrameAddress {
                        slot: target,
                        register,
                    } => {
                        let register_index = register.0 as usize;
                        if register_index >= address_owner.len() {
                            address_owner.resize(register_index + 1, NO_OWNER);
                        }
                        let entry = &mut address_owner[register_index];
                        if let Some(slot_idx) = lookup_slot(target)
                            && !invalid[slot_idx]
                        {
                            if *entry == NO_OWNER {
                                *entry = slot_idx as u32;
                                let word = register_index >> 6;
                                if word >= owner_bits.len() {
                                    owner_bits.resize(word + 1, 0);
                                }
                                owner_bits[word] |= 1u64 << (register_index & 63);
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
                        let register_index = (w << 6) | bit;
                        let owner = address_owner[register_index];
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
                    let event_kind = if index == usize::MAX {
                        Event::TerminalLoad
                    } else {
                        Event::ExistingLoad
                    };
                    raw_accesses.push((slot_idx as u32, block_index, index, event_kind));
                }
            }
        }

        let mut access_counts = vec![0u32; count];
        for &(slot_u32, _, _, _) in &raw_accesses {
            let slot_idx = slot_u32 as usize;
            if !invalid[slot_idx] {
                access_counts[slot_idx] += 1;
            }
        }
        let mut slots = Vec::with_capacity(count);
        let mut access_write = Vec::with_capacity(count);
        let mut access_cursor = 0u32;
        for slot_idx in 0..count {
            let a_start = access_cursor;
            access_cursor += access_counts[slot_idx];
            access_write.push(a_start as usize);
            slots.push(RawCandidateSlot {
                access_range: (a_start, access_cursor),
                invalid: invalid[slot_idx],
                finalized: None,
            });
        }
        let mut access_items = vec![(0usize, 0usize, Event::ExistingLoad); access_cursor as usize];
        for (slot_u32, block_index, index, event) in raw_accesses {
            let slot_idx = slot_u32 as usize;
            if !invalid[slot_idx] {
                let destination_slot = access_write[slot_idx];
                access_items[destination_slot] = (block_index, index, event);
                access_write[slot_idx] = destination_slot + 1;
            }
        }

        Self {
            slot_lookup,
            slots,
            access_items,
        }
    }

    #[inline]
    pub(super) fn slot_index(&self, slot: LocalStorageSlotId) -> Option<usize> {
        match slot {
            LocalStorageSlotId::Spill { register } => self
                .slot_lookup
                .get(register.0 as usize)
                .copied()
                .filter(|&idx| idx != u32::MAX)
                .map(|idx| idx as usize),
            LocalStorageSlotId::InvocationResult { .. }
            | LocalStorageSlotId::InvocationArgument { .. }
            | LocalStorageSlotId::StructuralParameter { .. }
            | LocalStorageSlotId::StructuralBlockParameter { .. }
            | LocalStorageSlotId::Structural { .. }
            | LocalStorageSlotId::StructuralCallArgument { .. }
            | LocalStorageSlotId::EdgeSnapshot { .. }
            | LocalStorageSlotId::Boundary { .. }
            | LocalStorageSlotId::BoundaryResult { .. }
            | LocalStorageSlotId::Inlined { .. }
            | LocalStorageSlotId::WideScalar { .. }
            | LocalStorageSlotId::WideScratch { .. } => None,
        }
    }

    pub(super) fn get(&mut self, slot_index: usize) -> Option<&CandidateAccesses> {
        let slot = &mut self.slots[slot_index];
        if slot.invalid {
            return None;
        }
        if slot.finalized.is_none() {
            let (access_start, access_end) = slot.access_range;
            let raw_accesses = &mut self.access_items[access_start as usize..access_end as usize];
            if raw_accesses.len() > 1 {
                raw_accesses.sort_by_key(|&(block_index, idx, _)| (block_index, idx));
            }
            let mut flat_accesses = Vec::with_capacity(raw_accesses.len());
            let mut blocks = Vec::new();
            let mut is_entry_insensitive = true;

            let mut raw_access_index = 0usize;
            while raw_access_index < raw_accesses.len() {
                let block_index = raw_accesses[raw_access_index].0;
                let start = flat_accesses.len() as u32;
                let mut last_store = None;
                let mut has_existing_load = false;
                let mut term_load = false;
                while raw_access_index < raw_accesses.len()
                    && raw_accesses[raw_access_index].0 == block_index
                {
                    let idx = raw_accesses[raw_access_index].1;
                    let mut event = raw_accesses[raw_access_index].2;
                    raw_access_index += 1;
                    if matches!(event, Event::TerminalLoad) {
                        term_load = true;
                        continue;
                    }
                    while raw_access_index < raw_accesses.len()
                        && raw_accesses[raw_access_index].0 == block_index
                        && raw_accesses[raw_access_index].1 == idx
                    {
                        event = raw_accesses[raw_access_index].2;
                        raw_access_index += 1;
                    }
                    match event {
                        Event::ExistingStore => last_store = Some(idx),
                        Event::ExistingLoad => has_existing_load = true,
                        Event::TerminalLoad => {
                            term_load = true;
                            continue;
                        }
                    }
                    flat_accesses.push((idx, event));
                }
                let end = flat_accesses.len() as u32;
                let mut flags = 0u8;
                if term_load {
                    flags |= CANDIDATE_BLOCK_TERMINAL_LOAD;
                }
                if term_load || has_existing_load {
                    flags |= CANDIDATE_BLOCK_HAS_LOAD;
                    if start == end
                        || !matches!(flat_accesses[start as usize].1, Event::ExistingStore)
                    {
                        flags |= CANDIDATE_BLOCK_NEEDS_ENTRY_CLEAN;
                        is_entry_insensitive = false;
                    }
                }
                blocks.push(CandidateBlockSummary {
                    block_index,
                    access_start: start,
                    access_end: end,
                    last_store,
                    flags,
                });
            }
            slot.finalized = Some(CandidateAccesses {
                flat_accesses,
                blocks,
                is_entry_insensitive,
            });
        }
        slot.finalized.as_ref()
    }
}

#[derive(Clone, Copy, Default)]
pub(super) struct BlockSuccessors {
    pub(super) targets: [u32; 2],
    pub(super) len: u8,
}

impl BlockSuccessors {
    #[inline]
    pub(super) fn push(&mut self, target: u32) {
        self.targets[self.len as usize] = target;
        self.len += 1;
    }

    #[inline]
    pub(super) fn as_slice(&self) -> &[u32] {
        &self.targets[..self.len as usize]
    }
}

pub(super) fn shareable(
    candidate: &CandidateAccesses,
    window: &WindowSummary,
    load_marks: &BlockLoadMarks,
    blocks: &mut [ReuseBlockSlot],
    scratch: &mut ShareableScratch,
) -> bool {
    let check_block = |blocks: &[ReuseBlockSlot], block_index: usize, initial_state: u8| -> bool {
        let mut state = initial_state;
        let block_slot = blocks[block_index];
        if block_slot.window.boundary_store() {
            state = NEW;
        }
        let loads = load_marks.block_slice(blocks, block_index);
        let cand = candidate.block_accesses(block_index);
        let stores = window.anchored_stores_of(blocks, block_index);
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
                    Event::ExistingLoad | Event::TerminalLoad => {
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
        if block_slot.load_mark.end_of_block && state != NEW {
            return false;
        }
        if candidate.has_terminal_load(block_index) && state & NEW != 0 {
            return false;
        }
        true
    };

    if window.is_entry_insensitive && candidate.is_entry_insensitive {
        for &block_index in &window.active_blocks {
            if candidate.block(block_index).is_none() {
                continue;
            }
            if !check_block(blocks, block_index, 0) {
                return false;
            }
        }
        return true;
    }

    // A block entry cannot simultaneously carry the victim's value (`NEW`) for
    // `window` and keep the slot clean (`EXISTING`) for `candidate`.
    if candidate.blocks.iter().any(|block| {
        block.needs_entry_clean() && blocks[block.block_index].window.needs_entry_new()
    }) {
        return false;
    }

    scratch.reset(blocks);
    for &block_index in &window.active_blocks {
        if blocks[block_index].window.last_store.is_some() {
            scratch.set_exit_and_queue(blocks, block_index, NEW);
        }
    }
    for block in &candidate.blocks {
        let Some(e_idx) = block.last_store else {
            continue;
        };
        let block_index = block.block_index;
        let exit = match blocks[block_index].window.last_store {
            Some(StorePosition::Instruction(w_idx)) => {
                if e_idx > w_idx {
                    EXISTING
                } else {
                    NEW
                }
            }
            Some(StorePosition::Boundary) | None => EXISTING,
        };
        scratch.set_exit_and_queue(blocks, block_index, exit);
    }
    while let Some(block_u32) = scratch.pending.pop_front() {
        let block = block_u32 as usize;
        blocks[block].shareable_state &= !SCRATCH_QUEUED;
        let exit = ShareableScratch::exit_or_entry(blocks, block);
        let successors = blocks[block].successors;
        for &destination_u32 in successors.as_slice() {
            let destination = destination_u32 as usize;
            let prev_state = blocks[destination].shareable_state;
            let prev_entry = prev_state & SCRATCH_ENTRY_MASK;
            let merged = prev_entry | exit;
            if merged == prev_entry {
                continue;
            }
            if (merged & EXISTING) != 0 && blocks[destination].window.needs_entry_new() {
                return false;
            }
            if (merged & NEW) != 0 && candidate.needs_entry_clean(destination) {
                return false;
            }
            scratch.mark_touched(blocks, destination);
            blocks[destination].shareable_state =
                (blocks[destination].shareable_state & !SCRATCH_ENTRY_MASK) | merged;
            if (blocks[destination].shareable_state & (SCRATCH_HAS_EXIT | SCRATCH_QUEUED)) == 0 {
                blocks[destination].shareable_state |= SCRATCH_QUEUED;
                scratch.pending.push_back(destination_u32);
            }
        }
    }
    for &block_index in &window.active_blocks {
        if blocks[block_index].window.has_loads()
            && !check_block(
                blocks,
                block_index,
                ShareableScratch::entry(blocks, block_index),
            )
        {
            return false;
        }
    }
    for block in &candidate.blocks {
        let block_index = block.block_index;
        if !block.has_load() || blocks[block_index].window.has_loads() {
            continue;
        }
        if !check_block(
            blocks,
            block_index,
            ShareableScratch::entry(blocks, block_index),
        ) {
            return false;
        }
    }
    true
}
