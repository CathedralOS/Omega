// Window summary construction, candidate-slot scanning, and shareability dataflow.

use super::*;

pub(super) struct WindowSummaryInputs<'a> {
    pub(super) function: &'a SelectedFunction,
    pub(super) boundary: &'a SparseBlockTable<usize>,
    pub(super) anchored: &'a SparseBlockTable<(usize, usize)>,
    pub(super) def_blocks: &'a [usize],
    pub(super) touched_load_blocks: &'a [usize],
    pub(super) touched_end_blocks: &'a [usize],
    pub(super) window_definitions: &'a [usize],
    pub(super) load_marks: &'a BlockLoadMarks,
    pub(super) end_marks: &'a [bool],
}

pub(super) fn summarize_window(
    inputs: &WindowSummaryInputs<'_>,
    summary_blocks: &mut Vec<usize>,
    summary: &mut WindowSummary,
) {
    let WindowSummaryInputs {
        function,
        boundary,
        anchored,
        def_blocks,
        touched_load_blocks,
        touched_end_blocks,
        window_definitions,
        load_marks,
        end_marks,
    } = *inputs;
    summary.reset();
    summary_blocks.clear();
    summary_blocks.extend_from_slice(def_blocks);
    summary_blocks.extend_from_slice(touched_load_blocks);
    summary_blocks.extend_from_slice(touched_end_blocks);
    summary_blocks.sort_unstable();
    summary_blocks.dedup();
    for &block_index in summary_blocks.iter() {
        let block = &function.blocks[block_index];
        let block_boundary = boundary.block_slice(block_index);
        let block_anchored = anchored.block_slice(block_index);
        let block_loads = load_marks.block_slice(block_index);
        let has_boundary = !block_boundary.is_empty()
            && block_boundary
                .iter()
                .any(|definition| window_definitions.binary_search(definition).is_ok());
        let block_has_loads = !block_loads.is_empty() || end_marks[block_index];
        if !has_boundary && block_anchored.is_empty() && !block_has_loads {
            continue;
        }
        summary.boundary_store[block_index] = has_boundary;
        let store_start = summary.anchored_store_items.len();
        let inst_len = block.instructions.len();
        for &(index, definition) in block_anchored {
            if index < inst_len
                && window_definitions.binary_search(&definition).is_ok()
                && (summary.anchored_store_items.len() == store_start
                    || summary.anchored_store_items.last() != Some(&index))
            {
                summary.anchored_store_items.push(index);
            }
        }
        let store_end = summary.anchored_store_items.len();
        if store_end > store_start {
            summary.anchored_store_ranges[block_index] = (store_start as u32, store_end as u32);
        }
        let block_stores = &summary.anchored_store_items[store_start..store_end];
        let block_last_store = block_stores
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
                && !block_stores
                    .first()
                    .is_some_and(|&s_idx| block_loads.first().is_none_or(|&l_idx| s_idx < l_idx))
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

impl RawCandidateSlots {
    pub(super) fn scan(function: &SelectedFunction, candidates: &[LocalStorageSlotId]) -> Self {
        let count = candidates.len();
        let block_count = function.blocks.len();
        if count == 0 {
            return Self {
                slot_lookup: Vec::new(),
                invalid: Vec::new(),
                access_offsets: Vec::new(),
                access_items: Vec::new(),
                terminal_load_offsets: Vec::new(),
                terminal_load_items: Vec::new(),
                finalized: Vec::new(),
            };
        }
        let max_spill_reg = candidates
            .iter()
            .filter_map(|slot| match slot {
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
        let mut raw_terminal_loads: Vec<(u32, usize)> = Vec::new();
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
                            if index == usize::MAX {
                                raw_terminal_loads.push((slot_idx as u32, block_index));
                            } else {
                                raw_accesses.push((
                                    slot_idx as u32,
                                    block_index,
                                    index,
                                    Event::ExistingLoad,
                                ));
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
                        raw_terminal_loads.push((slot_idx as u32, block_index));
                    } else {
                        raw_accesses.push((
                            slot_idx as u32,
                            block_index,
                            index,
                            Event::ExistingLoad,
                        ));
                    }
                }
            }
        }

        let mut access_counts = vec![0usize; count];
        for &(slot_u32, _, _, _) in &raw_accesses {
            let slot_idx = slot_u32 as usize;
            if !invalid[slot_idx] {
                access_counts[slot_idx] += 1;
            }
        }
        let mut access_offsets = Vec::with_capacity(count + 1);
        let mut access_cursor = 0usize;
        for &slot_count in &access_counts {
            access_offsets.push(access_cursor);
            access_cursor += slot_count;
        }
        access_offsets.push(access_cursor);
        let mut access_items = vec![(0usize, 0usize, Event::ExistingLoad); access_cursor];
        let mut access_write = access_offsets[..count].to_vec();
        for (slot_u32, block_index, index, event) in raw_accesses {
            let slot_idx = slot_u32 as usize;
            if !invalid[slot_idx] {
                let dst = access_write[slot_idx];
                access_items[dst] = (block_index, index, event);
                access_write[slot_idx] = dst + 1;
            }
        }

        let mut term_counts = vec![0usize; count];
        for &(slot_u32, _) in &raw_terminal_loads {
            let slot_idx = slot_u32 as usize;
            if !invalid[slot_idx] {
                term_counts[slot_idx] += 1;
            }
        }
        let mut terminal_load_offsets = Vec::with_capacity(count + 1);
        let mut term_cursor = 0usize;
        for &slot_count in &term_counts {
            terminal_load_offsets.push(term_cursor);
            term_cursor += slot_count;
        }
        terminal_load_offsets.push(term_cursor);
        let mut terminal_load_items = vec![0usize; term_cursor];
        let mut term_write = terminal_load_offsets[..count].to_vec();
        for (slot_u32, block_index) in raw_terminal_loads {
            let slot_idx = slot_u32 as usize;
            if !invalid[slot_idx] {
                let dst = term_write[slot_idx];
                terminal_load_items[dst] = block_index;
                term_write[slot_idx] = dst + 1;
            }
        }

        Self {
            slot_lookup,
            invalid,
            access_offsets,
            access_items,
            terminal_load_offsets,
            terminal_load_items,
            finalized: (0..count).map(|_| None).collect(),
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

    pub(super) fn get(&mut self, slot_idx: usize) -> Option<&CandidateAccesses> {
        if self.invalid[slot_idx] {
            return None;
        }
        if self.finalized[slot_idx].is_none() {
            let access_start = self.access_offsets[slot_idx];
            let access_end = self.access_offsets[slot_idx + 1];
            let raw_accesses = &mut self.access_items[access_start..access_end];
            if raw_accesses.len() > 1 {
                raw_accesses.sort_by_key(|&(block_index, idx, _)| (block_index, idx));
            }
            let term_start = self.terminal_load_offsets[slot_idx];
            let term_end = self.terminal_load_offsets[slot_idx + 1];
            let mut terminal_load_blocks = self.terminal_load_items[term_start..term_end].to_vec();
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
                    let idx = raw_accesses[i].1;
                    let mut event = raw_accesses[i].2;
                    i += 1;
                    while i < raw_accesses.len()
                        && raw_accesses[i].0 == block_index
                        && raw_accesses[i].1 == idx
                    {
                        event = raw_accesses[i].2;
                        i += 1;
                    }
                    match event {
                        Event::ExistingStore => last_store = Some(idx),
                        Event::ExistingLoad => has_existing_load = true,
                    }
                    flat_accesses.push((idx, event));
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
    successors: &[BlockSuccessors],
    load_marks: &BlockLoadMarks,
    end_marks: &[bool],
    scratch: &mut ShareableScratch,
) -> bool {
    let check_block = |block_index: usize, initial_state: u8| -> bool {
        let mut state = initial_state;
        if window.boundary_store[block_index] {
            state = NEW;
        }
        let loads = load_marks.block_slice(block_index);
        let cand = candidate.block_accesses(block_index);
        let stores = window.anchored_stores_of(block_index);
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
    while let Some(block_u32) = scratch.pending.pop_front() {
        let block = block_u32 as usize;
        scratch.state[block] &= !SCRATCH_QUEUED;
        let exit = scratch.exit_or_entry(block);
        for &destination_u32 in successors[block].as_slice() {
            let destination = destination_u32 as usize;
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
                scratch.pending.push_back(destination_u32);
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
