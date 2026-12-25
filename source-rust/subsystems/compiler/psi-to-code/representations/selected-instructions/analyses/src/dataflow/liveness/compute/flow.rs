// Solves backward fixpoint liveness over virtual registers (bounded word-range `u64` bitsets) and architectural register units (`RegisterMask` fast path with `FallbackUnitBitsets` above unit 255).

use register_model::{RegisterMask, RegisterUnitId, UnitBitSet};
use selected_instructions::{SelectedFunction, SelectedValueTransport, VirtualRegisterId};

use super::{LivenessError, control};

#[derive(Default)]
pub(crate) struct BlockFlow {
    pub(crate) virtual_entry: Vec<VirtualRegisterId>, // Empty in compact mode (`virtual_entry_bits` is authoritative).
    pub(crate) virtual_exit: Vec<VirtualRegisterId>, // Empty in compact mode; computed on demand via `for_each_virtual_exit`.
    pub(crate) unit_entry: Vec<RegisterUnitId>,
    pub(crate) unit_exit: Vec<RegisterUnitId>,
    pub(crate) unit_entry_mask: RegisterMask, // Valid when all architectural units in the function have ID < RegisterMask::CAPACITY.
    pub(crate) unit_exit_mask: RegisterMask,
}

pub(crate) struct FunctionFlow {
    pub(crate) can_use_unit_masks: bool,
    pub(crate) blocks: Vec<BlockFlow>,
    edge_offsets: Vec<u32>, // CSR offsets into `edge_targets` / `edge_sub_offsets` per block.
    edge_targets: Vec<u32>, // Target block ordinal for each outgoing edge.
    edge_sub_offsets: Vec<u32>, // CSR offsets into `edge_subs` per edge.
    edge_subs: Vec<(VirtualRegisterId, VirtualRegisterId)>, // Sorted `(parameter, argument)` pairs per edge.
    valid_register_bits: Vec<u64>, // Bitset of uniquely declared virtual registers (duplicates cleared).
    virtual_entry_bits: Vec<u64>, // Populated in compact mode: `num_blocks * word_count` flat bitset.
    entry_lo: Vec<u32>,           // First non-zero word index per block (`word_count` if empty).
    entry_hi: Vec<u32>,           // One past last non-zero word index per block (`0` if empty).
    word_count: usize, // `u64` words per block needed to cover all referenced virtual registers.
}

#[derive(Clone, Copy, Default)]
struct BlockTransferMeta {
    use_lo: usize, // Lowest word index in `virtual_uses_words` (`word_count` if empty).
    use_hi: usize, // One past highest word index in `virtual_uses_words` (`0` if empty).
    unit_uses_mask: RegisterMask,
    unit_kills_mask: RegisterMask,
}

#[inline]
fn bit_test(words: &[u64], id: u32) -> bool {
    let bit_index = id as usize;
    words
        .get(bit_index / 64)
        .is_some_and(|&word| (word & (1u64 << (bit_index % 64))) != 0)
}

#[inline]
fn bit_set(words: &mut [u64], id: u32) {
    let bit_index = id as usize;
    words[bit_index / 64] |= 1u64 << (bit_index % 64);
}

#[inline]
fn apply_transfer_range(
    entry_slice: &mut [u64],
    exit_slice: &[u64],
    kills: &[(u32, u64)],
    uses: &[(u32, u64)],
    low: usize,
    high: usize,
    word_count: usize,
) -> (u64, u32, u32) {
    let mut ki = 0usize;
    while ki < kills.len() && (kills[ki].0 as usize) < low {
        ki += 1;
    }
    let mut ui = 0usize;
    while ui < uses.len() && (uses[ui].0 as usize) < low {
        ui += 1;
    }
    let mut diff = 0u64;
    for word_index in low..high {
        let kill_w = if ki < kills.len() && kills[ki].0 as usize == word_index {
            let mask = kills[ki].1;
            ki += 1;
            mask
        } else {
            0
        };
        let use_w = if ui < uses.len() && uses[ui].0 as usize == word_index {
            let mask = uses[ui].1;
            ui += 1;
            mask
        } else {
            0
        };
        let entry_w = (exit_slice[word_index] & !kill_w) | use_w;
        let old_w = entry_slice[word_index];
        diff |= old_w ^ entry_w;
        entry_slice[word_index] = entry_w;
    }
    let mut new_lo = low;
    while new_lo < high && entry_slice[new_lo] == 0 {
        new_lo += 1;
    }
    if new_lo == high {
        (diff, word_count as u32, 0)
    } else {
        let mut new_hi = high;
        while new_hi > new_lo && entry_slice[new_hi - 1] == 0 {
            new_hi -= 1;
        }
        (diff, new_lo as u32, new_hi as u32)
    }
}

pub(super) fn mask_to_units(mask: RegisterMask) -> Vec<RegisterUnitId> {
    let mut units = Vec::with_capacity(mask.count_ones() as usize);
    units.extend(mask.iter_ones().map(RegisterUnitId));
    units
}

/// Coordinate-compressed storage for functions with units outside the inline mask.
struct FallbackUnitBitsets {
    catalog: Vec<RegisterUnitId>,
    word_count: usize,
    use_bits: Vec<u64>,
    kill_bits: Vec<u64>,
    entry_bits: Vec<u64>,
    scratch_exit: Vec<u64>,
}

impl FallbackUnitBitsets {
    fn from_transfers(
        num_blocks: usize,
        use_offsets: &[u32],
        uses: &[RegisterUnitId],
        kill_offsets: &[u32],
        kills: &[RegisterUnitId],
    ) -> Self {
        if uses.is_empty() {
            return Self {
                catalog: Vec::new(),
                word_count: 0,
                use_bits: Vec::new(),
                kill_bits: Vec::new(),
                entry_bits: Vec::new(),
                scratch_exit: Vec::new(),
            };
        }
        let mut catalog = uses.to_vec();
        catalog.sort_unstable();
        catalog.dedup();
        let word_count = catalog.len().div_ceil(64);
        let mut use_bits = vec![0u64; num_blocks * word_count];
        let mut kill_bits = vec![0u64; num_blocks * word_count];
        for block in 0..num_blocks {
            let base = block * word_count;
            let u_start = use_offsets[block] as usize;
            let u_end = use_offsets[block + 1] as usize;
            for &unit in &uses[u_start..u_end] {
                let unit_index = catalog
                    .binary_search(&unit)
                    .expect("every upward-used unit is present in the catalog");
                use_bits[base + (unit_index >> 6)] |= 1u64 << (unit_index & 63);
            }
            let k_start = kill_offsets[block] as usize;
            let k_end = kill_offsets[block + 1] as usize;
            for &unit in &kills[k_start..k_end] {
                if let Ok(unit_index) = catalog.binary_search(&unit) {
                    kill_bits[base + (unit_index >> 6)] |= 1u64 << (unit_index & 63);
                }
            }
        }
        Self {
            catalog,
            word_count,
            use_bits,
            kill_bits,
            entry_bits: vec![0u64; num_blocks * word_count],
            scratch_exit: vec![0u64; word_count],
        }
    }

    fn update_block(&mut self, block_index: usize, targets: &[u32]) -> bool {
        let wc = self.word_count;
        if wc == 0 {
            return false;
        }
        self.scratch_exit.fill(0);
        for &target in targets {
            let t_base = target as usize * wc;
            for (destination, &source) in self
                .scratch_exit
                .iter_mut()
                .zip(&self.entry_bits[t_base..t_base + wc])
            {
                *destination |= source;
            }
        }
        let b_base = block_index * wc;
        let mut diff = 0u64;
        for word_index in 0..wc {
            let next = (self.scratch_exit[word_index] & !self.kill_bits[b_base + word_index])
                | self.use_bits[b_base + word_index];
            let slot = &mut self.entry_bits[b_base + word_index];
            diff |= *slot ^ next;
            *slot = next;
        }
        diff != 0
    }

    fn materialize_entry(&self, block_index: usize) -> Vec<RegisterUnitId> {
        let wc = self.word_count;
        if wc == 0 {
            return Vec::new();
        }
        let b_base = block_index * wc;
        bits_to_catalog_units(&self.entry_bits[b_base..b_base + wc], &self.catalog)
    }

    fn materialize_exit(&mut self, targets: &[u32]) -> Vec<RegisterUnitId> {
        let wc = self.word_count;
        if wc == 0 || targets.is_empty() {
            return Vec::new();
        }
        self.scratch_exit.fill(0);
        for &target in targets {
            let t_base = target as usize * wc;
            for (destination, &source) in self
                .scratch_exit
                .iter_mut()
                .zip(&self.entry_bits[t_base..t_base + wc])
            {
                *destination |= source;
            }
        }
        bits_to_catalog_units(&self.scratch_exit, &self.catalog)
    }
}

fn bits_to_catalog_units(words: &[u64], catalog: &[RegisterUnitId]) -> Vec<RegisterUnitId> {
    let count: usize = words.iter().map(|word| word.count_ones() as usize).sum();
    if count == 0 {
        return Vec::new();
    }
    let mut out = Vec::with_capacity(count);
    for (offset, &word) in words.iter().enumerate() {
        let mut bits = word;
        let base = offset << 6;
        while bits != 0 {
            let bit = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            out.push(catalog[base + bit]);
        }
    }
    out
}

fn bits_to_vregs_range(words: &[u64], start_word: usize) -> Vec<VirtualRegisterId> {
    let mut count = 0usize;
    for &word in words {
        count += word.count_ones() as usize;
    }
    if count == 0 {
        return Vec::new();
    }
    let mut out = Vec::with_capacity(count);
    for (offset, &word) in words.iter().enumerate() {
        let mut bits = word;
        let base = (start_word + offset) * 64;
        while bits != 0 {
            let bit = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            out.push(VirtualRegisterId((base + bit) as u32));
        }
    }
    out
}

/// Caller-owned reusable buffers for `FunctionFlow::compute_compact_into`.
#[derive(Default)]
pub struct FlowScratch {
    pub(super) parameters_buf: Vec<(selected_instructions::SelectedBlockId, usize)>,
    pub(super) operations_buf: Vec<semantic_vocabulary::OperationId>,
    pub(super) calls_buf: Vec<(selected_instructions::SelectedInstructionId, usize)>,
    recycled_flow: Option<FunctionFlow>,
    transfers: Vec<BlockTransferMeta>,
    dense_ordinals: Vec<u32>,
    sparse_ordinals: Vec<(selected_instructions::SelectedBlockId, usize)>,
    pred_counts: Vec<u32>,
    pred_offsets: Vec<u32>,
    pred_entries: Vec<u32>,
    next_exit_bits: Vec<u64>,
    scratch_param_bits: Vec<u64>,
    pending: Vec<bool>,
    work_ring: Vec<u32>,
}

impl FlowScratch {
    pub(crate) fn take_flow(&mut self) -> FunctionFlow {
        self.recycled_flow.take().unwrap_or_default()
    }

    pub(crate) fn recycle_flow(&mut self, mut flow: FunctionFlow) {
        if !flow.virtual_entry_bits.is_empty() && flow.word_count > 0 {
            let wc = flow.word_count;
            let count = flow.entry_lo.len().min(flow.entry_hi.len());
            for block_index in 0..count {
                let low = flow.entry_lo[block_index] as usize;
                let high = flow.entry_hi[block_index] as usize;
                if low < high {
                    let base = block_index * wc;
                    flow.virtual_entry_bits[base + low..base + high].fill(0);
                }
            }
        }
        flow.entry_lo.clear();
        flow.entry_hi.clear();
        self.recycled_flow = Some(flow);
    }
}

impl Default for FunctionFlow {
    fn default() -> Self {
        Self {
            can_use_unit_masks: true,
            blocks: Vec::new(),
            edge_offsets: Vec::new(),
            edge_targets: Vec::new(),
            edge_sub_offsets: Vec::new(),
            edge_subs: Vec::new(),
            valid_register_bits: Vec::new(),
            virtual_entry_bits: Vec::new(),
            entry_lo: Vec::new(),
            entry_hi: Vec::new(),
            word_count: 0,
        }
    }
}

impl FunctionFlow {
    pub fn compute(
        function_index: usize,
        function: &SelectedFunction,
    ) -> Result<Self, LivenessError> {
        let mut scratch = FlowScratch::default();
        let mut flow = Self::default();
        Self::compute_domains_into(
            &mut flow,
            function_index,
            function,
            true,
            None,
            true,
            &mut scratch,
        )?;
        Ok(flow)
    }

    pub(super) fn compute_compact_into(
        flow: &mut Self,
        function_index: usize,
        function: &SelectedFunction,
        scratch: &mut FlowScratch,
    ) -> Result<(), LivenessError> {
        Self::compute_domains_into(flow, function_index, function, true, None, false, scratch)
    }

    pub(super) fn compute_units_filtered(
        function_index: usize,
        function: &SelectedFunction,
        unit_filter: &UnitBitSet,
    ) -> Result<Self, LivenessError> {
        let mut scratch = FlowScratch::default();
        let mut flow = Self::default();
        Self::compute_domains_into(
            &mut flow,
            function_index,
            function,
            false,
            Some(unit_filter),
            false,
            &mut scratch,
        )?;
        Ok(flow)
    }

    fn compute_domains_into(
        flow: &mut Self,
        function_index: usize,
        function: &SelectedFunction,
        include_virtual: bool,
        unit_filter: Option<&UnitBitSet>,
        materialize_virtual: bool,
        scratch: &mut FlowScratch,
    ) -> Result<(), LivenessError> {
        let mismatch = || LivenessError::FunctionMismatch {
            function: function_index,
        };
        let mut blocks_identity = true;
        let mut max_block_id = 0usize;
        for (block_index, block) in function.blocks.iter().enumerate() {
            let id = block.id.0 as usize;
            if id != block_index {
                blocks_identity = false;
            }
            if id > max_block_id {
                max_block_id = id;
            }
        }
        scratch.dense_ordinals.clear();
        scratch.sparse_ordinals.clear();
        let dense_ordinals = &mut scratch.dense_ordinals;
        let sparse_ordinals = &mut scratch.sparse_ordinals;
        if !blocks_identity {
            if max_block_id < 65536 {
                dense_ordinals.resize(max_block_id + 1, u32::MAX);
                for (block_index, block) in function.blocks.iter().enumerate() {
                    let slot = &mut dense_ordinals[block.id.0 as usize];
                    if *slot != u32::MAX {
                        return Err(mismatch());
                    }
                    *slot = block_index as u32;
                }
            } else {
                sparse_ordinals.reserve(function.blocks.len());
                for (block_index, block) in function.blocks.iter().enumerate() {
                    sparse_ordinals.push((block.id, block_index));
                }
                sparse_ordinals.sort_unstable_by_key(|&(id, _)| id);
                if sparse_ordinals
                    .windows(2)
                    .any(|pair| pair[0].0 == pair[1].0)
                {
                    return Err(mismatch());
                }
            }
        }
        let resolve_block =
            |id: selected_instructions::SelectedBlockId| -> Result<usize, LivenessError> {
                let block_index = id.0 as usize;
                if blocks_identity {
                    if block_index < function.blocks.len() {
                        Ok(block_index)
                    } else {
                        Err(mismatch())
                    }
                } else if !dense_ordinals.is_empty() {
                    dense_ordinals
                        .get(block_index)
                        .copied()
                        .filter(|&ordinal| ordinal != u32::MAX)
                        .map(|ordinal| ordinal as usize)
                        .ok_or_else(mismatch)
                } else {
                    sparse_ordinals
                        .binary_search_by_key(&id, |&(block_id, _)| block_id)
                        .map(|entry_position| sparse_ordinals[entry_position].1)
                        .map_err(|_| mismatch())
                }
            };
        let word_count = if include_virtual {
            let max_decl_words = function
                .virtual_registers
                .iter()
                .map(|reg| reg.id.0)
                .max()
                .map_or(0, |id| (id as usize / 64) + 1);
            max_decl_words
                .max(function.blocks.max_referenced_register_word_count())
                .max(1)
        } else {
            0
        };
        let filter_mask = unit_filter.map_or(RegisterMask::ALL, UnitBitSet::inline);
        let mut can_use_unit_masks = !unit_filter.is_some_and(UnitBitSet::has_high_units);
        let num_blocks = function.blocks.len();
        let mut total_edges = 0usize;
        flow.edge_offsets.clear();
        flow.edge_offsets.reserve(num_blocks + 1);
        flow.edge_offsets.push(0u32);
        flow.edge_targets.clear();
        flow.edge_sub_offsets.clear();
        flow.edge_sub_offsets.push(0u32);
        flow.edge_subs.clear();
        let edge_offsets = &mut flow.edge_offsets;
        let edge_targets = &mut flow.edge_targets;
        let edge_sub_offsets = &mut flow.edge_sub_offsets;
        let edge_subs = &mut flow.edge_subs;
        scratch.transfers.clear();
        scratch.transfers.reserve(num_blocks);
        let transfers = &mut scratch.transfers;
        for (block_index, block) in function.blocks.iter().enumerate() {
            for successor in control::successors(&block.terminator) {
                let target = resolve_block(successor.block)?;
                total_edges += 1;
                edge_targets.push(target as u32);
                let sub_start = edge_subs.len();
                if include_virtual {
                    for binding in &successor.bindings {
                        if let SelectedValueTransport::Registers {
                            argument,
                            parameter,
                        } = binding.transport
                        {
                            edge_subs.push((parameter, argument));
                        }
                    }
                    if let Some(case) = &successor.structural_case {
                        for payload in &case.payloads {
                            if let selected_instructions::SelectedCasePayloadTransport::Registers {
                                argument,
                                parameter,
                            } = payload.transport
                            {
                                edge_subs.push((parameter, argument));
                            }
                        }
                    }
                    if edge_subs.len() - sub_start > 1 {
                        edge_subs[sub_start..].sort_unstable_by_key(|(parameter, _)| *parameter);
                    }
                }
                edge_sub_offsets.push(edge_subs.len() as u32);
            }
            edge_offsets.push(edge_targets.len() as u32);
            let virtual_uses_words = if include_virtual {
                function
                    .blocks
                    .block_virtual_transfer(block_index)
                    .map_or(&[][..], |(uses, _)| uses)
            } else {
                &[][..]
            };
            let (use_lo, use_hi) = if include_virtual && !virtual_uses_words.is_empty() {
                let first = virtual_uses_words[0].0 as usize;
                let mut last = 0usize;
                for &(word_index, _) in virtual_uses_words.iter().rev() {
                    if (word_index as usize) < word_count {
                        last = word_index as usize + 1;
                        break;
                    }
                }
                if first < last {
                    (first, last)
                } else {
                    (word_count, 0)
                }
            } else {
                (word_count, 0)
            };
            let mut transfer = BlockTransferMeta {
                use_lo,
                use_hi,
                unit_uses_mask: RegisterMask::EMPTY,
                unit_kills_mask: RegisterMask::EMPTY,
            };
            if let Some((_, upward_mask, kills_mask, _, has_high_units, _)) =
                function.blocks.block_unit_masks(block_index)
            {
                if !has_high_units && can_use_unit_masks {
                    transfer.unit_uses_mask = upward_mask & filter_mask;
                    transfer.unit_kills_mask = kills_mask & filter_mask;
                } else {
                    can_use_unit_masks = false;
                }
            } else {
                can_use_unit_masks = false;
            }
            transfers.push(transfer);
        }
        flow.can_use_unit_masks = can_use_unit_masks;
        flow.word_count = word_count;
        if flow.blocks.len() < num_blocks {
            flow.blocks.resize_with(num_blocks, BlockFlow::default);
        } else {
            flow.blocks.truncate(num_blocks);
        }
        for state in &mut flow.blocks {
            state.unit_entry_mask = RegisterMask::EMPTY;
            state.unit_exit_mask = RegisterMask::EMPTY;
            if !state.virtual_entry.is_empty() {
                state.virtual_entry.clear();
            }
            if !state.virtual_exit.is_empty() {
                state.virtual_exit.clear();
            }
            if !state.unit_entry.is_empty() {
                state.unit_entry.clear();
            }
            if !state.unit_exit.is_empty() {
                state.unit_exit.clear();
            }
        }
        // Single-block zero-edge compact fast path: skips predecessor CSR,
        // valid-register bitset, worklist ring, and fixpoint iteration entirely.
        if include_virtual
            && !materialize_virtual
            && num_blocks == 1
            && total_edges == 0
            && can_use_unit_masks
        {
            flow.valid_register_bits.clear();
            if flow.virtual_entry_bits.len() < word_count {
                flow.virtual_entry_bits.resize(word_count, 0u64);
            }
            let transfer = &transfers[0];
            let mut new_lo = word_count;
            let mut new_hi = 0usize;
            if let Some((virtual_uses_words, _)) = function.blocks.block_virtual_transfer(0) {
                for &(word_index, mask) in virtual_uses_words {
                    let wi = word_index as usize;
                    if wi < word_count && mask != 0 {
                        flow.virtual_entry_bits[wi] = mask;
                        if wi < new_lo {
                            new_lo = wi;
                        }
                        if wi + 1 > new_hi {
                            new_hi = wi + 1;
                        }
                    }
                }
            }
            flow.entry_lo.clear();
            flow.entry_lo.push(new_lo as u32);
            flow.entry_hi.clear();
            flow.entry_hi.push(new_hi as u32);
            flow.blocks[0].unit_entry_mask = transfer.unit_uses_mask;
            flow.blocks[0].unit_exit_mask = RegisterMask::EMPTY;
            return Ok(());
        }
        scratch.pred_counts.clear();
        scratch.pred_counts.resize(num_blocks, 0u32);
        let pred_counts = &mut scratch.pred_counts;
        if total_edges > 0 {
            for block_index in 0..num_blocks {
                let e_start = flow.edge_offsets[block_index] as usize;
                let e_end = flow.edge_offsets[block_index + 1] as usize;
                for &target in &flow.edge_targets[e_start..e_end] {
                    pred_counts[target as usize] += 1;
                }
            }
        }
        scratch.pred_offsets.clear();
        scratch.pred_offsets.resize(num_blocks + 1, 0u32);
        let pred_offsets = &mut scratch.pred_offsets;
        for block_index in 0..num_blocks {
            pred_offsets[block_index + 1] = pred_offsets[block_index] + pred_counts[block_index];
        }
        // Reuse `pred_counts` in place as write cursors to avoid an extra allocation.
        pred_counts.copy_from_slice(&pred_offsets[..num_blocks]);
        let pred_cursors = pred_counts;
        scratch.pred_entries.clear();
        scratch.pred_entries.resize(total_edges, 0u32);
        let pred_entries = &mut scratch.pred_entries;
        for block_index in 0..num_blocks {
            let e_start = flow.edge_offsets[block_index] as usize;
            let e_end = flow.edge_offsets[block_index + 1] as usize;
            for &target in &flow.edge_targets[e_start..e_end] {
                let target = target as usize;
                let write_position = pred_cursors[target] as usize;
                pred_entries[write_position] = block_index as u32;
                pred_cursors[target] = (write_position + 1) as u32;
            }
        }
        let mut fallback_use_offsets: Vec<u32> = Vec::new();
        let mut fallback_uses: Vec<RegisterUnitId> = Vec::new();
        let mut fallback_kill_offsets: Vec<u32> = Vec::new();
        let mut fallback_kills: Vec<RegisterUnitId> = Vec::new();
        if !can_use_unit_masks {
            fallback_use_offsets.reserve(num_blocks + 1);
            fallback_kill_offsets.reserve(num_blocks + 1);
            fallback_use_offsets.push(0);
            fallback_kill_offsets.push(0);
            for block_index in 0..num_blocks {
                let use_start = fallback_uses.len();
                let kill_start = fallback_kills.len();
                if let Some((upward_unit_uses, unit_kills)) =
                    function.blocks.block_unit_transfer(block_index)
                {
                    if let Some(filter) = unit_filter {
                        for &unit in upward_unit_uses {
                            if filter.contains(unit) {
                                fallback_uses.push(unit);
                            }
                        }
                        for &unit in unit_kills {
                            if filter.contains(unit) {
                                fallback_kills.push(unit);
                            }
                        }
                    } else {
                        fallback_uses.extend_from_slice(upward_unit_uses);
                        fallback_kills.extend_from_slice(unit_kills);
                    }
                    let uses_tail = &mut fallback_uses[use_start..];
                    if uses_tail.len() > 1 {
                        if !uses_tail.is_sorted() {
                            uses_tail.sort_unstable();
                        }
                        let mut write_slot = 1usize;
                        for read_slot in 1..uses_tail.len() {
                            if uses_tail[read_slot] != uses_tail[write_slot - 1] {
                                uses_tail[write_slot] = uses_tail[read_slot];
                                write_slot += 1;
                            }
                        }
                        fallback_uses.truncate(use_start + write_slot);
                    }
                    let kills_tail = &mut fallback_kills[kill_start..];
                    if kills_tail.len() > 1 {
                        if !kills_tail.is_sorted() {
                            kills_tail.sort_unstable();
                        }
                        let mut write_slot = 1usize;
                        for read_slot in 1..kills_tail.len() {
                            if kills_tail[read_slot] != kills_tail[write_slot - 1] {
                                kills_tail[write_slot] = kills_tail[read_slot];
                                write_slot += 1;
                            }
                        }
                        fallback_kills.truncate(kill_start + write_slot);
                    }
                }
                fallback_use_offsets.push(
                    u32::try_from(fallback_uses.len()).expect("fallback unit uses fit in u32"),
                );
                fallback_kill_offsets.push(
                    u32::try_from(fallback_kills.len()).expect("fallback unit kills fit in u32"),
                );
            }
        }
        flow.valid_register_bits.clear();
        if include_virtual && total_edges > 0 {
            flow.valid_register_bits.resize(word_count, 0);
            let mut duplicate_register_bits: Vec<u64> = Vec::new();
            for register in &function.virtual_registers {
                let id = register.id.0;
                if bit_test(&flow.valid_register_bits, id) {
                    if duplicate_register_bits.is_empty() {
                        duplicate_register_bits.resize(word_count, 0);
                    }
                    bit_set(&mut duplicate_register_bits, id);
                } else {
                    bit_set(&mut flow.valid_register_bits, id);
                }
            }
            if !duplicate_register_bits.is_empty() {
                for (valid, &dup) in flow
                    .valid_register_bits
                    .iter_mut()
                    .zip(&duplicate_register_bits)
                {
                    *valid &= !dup;
                }
            }
        }
        if !include_virtual
            && ((can_use_unit_masks
                && transfers
                    .iter()
                    .all(|transfer| transfer.unit_uses_mask == RegisterMask::EMPTY))
                || (!can_use_unit_masks && fallback_uses.is_empty()))
        {
            return Ok(());
        }
        let needed_bits = if include_virtual {
            num_blocks * word_count
        } else {
            0
        };
        if include_virtual && flow.virtual_entry_bits.len() < needed_bits {
            flow.virtual_entry_bits.resize(needed_bits, 0u64);
        }
        let virtual_entry_bits = &mut flow.virtual_entry_bits;
        flow.entry_lo.clear();
        if include_virtual {
            flow.entry_lo.resize(num_blocks, word_count as u32);
        }
        let entry_lo = &mut flow.entry_lo;
        flow.entry_hi.clear();
        if include_virtual {
            flow.entry_hi.resize(num_blocks, 0u32);
        }
        let entry_hi = &mut flow.entry_hi;
        scratch.next_exit_bits.clear();
        scratch.next_exit_bits.resize(word_count, 0u64);
        let next_exit_bits = &mut scratch.next_exit_bits;
        scratch.scratch_param_bits.clear();
        scratch.scratch_param_bits.resize(word_count, 0u64);
        let scratch_param_bits = &mut scratch.scratch_param_bits;
        let mut fallback_units = if can_use_unit_masks {
            None
        } else {
            Some(FallbackUnitBitsets::from_transfers(
                num_blocks,
                &fallback_use_offsets,
                &fallback_uses,
                &fallback_kill_offsets,
                &fallback_kills,
            ))
        };
        scratch.pending.clear();
        scratch.pending.resize(num_blocks, true);
        let pending = &mut scratch.pending;
        let ring_cap = num_blocks.max(1).next_power_of_two();
        let ring_mask = ring_cap - 1;
        scratch.work_ring.clear();
        scratch.work_ring.resize(ring_cap, 0u32);
        let work_ring = &mut scratch.work_ring;
        let mut work_head = 0usize;
        let mut work_tail = 0usize;
        for block_raw in (0..num_blocks as u32).rev() {
            work_ring[work_tail] = block_raw;
            work_tail += 1;
        }
        while work_head != work_tail {
            let block_raw = work_ring[work_head & ring_mask];
            work_head += 1;
            let block_index = block_raw as usize;
            pending[block_index] = false;
            let mut schedule_predecessors = |entry_changed: bool| {
                if entry_changed {
                    let p_start = pred_offsets[block_index] as usize;
                    let p_end = pred_offsets[block_index + 1] as usize;
                    for &pred_raw in &pred_entries[p_start..p_end] {
                        let pred = pred_raw as usize;
                        if !pending[pred] {
                            pending[pred] = true;
                            work_ring[work_tail & ring_mask] = pred_raw;
                            work_tail += 1;
                        }
                    }
                }
            };
            let e_start = flow.edge_offsets[block_index] as usize;
            let e_end = flow.edge_offsets[block_index + 1] as usize;
            if include_virtual {
                let mut unit_exit_mask = RegisterMask::EMPTY;
                let transfer = &transfers[block_index];
                let old_lo = entry_lo[block_index] as usize;
                let old_hi = entry_hi[block_index] as usize;
                let mut diff = 0u64;
                let single_plain_target = if e_end == e_start + 1 {
                    let target = flow.edge_targets[e_start] as usize;
                    let sub_start = flow.edge_sub_offsets[e_start] as usize;
                    let sub_end = flow.edge_sub_offsets[e_start + 1] as usize;
                    if sub_start == sub_end && target != block_index {
                        Some(target)
                    } else {
                        None
                    }
                } else {
                    None
                };
                if e_start == e_end {
                    let low = transfer.use_lo.min(old_lo);
                    let high = transfer.use_hi.max(old_hi);
                    if low < high {
                        let b_base = block_index * word_count;
                        let entry_slice = &mut virtual_entry_bits[b_base..b_base + word_count];
                        let uses = function
                            .blocks
                            .block_virtual_transfer(block_index)
                            .map_or(&[][..], |(uses, _)| uses);
                        let mut ui = 0usize;
                        while ui < uses.len() && (uses[ui].0 as usize) < low {
                            ui += 1;
                        }
                        let mut new_lo = word_count;
                        let mut new_hi = 0usize;
                        for (offset, entry_slot) in entry_slice[low..high].iter_mut().enumerate() {
                            let word_index = low + offset;
                            let entry_w = if ui < uses.len() && uses[ui].0 as usize == word_index {
                                let mask = uses[ui].1;
                                ui += 1;
                                mask
                            } else {
                                0
                            };
                            let old_w = *entry_slot;
                            diff |= old_w ^ entry_w;
                            *entry_slot = entry_w;
                            if entry_w != 0 {
                                if new_lo == word_count {
                                    new_lo = word_index;
                                }
                                new_hi = word_index + 1;
                            }
                        }
                        entry_lo[block_index] = new_lo as u32;
                        entry_hi[block_index] = new_hi as u32;
                    }
                } else if let Some(target) = single_plain_target {
                    if can_use_unit_masks {
                        unit_exit_mask = flow.blocks[target].unit_entry_mask;
                    }
                    let t_lo = entry_lo[target] as usize;
                    let t_hi = entry_hi[target] as usize;
                    let low = t_lo.min(transfer.use_lo).min(old_lo);
                    let high = t_hi.max(transfer.use_hi).max(old_hi);
                    if low < high {
                        let b_base = block_index * word_count;
                        let t_base = target * word_count;
                        let (entry_slice, target_slice) = if b_base < t_base {
                            let (left, right) = virtual_entry_bits.split_at_mut(t_base);
                            (&mut left[b_base..b_base + word_count], &right[..word_count])
                        } else {
                            let (left, right) = virtual_entry_bits.split_at_mut(b_base);
                            (&mut right[..word_count], &left[t_base..t_base + word_count])
                        };
                        let (virtual_uses_words, virtual_kills_words) = function
                            .blocks
                            .block_virtual_transfer(block_index)
                            .unwrap_or((&[], &[]));
                        let (changed_bits, new_lo, new_hi) = apply_transfer_range(
                            entry_slice,
                            target_slice,
                            virtual_kills_words,
                            virtual_uses_words,
                            low,
                            high,
                            word_count,
                        );
                        diff = changed_bits;
                        entry_lo[block_index] = new_lo;
                        entry_hi[block_index] = new_hi;
                    }
                } else {
                    let mut exit_lo = word_count;
                    let mut exit_hi = 0usize;
                    for edge_idx in e_start..e_end {
                        let target = flow.edge_targets[edge_idx] as usize;
                        let sub_start = flow.edge_sub_offsets[edge_idx] as usize;
                        let sub_end = flow.edge_sub_offsets[edge_idx + 1] as usize;
                        let t_lo = entry_lo[target] as usize;
                        let t_hi = entry_hi[target] as usize;
                        if t_lo < t_hi {
                            let t_base = target * word_count;
                            let target_entry = &virtual_entry_bits[t_base..t_base + word_count];
                            if sub_start == sub_end {
                                for (destination, &source) in next_exit_bits[t_lo..t_hi]
                                    .iter_mut()
                                    .zip(&target_entry[t_lo..t_hi])
                                {
                                    *destination |= source;
                                }
                                exit_lo = exit_lo.min(t_lo);
                                exit_hi = exit_hi.max(t_hi);
                            } else {
                                let subs = &flow.edge_subs[sub_start..sub_end];
                                for &(parameter, _) in subs {
                                    bit_set(scratch_param_bits, parameter.0);
                                }
                                for ((destination, &source), &param_w) in next_exit_bits[t_lo..t_hi]
                                    .iter_mut()
                                    .zip(&target_entry[t_lo..t_hi])
                                    .zip(&scratch_param_bits[t_lo..t_hi])
                                {
                                    *destination |= source & !param_w;
                                }
                                exit_lo = exit_lo.min(t_lo);
                                exit_hi = exit_hi.max(t_hi);
                                for &(parameter, _) in subs {
                                    scratch_param_bits[parameter.0 as usize / 64] = 0;
                                }
                                for &(parameter, argument) in subs {
                                    if bit_test(target_entry, parameter.0) {
                                        let arg_w = argument.0 as usize / 64;
                                        next_exit_bits[arg_w] |= 1u64 << (argument.0 & 63);
                                        exit_lo = exit_lo.min(arg_w);
                                        exit_hi = exit_hi.max(arg_w + 1);
                                    }
                                }
                            }
                        }
                        if can_use_unit_masks {
                            unit_exit_mask |= flow.blocks[target].unit_entry_mask;
                        }
                    }
                    let low = exit_lo.min(transfer.use_lo).min(old_lo);
                    let high = exit_hi.max(transfer.use_hi).max(old_hi);
                    if low < high {
                        let b_base = block_index * word_count;
                        let entry_slice = &mut virtual_entry_bits[b_base..b_base + word_count];
                        let (virtual_uses_words, virtual_kills_words) = function
                            .blocks
                            .block_virtual_transfer(block_index)
                            .unwrap_or((&[], &[]));
                        let (changed_bits, new_lo, new_hi) = apply_transfer_range(
                            entry_slice,
                            next_exit_bits,
                            virtual_kills_words,
                            virtual_uses_words,
                            low,
                            high,
                            word_count,
                        );
                        diff = changed_bits;
                        entry_lo[block_index] = new_lo;
                        entry_hi[block_index] = new_hi;
                    }
                    if exit_lo < exit_hi {
                        next_exit_bits[exit_lo..exit_hi].fill(0);
                    }
                }
                let virtual_changed = diff != 0;
                let entry_changed = if can_use_unit_masks {
                    let unit_entry_mask =
                        (unit_exit_mask & !transfer.unit_kills_mask) | transfer.unit_uses_mask;
                    let state = &mut flow.blocks[block_index];
                    let changed = virtual_changed || state.unit_entry_mask != unit_entry_mask;
                    state.unit_entry_mask = unit_entry_mask;
                    state.unit_exit_mask = unit_exit_mask;
                    changed
                } else {
                    let unit_changed = fallback_units
                        .as_mut()
                        .expect("fallback unit bitsets initialized when !can_use_unit_masks")
                        .update_block(block_index, &flow.edge_targets[e_start..e_end]);
                    virtual_changed || unit_changed
                };
                schedule_predecessors(entry_changed);
            } else if can_use_unit_masks {
                let mut unit_exit_mask = RegisterMask::EMPTY;
                for &target in &flow.edge_targets[e_start..e_end] {
                    unit_exit_mask |= flow.blocks[target as usize].unit_entry_mask;
                }
                let transfer = &transfers[block_index];
                let unit_entry_mask =
                    (unit_exit_mask & !transfer.unit_kills_mask) | transfer.unit_uses_mask;
                let state = &mut flow.blocks[block_index];
                let entry_changed = state.unit_entry_mask != unit_entry_mask;
                state.unit_entry_mask = unit_entry_mask;
                state.unit_exit_mask = unit_exit_mask;
                schedule_predecessors(entry_changed);
            } else {
                let entry_changed = fallback_units
                    .as_mut()
                    .expect("fallback unit bitsets initialized when !can_use_unit_masks")
                    .update_block(block_index, &flow.edge_targets[e_start..e_end]);
                schedule_predecessors(entry_changed);
            }
        }
        if include_virtual && !flow.valid_register_bits.is_empty() {
            for block_index in 0..num_blocks {
                if pred_offsets[block_index] == pred_offsets[block_index + 1] {
                    continue;
                }
                let low = entry_lo[block_index] as usize;
                let high = entry_hi[block_index] as usize;
                if low < high {
                    let b_base = block_index * word_count;
                    let entry_slice = &virtual_entry_bits[b_base..b_base + word_count];
                    for (&entry_w, &valid_w) in entry_slice[low..high]
                        .iter()
                        .zip(&flow.valid_register_bits[low..high])
                    {
                        if (entry_w & !valid_w) != 0 {
                            return Err(mismatch());
                        }
                    }
                }
            }
        }
        for (block_index, state) in flow.blocks.iter_mut().enumerate() {
            if include_virtual && materialize_virtual {
                let low = entry_lo[block_index] as usize;
                let high = entry_hi[block_index] as usize;
                if low < high {
                    let b_base = block_index * word_count;
                    state.virtual_entry =
                        bits_to_vregs_range(&virtual_entry_bits[b_base + low..b_base + high], low);
                }
                let e_start = flow.edge_offsets[block_index] as usize;
                let e_end = flow.edge_offsets[block_index + 1] as usize;
                if e_end == e_start + 1
                    && flow.edge_sub_offsets[e_start] == flow.edge_sub_offsets[e_start + 1]
                {
                    let target = flow.edge_targets[e_start] as usize;
                    let t_lo = entry_lo[target] as usize;
                    let t_hi = entry_hi[target] as usize;
                    if t_lo < t_hi {
                        let t_base = target * word_count;
                        state.virtual_exit = bits_to_vregs_range(
                            &virtual_entry_bits[t_base + t_lo..t_base + t_hi],
                            t_lo,
                        );
                    }
                } else if e_start < e_end {
                    let mut exit_lo = word_count;
                    let mut exit_hi = 0usize;
                    for edge_idx in e_start..e_end {
                        let target = flow.edge_targets[edge_idx] as usize;
                        let sub_start = flow.edge_sub_offsets[edge_idx] as usize;
                        let sub_end = flow.edge_sub_offsets[edge_idx + 1] as usize;
                        let t_lo = entry_lo[target] as usize;
                        let t_hi = entry_hi[target] as usize;
                        if t_lo < t_hi {
                            let t_base = target * word_count;
                            let target_entry = &virtual_entry_bits[t_base..t_base + word_count];
                            if sub_start == sub_end {
                                for (destination, &source) in next_exit_bits[t_lo..t_hi]
                                    .iter_mut()
                                    .zip(&target_entry[t_lo..t_hi])
                                {
                                    *destination |= source;
                                }
                                exit_lo = exit_lo.min(t_lo);
                                exit_hi = exit_hi.max(t_hi);
                            } else {
                                let subs = &flow.edge_subs[sub_start..sub_end];
                                for &(parameter, _) in subs {
                                    bit_set(scratch_param_bits, parameter.0);
                                }
                                for ((destination, &source), &param_w) in next_exit_bits[t_lo..t_hi]
                                    .iter_mut()
                                    .zip(&target_entry[t_lo..t_hi])
                                    .zip(&scratch_param_bits[t_lo..t_hi])
                                {
                                    *destination |= source & !param_w;
                                }
                                exit_lo = exit_lo.min(t_lo);
                                exit_hi = exit_hi.max(t_hi);
                                for &(parameter, _) in subs {
                                    scratch_param_bits[parameter.0 as usize / 64] = 0;
                                }
                                for &(parameter, argument) in subs {
                                    if bit_test(target_entry, parameter.0) {
                                        let arg_w = argument.0 as usize / 64;
                                        next_exit_bits[arg_w] |= 1u64 << (argument.0 & 63);
                                        exit_lo = exit_lo.min(arg_w);
                                        exit_hi = exit_hi.max(arg_w + 1);
                                    }
                                }
                            }
                        }
                    }
                    if exit_lo < exit_hi {
                        state.virtual_exit =
                            bits_to_vregs_range(&next_exit_bits[exit_lo..exit_hi], exit_lo);
                        next_exit_bits[exit_lo..exit_hi].fill(0);
                    }
                }
            }
            if can_use_unit_masks {
                // Compact virtual-flow mode (`include_virtual && !materialize_virtual`) reads
                // `unit_entry_mask` and `unit_exit_mask` directly without per-block `Vec`s.
                if materialize_virtual || !include_virtual {
                    state.unit_entry = mask_to_units(state.unit_entry_mask);
                    state.unit_exit = mask_to_units(state.unit_exit_mask);
                }
            } else if let Some(units) = fallback_units.as_mut() {
                let e_start = flow.edge_offsets[block_index] as usize;
                let e_end = flow.edge_offsets[block_index + 1] as usize;
                state.unit_entry = units.materialize_entry(block_index);
                state.unit_exit = units.materialize_exit(&flow.edge_targets[e_start..e_end]);
            }
        }
        if include_virtual && materialize_virtual {
            for block_index in 0..num_blocks {
                let low = entry_lo[block_index] as usize;
                let high = entry_hi[block_index] as usize;
                if low < high {
                    let base = block_index * word_count;
                    virtual_entry_bits[base + low..base + high].fill(0);
                }
            }
            entry_lo.clear();
            entry_hi.clear();
        }
        Ok(())
    }

    #[inline]
    pub(crate) fn word_count(&self) -> usize {
        self.word_count
    }

    #[inline]
    pub(crate) fn virtual_entry_contains(
        &self,
        block_index: usize,
        register: VirtualRegisterId,
    ) -> bool {
        if !self.entry_lo.is_empty() {
            let low = self.entry_lo[block_index] as usize;
            let high = self.entry_hi[block_index] as usize;
            let word_idx = (register.0 as usize) >> 6;
            if word_idx < low || word_idx >= high {
                return false;
            }
            let base = block_index * self.word_count;
            (self.virtual_entry_bits[base + word_idx] & (1u64 << (register.0 & 63))) != 0
        } else {
            self.blocks[block_index]
                .virtual_entry
                .binary_search(&register)
                .is_ok()
        }
    }

    #[inline]
    pub(crate) fn for_each_virtual_entry(
        &self,
        block_index: usize,
        mut visit: impl FnMut(VirtualRegisterId),
    ) {
        if !self.entry_lo.is_empty() {
            let low = self.entry_lo[block_index] as usize;
            let high = self.entry_hi[block_index] as usize;
            if low < high {
                let base = block_index * self.word_count;
                for (offset, &word) in self.virtual_entry_bits[base + low..base + high]
                    .iter()
                    .enumerate()
                {
                    let mut bits = word;
                    let base_reg = (low + offset) << 6;
                    while bits != 0 {
                        let bit = bits.trailing_zeros() as usize;
                        bits &= bits - 1;
                        visit(VirtualRegisterId((base_reg + bit) as u32));
                    }
                }
            }
        } else {
            for &reg in &self.blocks[block_index].virtual_entry {
                visit(reg);
            }
        }
    }

    pub(crate) fn for_each_virtual_exit(
        &self,
        block_index: usize,
        scratch_exit: &mut [u64],
        scratch_param: &mut [u64],
        mut visit: impl FnMut(VirtualRegisterId),
    ) {
        if self.entry_lo.is_empty() {
            for &reg in &self.blocks[block_index].virtual_exit {
                visit(reg);
            }
            return;
        }
        let e_start = self.edge_offsets[block_index] as usize;
        let e_end = self.edge_offsets[block_index + 1] as usize;
        if e_start == e_end {
            return;
        }
        if e_end == e_start + 1
            && self.edge_sub_offsets[e_start] == self.edge_sub_offsets[e_start + 1]
        {
            let target = self.edge_targets[e_start] as usize;
            self.for_each_virtual_entry(target, visit);
            return;
        }
        let word_count = self.word_count;
        let mut exit_lo = word_count;
        let mut exit_hi = 0usize;
        for edge_idx in e_start..e_end {
            let target = self.edge_targets[edge_idx] as usize;
            let sub_start = self.edge_sub_offsets[edge_idx] as usize;
            let sub_end = self.edge_sub_offsets[edge_idx + 1] as usize;
            let t_lo = self.entry_lo[target] as usize;
            let t_hi = self.entry_hi[target] as usize;
            if t_lo < t_hi {
                let t_base = target * word_count;
                let target_entry = &self.virtual_entry_bits[t_base..t_base + word_count];
                if sub_start == sub_end {
                    for (destination, &source) in scratch_exit[t_lo..t_hi]
                        .iter_mut()
                        .zip(&target_entry[t_lo..t_hi])
                    {
                        *destination |= source;
                    }
                    exit_lo = exit_lo.min(t_lo);
                    exit_hi = exit_hi.max(t_hi);
                } else {
                    let subs = &self.edge_subs[sub_start..sub_end];
                    for &(parameter, _) in subs {
                        bit_set(scratch_param, parameter.0);
                    }
                    for ((destination, &source), &param_w) in scratch_exit[t_lo..t_hi]
                        .iter_mut()
                        .zip(&target_entry[t_lo..t_hi])
                        .zip(&scratch_param[t_lo..t_hi])
                    {
                        *destination |= source & !param_w;
                    }
                    exit_lo = exit_lo.min(t_lo);
                    exit_hi = exit_hi.max(t_hi);
                    for &(parameter, _) in subs {
                        scratch_param[parameter.0 as usize / 64] = 0;
                    }
                    for &(parameter, argument) in subs {
                        if bit_test(target_entry, parameter.0) {
                            let arg_w = argument.0 as usize / 64;
                            scratch_exit[arg_w] |= 1u64 << (argument.0 & 63);
                            exit_lo = exit_lo.min(arg_w);
                            exit_hi = exit_hi.max(arg_w + 1);
                        }
                    }
                }
            }
        }
        if exit_lo < exit_hi {
            for (offset, word) in scratch_exit[exit_lo..exit_hi].iter_mut().enumerate() {
                let mut bits = *word;
                if bits == 0 {
                    continue;
                }
                *word = 0;
                let base_reg = (exit_lo + offset) << 6;
                while bits != 0 {
                    let bit = bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    visit(VirtualRegisterId((base_reg + bit) as u32));
                }
            }
        }
    }

    #[inline]
    pub(crate) fn edge_target_and_subs(
        &self,
        block_index: usize,
        ordinal: usize,
    ) -> (usize, &[(VirtualRegisterId, VirtualRegisterId)]) {
        let edge_idx = self.edge_offsets[block_index] as usize + ordinal;
        let target = self.edge_targets[edge_idx] as usize;
        let sub_start = self.edge_sub_offsets[edge_idx] as usize;
        let sub_end = self.edge_sub_offsets[edge_idx + 1] as usize;
        (target, &self.edge_subs[sub_start..sub_end])
    }

    #[inline]
    pub(super) fn is_valid_register(&self, destination: VirtualRegisterId) -> bool {
        bit_test(&self.valid_register_bits, destination.0)
    }

    pub(crate) fn incoming_argument(
        &self,
        function_index: usize,
        substitutions: &[(VirtualRegisterId, VirtualRegisterId)],
        destination: VirtualRegisterId,
    ) -> Result<VirtualRegisterId, LivenessError> {
        if !self.is_valid_register(destination) {
            return Err(LivenessError::FunctionMismatch {
                function: function_index,
            });
        }
        Ok(substitutions
            .binary_search_by_key(&destination, |(parameter, _)| *parameter)
            .map_or(destination, |binding_index| substitutions[binding_index].1))
    }
}

#[cfg(test)]
mod tests {
    use super::{FallbackUnitBitsets, RegisterUnitId};

    #[test]
    fn fallback_unit_bitsets_propagate_sparse_high_units_across_diamond_loop() {
        // 4-block CFG: 0 -> [1, 2], 1 -> [3], 2 -> [3], 3 -> [1] (loop).
        // Sparse units past the 256-unit inline mask limit, including u16::MAX.
        let u0 = RegisterUnitId(0);
        let u130 = RegisterUnitId(130);
        let u500 = RegisterUnitId(500);
        let umax = RegisterUnitId(u16::MAX);
        let uses = [u0, u130, u500, umax];
        let use_offsets = [0u32, 1, 2, 3, 4];
        // Block 1 kills umax; block 2 kills u500 (unused kill 999 ignored cleanly).
        let kills = [umax, u500, RegisterUnitId(999)];
        let kill_offsets = [0u32, 0, 1, 3, 3];

        let mut units =
            FallbackUnitBitsets::from_transfers(4, &use_offsets, &uses, &kill_offsets, &kills);
        let targets: [&[u32]; 4] = [&[1, 2], &[3], &[3], &[1]];
        loop {
            let mut changed = false;
            for b in (0..4).rev() {
                changed |= units.update_block(b, targets[b]);
            }
            if !changed {
                break;
            }
        }
        // Block 3 uses umax and flows to 1 (which uses u130, kills umax) -> entry[3] = {u130, umax}.
        assert_eq!(units.materialize_entry(3), vec![u130, umax]);
        assert_eq!(units.materialize_exit(targets[3]), vec![u130]);
        // Block 1 kills umax, uses u130, exit={u130, umax} -> entry[1] = {u130}.
        assert_eq!(units.materialize_entry(1), vec![u130]);
        assert_eq!(units.materialize_exit(targets[1]), vec![u130, umax]);
        // Block 2 kills u500, uses u500, exit={u130, umax} -> entry[2] = {u130, u500, umax}.
        assert_eq!(units.materialize_entry(2), vec![u130, u500, umax]);
        // Block 0 uses u0, exit = entry[1] U entry[2] = {u130, u500, umax} -> entry[0] = {u0, u130, u500, umax}.
        assert_eq!(units.materialize_entry(0), vec![u0, u130, u500, umax]);
        assert_eq!(units.materialize_exit(targets[0]), vec![u130, u500, umax]);
    }
}
