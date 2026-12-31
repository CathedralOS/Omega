// Solves backward fixpoint liveness over virtual registers (bounded word-range `u64` bitsets) and architectural register units (`RegisterMask` fast path with `FallbackUnitBitsets` above unit 255).

use register_model::{RegisterMask, RegisterUnitId, UnitBitSet};
use selected_instructions::{SelectedFunction, SelectedValueTransport, VirtualRegisterId};

use super::{LivenessError, control};

#[derive(Clone, Copy, Default)]
pub(crate) struct BlockFlow {
    virtual_entry_start: u32, // Slice range in `FunctionFlow::virtual_pool` (empty in compact mode).
    virtual_entry_end: u32,
    virtual_exit_start: u32, // Slice range in `FunctionFlow::virtual_pool` (empty in compact mode).
    virtual_exit_end: u32,
    unit_entry_start: u32, // Slice range in `FunctionFlow::unit_pool`.
    unit_entry_end: u32,
    unit_exit_start: u32, // Slice range in `FunctionFlow::unit_pool`.
    unit_exit_end: u32,
    pub(crate) unit_entry_mask: RegisterMask, // Valid when all architectural units in the function have ID < RegisterMask::CAPACITY.
    pub(crate) unit_exit_mask: RegisterMask,
    edge_start: u32, // Start index into `FunctionFlow::edges`.
    edge_end: u32,   // Exclusive end index into `FunctionFlow::edges`.
    entry_lo: u32,   // First non-zero word index in `virtual_entry_bits` (`word_count` if empty).
    entry_hi: u32,   // One past last non-zero word index (`0` if empty).
}

#[derive(Clone, Copy, Default)]
struct EdgeFlow {
    target: u32,
    sub_start: u32,
    sub_end: u32,
}

pub(crate) struct FunctionFlow {
    pub(crate) can_use_unit_masks: bool,
    compact_virtual: bool, // True when `virtual_entry_bits` + per-block `entry_lo`/`entry_hi` are live.
    pub(crate) blocks: Vec<BlockFlow>,
    virtual_pool: Vec<VirtualRegisterId>, // Flat materialized per-block virtual entry/exit sets.
    unit_pool: Vec<RegisterUnitId>, // Flat materialized per-block architectural unit entry/exit sets.
    edges: Vec<EdgeFlow>, // Flat CSR outgoing edges per block (`blocks[b].edge_start..edge_end`).
    edge_subs: Vec<(VirtualRegisterId, VirtualRegisterId)>, // Sorted `(parameter, argument)` pairs per edge.
    valid_register_bits: Vec<u64>, // Bitset of uniquely declared virtual registers (duplicates cleared).
    valid_identity_count: Option<u32>, // Dense `0..count` valid set when virtual registers are identity-indexed.
    virtual_entry_bits: Vec<u64>, // Populated in compact mode: `num_blocks * word_count` flat bitset.
    word_count: usize, // `u64` words per block needed to cover all referenced virtual registers.
}
impl FunctionFlow {
    pub(crate) fn buffer_bytes(&self) -> usize {
        self.blocks.capacity() * size_of::<BlockFlow>()
            + self.virtual_pool.capacity() * size_of::<VirtualRegisterId>()
            + self.unit_pool.capacity() * size_of::<RegisterUnitId>()
            + self.edges.capacity() * size_of::<EdgeFlow>()
            + self.edge_subs.capacity() * size_of::<(VirtualRegisterId, VirtualRegisterId)>()
            + self.valid_register_bits.capacity() * size_of::<u64>()
            + self.virtual_entry_bits.capacity() * size_of::<u64>()
    }
}

#[derive(Clone, Copy, Default)]
struct BlockTransferMeta {
    use_lo: u32,     // Lowest word index in `virtual_uses_words` (`word_count` if empty).
    use_hi: u32,     // One past highest word index in `virtual_uses_words` (`0` if empty).
    pred_start: u32, // CSR start offset in `FlowScratch::pred_entries`.
    pred_end: u32,   // CSR exclusive end offset in `FlowScratch::pred_entries`.
    pending: bool,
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
    let mut kill_cursor = 0usize;
    while kill_cursor < kills.len() && (kills[kill_cursor].0 as usize) < low {
        kill_cursor += 1;
    }
    let mut use_cursor = 0usize;
    while use_cursor < uses.len() && (uses[use_cursor].0 as usize) < low {
        use_cursor += 1;
    }
    let mut diff = 0u64;
    for word_index in low..high {
        let kill_w = if kill_cursor < kills.len() && kills[kill_cursor].0 as usize == word_index {
            let mask = kills[kill_cursor].1;
            kill_cursor += 1;
            mask
        } else {
            0
        };
        let use_w = if use_cursor < uses.len() && uses[use_cursor].0 as usize == word_index {
            let mask = uses[use_cursor].1;
            use_cursor += 1;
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

#[inline]
fn push_mask_units(mask: RegisterMask, out: &mut Vec<RegisterUnitId>) {
    out.extend(mask.iter_ones().map(RegisterUnitId));
}

pub(super) fn mask_to_units(mask: RegisterMask) -> Vec<RegisterUnitId> {
    let mut units = Vec::with_capacity(mask.count_ones() as usize);
    push_mask_units(mask, &mut units);
    units
}

/// Coordinate-compressed storage for functions with units outside the inline mask.
/// Stores `use_bits`, `kill_bits`, `entry_bits` (each `block_words = num_blocks * word_count`)
/// followed by `scratch_exit` (`word_count`) in one contiguous `words` buffer.
struct FallbackUnitBitsets {
    catalog: Vec<RegisterUnitId>,
    word_count: usize,
    block_words: usize,
    words: Vec<u64>,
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
                block_words: 0,
                words: Vec::new(),
            };
        }
        let mut catalog = uses.to_vec();
        catalog.sort_unstable();
        catalog.dedup();
        let word_count = catalog.len().div_ceil(64);
        let block_words = num_blocks * word_count;
        let mut words = vec![0u64; block_words * 3 + word_count];
        for block in 0..num_blocks {
            let base = block * word_count;
            let u_start = use_offsets[block] as usize;
            let u_end = use_offsets[block + 1] as usize;
            for &unit in &uses[u_start..u_end] {
                let unit_index = catalog
                    .binary_search(&unit)
                    .expect("every upward-used unit is present in the catalog");
                words[base + (unit_index >> 6)] |= 1u64 << (unit_index & 63);
            }
            let k_start = kill_offsets[block] as usize;
            let k_end = kill_offsets[block + 1] as usize;
            for &unit in &kills[k_start..k_end] {
                if let Ok(unit_index) = catalog.binary_search(&unit) {
                    words[block_words + base + (unit_index >> 6)] |= 1u64 << (unit_index & 63);
                }
            }
        }
        Self {
            catalog,
            word_count,
            block_words,
            words,
        }
    }

    fn update_block(&mut self, block_index: usize, targets: impl Iterator<Item = u32>) -> bool {
        let wc = self.word_count;
        if wc == 0 {
            return false;
        }
        let bw = self.block_words;
        let (use_kill_entry, scratch_exit) = self.words.split_at_mut(bw * 3);
        let (use_bits, kill_and_entry) = use_kill_entry.split_at_mut(bw);
        let (kill_bits, entry_bits) = kill_and_entry.split_at_mut(bw);
        scratch_exit.fill(0);
        for target in targets {
            let t_base = target as usize * wc;
            for (destination, &source) in scratch_exit
                .iter_mut()
                .zip(&entry_bits[t_base..t_base + wc])
            {
                *destination |= source;
            }
        }
        let b_base = block_index * wc;
        let mut diff = 0u64;
        for word_index in 0..wc {
            let next = (scratch_exit[word_index] & !kill_bits[b_base + word_index])
                | use_bits[b_base + word_index];
            let slot = &mut entry_bits[b_base + word_index];
            diff |= *slot ^ next;
            *slot = next;
        }
        diff != 0
    }

    fn push_entry_into(&self, block_index: usize, out: &mut Vec<RegisterUnitId>) {
        let wc = self.word_count;
        if wc == 0 {
            return;
        }
        let b_base = self.block_words * 2 + block_index * wc;
        push_bits_catalog_units(&self.words[b_base..b_base + wc], &self.catalog, out);
    }

    fn push_exit_into(
        &mut self,
        targets: impl Iterator<Item = u32>,
        out: &mut Vec<RegisterUnitId>,
    ) {
        let wc = self.word_count;
        if wc == 0 {
            return;
        }
        let bw = self.block_words;
        let (use_kill_entry, scratch_exit) = self.words.split_at_mut(bw * 3);
        let entry_bits = &use_kill_entry[bw * 2..];
        scratch_exit.fill(0);
        let mut any = false;
        for target in targets {
            any = true;
            let t_base = target as usize * wc;
            for (destination, &source) in scratch_exit
                .iter_mut()
                .zip(&entry_bits[t_base..t_base + wc])
            {
                *destination |= source;
            }
        }
        if !any {
            return;
        }
        push_bits_catalog_units(scratch_exit, &self.catalog, out);
    }
}

fn push_bits_catalog_units(
    words: &[u64],
    catalog: &[RegisterUnitId],
    out: &mut Vec<RegisterUnitId>,
) {
    for (offset, &word) in words.iter().enumerate() {
        let mut bits = word;
        let base = offset << 6;
        while bits != 0 {
            let bit = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            out.push(catalog[base + bit]);
        }
    }
}

fn push_bits_vregs_range(words: &[u64], start_word: usize, out: &mut Vec<VirtualRegisterId>) {
    for (offset, &word) in words.iter().enumerate() {
        let mut bits = word;
        let base = (start_word + offset) * 64;
        while bits != 0 {
            let bit = bits.trailing_zeros() as usize;
            bits &= bits - 1;
            out.push(VirtualRegisterId((base + bit) as u32));
        }
    }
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
    pred_entries: Vec<u32>,
    /// Contiguous `2 * word_count` scratch bitset (`next_exit_bits`, `scratch_param_bits`).
    scratch_words: Vec<u64>,
    work_ring: Vec<u32>,
    dense_word1_uses: Vec<u64>,
    dense_word1_kills: Vec<u64>,
    dense_word4_uses: Vec<[u64; 4]>,
    dense_word4_kills: Vec<[u64; 4]>,
}
impl FlowScratch {
    pub fn buffer_bytes(&self) -> usize {
        self.parameters_buf.capacity()
            * size_of::<(selected_instructions::SelectedBlockId, usize)>()
            + self.operations_buf.capacity() * size_of::<semantic_vocabulary::OperationId>()
            + self.calls_buf.capacity()
                * size_of::<(selected_instructions::SelectedInstructionId, usize)>()
            + self.transfers.capacity() * size_of::<BlockTransferMeta>()
            + self.dense_ordinals.capacity() * size_of::<u32>()
            + self.sparse_ordinals.capacity()
                * size_of::<(selected_instructions::SelectedBlockId, usize)>()
            + self.pred_entries.capacity() * size_of::<u32>()
            + self.scratch_words.capacity() * size_of::<u64>()
            + self.work_ring.capacity() * size_of::<u32>()
            + (self.dense_word1_uses.capacity() + self.dense_word1_kills.capacity())
                * size_of::<u64>()
            + (self.dense_word4_uses.capacity() + self.dense_word4_kills.capacity())
                * size_of::<[u64; 4]>()
            + self
                .recycled_flow
                .as_ref()
                .map_or(0, FunctionFlow::buffer_bytes)
    }
}

impl FlowScratch {
    pub fn clear(&mut self) {
        if let Some(flow) = &mut self.recycled_flow {
            clear_compact_virtual_entries(flow);
        }
    }
    pub(crate) fn take_flow(&mut self) -> FunctionFlow {
        self.recycled_flow.take().unwrap_or_default()
    }

    pub(crate) fn recycle_flow(&mut self, mut flow: FunctionFlow) {
        clear_compact_virtual_entries(&mut flow);
        self.recycled_flow = Some(flow);
    }
}

fn clear_compact_virtual_entries(flow: &mut FunctionFlow) {
    if flow.compact_virtual && !flow.virtual_entry_bits.is_empty() && flow.word_count > 0 {
        let wc = flow.word_count;
        for (block_index, state) in flow.blocks.iter_mut().enumerate() {
            let low = state.entry_lo as usize;
            let high = state.entry_hi as usize;
            if low < high {
                let base = block_index * wc;
                flow.virtual_entry_bits[base + low..base + high].fill(0);
            }
            state.entry_lo = wc as u32;
            state.entry_hi = 0;
        }
    }
    flow.compact_virtual = false;
}

impl Default for FunctionFlow {
    fn default() -> Self {
        Self {
            can_use_unit_masks: true,
            compact_virtual: false,
            blocks: Vec::new(),
            virtual_pool: Vec::new(),
            unit_pool: Vec::new(),
            edges: Vec::new(),
            edge_subs: Vec::new(),
            valid_register_bits: Vec::new(),
            valid_identity_count: None,
            virtual_entry_bits: Vec::new(),
            word_count: 0,
        }
    }
}

#[derive(Clone, Copy)]
enum UnitFilter<'a> {
    All,
    Mask(RegisterMask),
    Set(&'a UnitBitSet),
}

impl UnitFilter<'_> {
    #[inline]
    fn inline_mask(self) -> RegisterMask {
        match self {
            Self::All => RegisterMask::ALL,
            Self::Mask(mask) => mask,
            Self::Set(set) => set.inline(),
        }
    }

    #[inline]
    fn drops_high_units(self) -> bool {
        match self {
            Self::All => false,
            Self::Mask(_) => true,
            Self::Set(set) => !set.has_high_units(),
        }
    }

    #[inline]
    fn has_high_units(self) -> bool {
        match self {
            Self::All | Self::Mask(_) => false,
            Self::Set(set) => set.has_high_units(),
        }
    }

    #[inline]
    fn contains(self, unit: RegisterUnitId) -> bool {
        match self {
            Self::All => true,
            Self::Mask(mask) => {
                let index = usize::from(unit.0);
                index < RegisterMask::CAPACITY && mask.contains(index)
            }
            Self::Set(set) => set.contains(unit),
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
            UnitFilter::All,
            true,
            &mut scratch,
        )?;
        Ok(flow)
    }

    pub(super) fn compute_compact_into(
        flow: &mut Self,
        function_index: usize,
        function: &SelectedFunction,
        unit_filter: Option<RegisterMask>,
        scratch: &mut FlowScratch,
    ) -> Result<(), LivenessError> {
        let filter = match unit_filter {
            Some(mask) => UnitFilter::Mask(mask),
            None => UnitFilter::All,
        };
        Self::compute_domains_into(flow, function_index, function, true, filter, false, scratch)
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
            UnitFilter::Set(unit_filter),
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
        unit_filter: UnitFilter<'_>,
        materialize_virtual: bool,
        scratch: &mut FlowScratch,
    ) -> Result<(), LivenessError> {
        let mismatch = || LivenessError::FunctionMismatch {
            function: function_index,
        };
        clear_compact_virtual_entries(flow);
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
        let decl_register_count = function.virtual_registers.len();
        let mut regs_identity = include_virtual;
        let mut max_decl_words = if include_virtual {
            let mut max_register_id = 0usize;
            for (slot_index, register) in function.virtual_registers.iter().enumerate() {
                let raw_id = register.id.0 as usize;
                if raw_id != slot_index {
                    regs_identity = false;
                }
                if raw_id > max_register_id {
                    max_register_id = raw_id;
                }
            }
            if decl_register_count == 0 {
                1
            } else {
                (max_register_id / 64) + 1
            }
        } else {
            0
        };
        let filter_mask = unit_filter.inline_mask();
        let filter_drops_high = unit_filter.drops_high_units();
        let mut can_use_unit_masks = !unit_filter.has_high_units();
        let num_blocks = function.blocks.len();
        flow.can_use_unit_masks = can_use_unit_masks;
        flow.compact_virtual = false;
        if flow.blocks.len() < num_blocks {
            flow.blocks.resize_with(num_blocks, BlockFlow::default);
        } else {
            flow.blocks.truncate(num_blocks);
        }
        let mut total_edges = 0usize;
        flow.edges.clear();
        flow.edge_subs.clear();
        let edges = &mut flow.edges;
        let edge_subs = &mut flow.edge_subs;
        scratch.transfers.clear();
        scratch.transfers.reserve(num_blocks);
        let transfers = &mut scratch.transfers;
        let mut block_virtual_slices: Vec<(&[(u32, u64)], &[(u32, u64)])> = if include_virtual {
            Vec::with_capacity(num_blocks)
        } else {
            Vec::new()
        };
        for (block_index, block) in function.blocks.iter().enumerate() {
            let edge_start = edges.len() as u32;
            for successor in control::successors(&block.terminator) {
                let target = resolve_block(successor.block)?;
                total_edges += 1;
                let sub_start = edge_subs.len();
                if include_virtual {
                    for binding in &successor.bindings {
                        if let SelectedValueTransport::Registers {
                            argument,
                            parameter,
                        } = binding.transport
                        {
                            max_decl_words = max_decl_words
                                .max((parameter.0 as usize / 64) + 1)
                                .max((argument.0 as usize / 64) + 1);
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
                                max_decl_words = max_decl_words
                                    .max((parameter.0 as usize / 64) + 1)
                                    .max((argument.0 as usize / 64) + 1);
                                edge_subs.push((parameter, argument));
                            }
                        }
                    }
                    if edge_subs.len() - sub_start > 1 {
                        edge_subs[sub_start..].sort_unstable_by_key(|(parameter, _)| *parameter);
                    }
                }
                edges.push(EdgeFlow {
                    target: target as u32,
                    sub_start: sub_start as u32,
                    sub_end: edge_subs.len() as u32,
                });
            }
            let edge_end = edges.len() as u32;
            let state = &mut flow.blocks[block_index];
            state.virtual_entry_start = 0;
            state.virtual_entry_end = 0;
            state.virtual_exit_start = 0;
            state.virtual_exit_end = 0;
            state.unit_entry_start = 0;
            state.unit_entry_end = 0;
            state.unit_exit_start = 0;
            state.unit_exit_end = 0;
            state.unit_entry_mask = RegisterMask::EMPTY;
            state.unit_exit_mask = RegisterMask::EMPTY;
            state.edge_start = edge_start;
            state.edge_end = edge_end;
            let mut transfer = BlockTransferMeta {
                use_lo: u32::MAX,
                use_hi: 0,
                pred_start: 0,
                pred_end: 0,
                pending: true,
                unit_uses_mask: RegisterMask::EMPTY,
                unit_kills_mask: RegisterMask::EMPTY,
            };
            if let Some((
                virtual_uses_words,
                virtual_kills_words,
                upward_mask,
                kills_mask,
                has_high_units,
                ref_words,
            )) = function.blocks.block_flow_transfer(block_index)
            {
                if include_virtual {
                    if ref_words > max_decl_words {
                        max_decl_words = ref_words;
                    }
                    if !virtual_uses_words.is_empty() {
                        transfer.use_lo = virtual_uses_words[0].0;
                        transfer.use_hi = virtual_uses_words[virtual_uses_words.len() - 1].0 + 1;
                    }
                    block_virtual_slices.push((virtual_uses_words, virtual_kills_words));
                }
                if (!has_high_units || filter_drops_high) && can_use_unit_masks {
                    transfer.unit_uses_mask = upward_mask & filter_mask;
                    transfer.unit_kills_mask = kills_mask & filter_mask;
                } else {
                    can_use_unit_masks = false;
                }
            } else {
                if include_virtual {
                    block_virtual_slices.push((&[], &[]));
                }
                can_use_unit_masks = false;
            }
            transfers.push(transfer);
        }
        let word_count = max_decl_words;
        flow.word_count = word_count;
        for (state, transfer) in flow.blocks.iter_mut().zip(transfers.iter_mut()) {
            state.entry_lo = word_count as u32;
            state.entry_hi = 0;
            if transfer.use_hi == 0 || (transfer.use_lo as usize) >= word_count {
                transfer.use_lo = word_count as u32;
                transfer.use_hi = 0;
            } else if (transfer.use_hi as usize) > word_count {
                transfer.use_hi = word_count as u32;
            }
        }
        flow.can_use_unit_masks = can_use_unit_masks;
        // Single-block zero-edge compact fast path: skips predecessor CSR,
        // valid-register bitset, worklist ring, and fixpoint iteration entirely.
        if include_virtual
            && !materialize_virtual
            && num_blocks == 1
            && total_edges == 0
            && can_use_unit_masks
        {
            flow.valid_register_bits.clear();
            flow.valid_identity_count = None;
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
            flow.compact_virtual = true;
            flow.blocks[0].entry_lo = new_lo as u32;
            flow.blocks[0].entry_hi = new_hi as u32;
            flow.blocks[0].unit_entry_mask = transfer.unit_uses_mask;
            flow.blocks[0].unit_exit_mask = RegisterMask::EMPTY;
            return Ok(());
        }
        if total_edges > 0 {
            for edge in &flow.edges {
                transfers[edge.target as usize].pred_end += 1;
            }
        }
        let mut pred_offset = 0u32;
        for transfer in transfers.iter_mut() {
            let count = transfer.pred_end;
            transfer.pred_start = pred_offset;
            transfer.pred_end = pred_offset;
            pred_offset += count;
        }
        scratch.pred_entries.clear();
        scratch.pred_entries.resize(total_edges, 0u32);
        let pred_entries = &mut scratch.pred_entries;
        for (block_index, state) in flow.blocks.iter().enumerate() {
            let e_start = state.edge_start as usize;
            let e_end = state.edge_end as usize;
            for edge in &flow.edges[e_start..e_end] {
                let target = edge.target as usize;
                let write_position = transfers[target].pred_end as usize;
                pred_entries[write_position] = block_index as u32;
                transfers[target].pred_end = (write_position + 1) as u32;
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
                    if !matches!(unit_filter, UnitFilter::All) {
                        for &unit in upward_unit_uses {
                            if unit_filter.contains(unit) {
                                fallback_uses.push(unit);
                            }
                        }
                        for &unit in unit_kills {
                            if unit_filter.contains(unit) {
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
        flow.valid_identity_count = (include_virtual && total_edges > 0 && regs_identity)
            .then_some(decl_register_count as u32);
        if include_virtual && total_edges > 0 && !regs_identity {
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
            num_blocks.checked_mul(word_count).ok_or_else(mismatch)?
        } else {
            0
        };
        if include_virtual && flow.virtual_entry_bits.len() < needed_bits {
            flow.virtual_entry_bits.resize(needed_bits, 0u64);
        }
        flow.compact_virtual = include_virtual && !materialize_virtual;
        let virtual_entry_bits = &mut flow.virtual_entry_bits;
        scratch.scratch_words.clear();
        scratch.scratch_words.resize(word_count * 2, 0u64);
        let (next_exit_bits, scratch_param_bits) = scratch.scratch_words.split_at_mut(word_count);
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
        if include_virtual && word_count == 1 && can_use_unit_masks {
            scratch.dense_word1_uses.clear();
            scratch.dense_word1_kills.clear();
            scratch.dense_word1_uses.reserve(num_blocks);
            scratch.dense_word1_kills.reserve(num_blocks);
            for &(uses, kills) in &block_virtual_slices {
                let use_mask = uses
                    .first()
                    .filter(|&&(word_index, _)| word_index == 0)
                    .map_or(0, |&(_, bits)| bits);
                let kill_mask = kills
                    .first()
                    .filter(|&&(word_index, _)| word_index == 0)
                    .map_or(0, |&(_, bits)| bits);
                scratch.dense_word1_uses.push(use_mask);
                scratch.dense_word1_kills.push(kill_mask);
            }
            let dense_uses = &scratch.dense_word1_uses;
            let dense_kills = &scratch.dense_word1_kills;
            let edges_slice = &flow.edges;
            let edge_subs_slice = &flow.edge_subs;
            while work_head != work_tail {
                let block_raw = work_ring[work_head & ring_mask];
                work_head += 1;
                let block_index = block_raw as usize;
                let transfer = transfers[block_index];
                transfers[block_index].pending = false;
                let e_start = flow.blocks[block_index].edge_start as usize;
                let e_end = flow.blocks[block_index].edge_end as usize;
                let mut exit_bits = 0u64;
                let mut unit_exit_mask = RegisterMask::EMPTY;
                for edge in &edges_slice[e_start..e_end] {
                    let target = edge.target as usize;
                    let target_bits = virtual_entry_bits[target];
                    if target_bits != 0 {
                        let sub_start = edge.sub_start as usize;
                        let sub_end = edge.sub_end as usize;
                        if sub_start == sub_end {
                            exit_bits |= target_bits;
                        } else {
                            let mut param_mask = 0u64;
                            let mut arg_bits = 0u64;
                            for &(parameter, argument) in &edge_subs_slice[sub_start..sub_end] {
                                let param_bit = 1u64 << (parameter.0 & 63);
                                param_mask |= param_bit;
                                if (target_bits & param_bit) != 0 {
                                    arg_bits |= 1u64 << (argument.0 & 63);
                                }
                            }
                            exit_bits |= (target_bits & !param_mask) | arg_bits;
                        }
                    }
                    unit_exit_mask |= flow.blocks[target].unit_entry_mask;
                }
                let new_entry = (exit_bits & !dense_kills[block_index]) | dense_uses[block_index];
                let old_entry = virtual_entry_bits[block_index];
                virtual_entry_bits[block_index] = new_entry;
                let unit_entry_mask =
                    (unit_exit_mask & !transfer.unit_kills_mask) | transfer.unit_uses_mask;
                let state = &mut flow.blocks[block_index];
                let entry_changed =
                    old_entry != new_entry || state.unit_entry_mask != unit_entry_mask;
                state.unit_entry_mask = unit_entry_mask;
                state.unit_exit_mask = unit_exit_mask;
                if entry_changed {
                    let p_start = transfer.pred_start as usize;
                    let p_end = transfer.pred_end as usize;
                    for &pred_raw in &pred_entries[p_start..p_end] {
                        let pred = pred_raw as usize;
                        if !transfers[pred].pending {
                            transfers[pred].pending = true;
                            work_ring[work_tail & ring_mask] = pred_raw;
                            work_tail += 1;
                        }
                    }
                }
            }
            for (block_index, state) in flow.blocks.iter_mut().enumerate() {
                if virtual_entry_bits[block_index] != 0 {
                    state.entry_lo = 0;
                    state.entry_hi = 1;
                } else {
                    state.entry_lo = 1;
                    state.entry_hi = 0;
                }
            }
        } else if include_virtual && (2..=4).contains(&word_count) && can_use_unit_masks {
            scratch.dense_word4_uses.clear();
            scratch.dense_word4_kills.clear();
            scratch.dense_word4_uses.resize(num_blocks, [0u64; 4]);
            scratch.dense_word4_kills.resize(num_blocks, [0u64; 4]);
            for (block_index, &(uses, kills)) in block_virtual_slices.iter().enumerate() {
                let use_slot = &mut scratch.dense_word4_uses[block_index];
                for &(word_index, bits) in uses {
                    let idx = word_index as usize;
                    if idx < word_count {
                        use_slot[idx] = bits;
                    }
                }
                let kill_slot = &mut scratch.dense_word4_kills[block_index];
                for &(word_index, bits) in kills {
                    let idx = word_index as usize;
                    if idx < word_count {
                        kill_slot[idx] = bits;
                    }
                }
            }
            let dense_uses = &scratch.dense_word4_uses;
            let dense_kills = &scratch.dense_word4_kills;
            let edges_slice = &flow.edges;
            let edge_subs_slice = &flow.edge_subs;
            while work_head != work_tail {
                let block_raw = work_ring[work_head & ring_mask];
                work_head += 1;
                let block_index = block_raw as usize;
                let transfer = transfers[block_index];
                transfers[block_index].pending = false;
                let e_start = flow.blocks[block_index].edge_start as usize;
                let e_end = flow.blocks[block_index].edge_end as usize;
                let mut exit_words = [0u64; 4];
                let mut unit_exit_mask = RegisterMask::EMPTY;
                for edge in &edges_slice[e_start..e_end] {
                    let target = edge.target as usize;
                    let target_base = target * word_count;
                    let sub_start = edge.sub_start as usize;
                    let sub_end = edge.sub_end as usize;
                    if sub_start == sub_end {
                        for lane in 0..word_count {
                            exit_words[lane] |= virtual_entry_bits[target_base + lane];
                        }
                    } else {
                        let mut param_words = [0u64; 4];
                        let mut arg_words = [0u64; 4];
                        for &(parameter, argument) in &edge_subs_slice[sub_start..sub_end] {
                            let param_lane = (parameter.0 as usize) >> 6;
                            let param_bit = 1u64 << (parameter.0 & 63);
                            param_words[param_lane] |= param_bit;
                            if (virtual_entry_bits[target_base + param_lane] & param_bit) != 0 {
                                arg_words[(argument.0 as usize) >> 6] |= 1u64 << (argument.0 & 63);
                            }
                        }
                        for lane in 0..word_count {
                            exit_words[lane] |= (virtual_entry_bits[target_base + lane]
                                & !param_words[lane])
                                | arg_words[lane];
                        }
                    }
                    unit_exit_mask |= flow.blocks[target].unit_entry_mask;
                }
                let block_base = block_index * word_count;
                let use_words = dense_uses[block_index];
                let kill_words = dense_kills[block_index];
                let mut diff = 0u64;
                for lane in 0..word_count {
                    let new_word = (exit_words[lane] & !kill_words[lane]) | use_words[lane];
                    let entry_slot = &mut virtual_entry_bits[block_base + lane];
                    diff |= *entry_slot ^ new_word;
                    *entry_slot = new_word;
                }
                let unit_entry_mask =
                    (unit_exit_mask & !transfer.unit_kills_mask) | transfer.unit_uses_mask;
                let state = &mut flow.blocks[block_index];
                let entry_changed = diff != 0 || state.unit_entry_mask != unit_entry_mask;
                state.unit_entry_mask = unit_entry_mask;
                state.unit_exit_mask = unit_exit_mask;
                if entry_changed {
                    let p_start = transfer.pred_start as usize;
                    let p_end = transfer.pred_end as usize;
                    for &pred_raw in &pred_entries[p_start..p_end] {
                        let pred = pred_raw as usize;
                        if !transfers[pred].pending {
                            transfers[pred].pending = true;
                            work_ring[work_tail & ring_mask] = pred_raw;
                            work_tail += 1;
                        }
                    }
                }
            }
            for (block_index, state) in flow.blocks.iter_mut().enumerate() {
                let block_base = block_index * word_count;
                let mut new_lo = word_count;
                let mut new_hi = 0usize;
                for lane in 0..word_count {
                    if virtual_entry_bits[block_base + lane] != 0 {
                        if new_lo == word_count {
                            new_lo = lane;
                        }
                        new_hi = lane + 1;
                    }
                }
                state.entry_lo = new_lo as u32;
                state.entry_hi = new_hi as u32;
            }
        } else {
            while work_head != work_tail {
                let block_raw = work_ring[work_head & ring_mask];
                work_head += 1;
                let block_index = block_raw as usize;
                let transfer = transfers[block_index];
                transfers[block_index].pending = false;
                let mut schedule_predecessors = |entry_changed: bool| {
                    if entry_changed {
                        let p_start = transfer.pred_start as usize;
                        let p_end = transfer.pred_end as usize;
                        for &pred_raw in &pred_entries[p_start..p_end] {
                            let pred = pred_raw as usize;
                            if !transfers[pred].pending {
                                transfers[pred].pending = true;
                                work_ring[work_tail & ring_mask] = pred_raw;
                                work_tail += 1;
                            }
                        }
                    }
                };
                let e_start = flow.blocks[block_index].edge_start as usize;
                let e_end = flow.blocks[block_index].edge_end as usize;
                if include_virtual {
                    let mut unit_exit_mask = RegisterMask::EMPTY;
                    let use_lo = transfer.use_lo as usize;
                    let use_hi = transfer.use_hi as usize;
                    let old_lo = flow.blocks[block_index].entry_lo as usize;
                    let old_hi = flow.blocks[block_index].entry_hi as usize;
                    let mut diff = 0u64;
                    let single_plain_target = if e_end == e_start + 1 {
                        let edge = flow.edges[e_start];
                        let target = edge.target as usize;
                        if edge.sub_start == edge.sub_end && target != block_index {
                            Some(target)
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    if e_start == e_end {
                        let low = use_lo.min(old_lo);
                        let high = use_hi.max(old_hi);
                        if low < high {
                            let b_base = block_index * word_count;
                            let entry_slice = &mut virtual_entry_bits[b_base..b_base + word_count];
                            let uses = block_virtual_slices[block_index].0;
                            let mut use_cursor = 0usize;
                            while use_cursor < uses.len() && (uses[use_cursor].0 as usize) < low {
                                use_cursor += 1;
                            }
                            let mut new_lo = word_count;
                            let mut new_hi = 0usize;
                            for (offset, entry_slot) in
                                entry_slice[low..high].iter_mut().enumerate()
                            {
                                let word_index = low + offset;
                                let entry_w = if use_cursor < uses.len()
                                    && uses[use_cursor].0 as usize == word_index
                                {
                                    let mask = uses[use_cursor].1;
                                    use_cursor += 1;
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
                            flow.blocks[block_index].entry_lo = new_lo as u32;
                            flow.blocks[block_index].entry_hi = new_hi as u32;
                        }
                    } else if let Some(target) = single_plain_target {
                        if can_use_unit_masks {
                            unit_exit_mask = flow.blocks[target].unit_entry_mask;
                        }
                        let t_lo = flow.blocks[target].entry_lo as usize;
                        let t_hi = flow.blocks[target].entry_hi as usize;
                        let low = t_lo.min(use_lo).min(old_lo);
                        let high = t_hi.max(use_hi).max(old_hi);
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
                            let (virtual_uses_words, virtual_kills_words) =
                                block_virtual_slices[block_index];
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
                            flow.blocks[block_index].entry_lo = new_lo;
                            flow.blocks[block_index].entry_hi = new_hi;
                        }
                    } else {
                        let mut exit_lo = word_count;
                        let mut exit_hi = 0usize;
                        for edge in &flow.edges[e_start..e_end] {
                            let target = edge.target as usize;
                            let sub_start = edge.sub_start as usize;
                            let sub_end = edge.sub_end as usize;
                            let t_lo = flow.blocks[target].entry_lo as usize;
                            let t_hi = flow.blocks[target].entry_hi as usize;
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
                                    for ((destination, &source), &param_w) in next_exit_bits
                                        [t_lo..t_hi]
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
                        let low = exit_lo.min(use_lo).min(old_lo);
                        let high = exit_hi.max(use_hi).max(old_hi);
                        if low < high {
                            let b_base = block_index * word_count;
                            let entry_slice = &mut virtual_entry_bits[b_base..b_base + word_count];
                            let (virtual_uses_words, virtual_kills_words) =
                                block_virtual_slices[block_index];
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
                            flow.blocks[block_index].entry_lo = new_lo;
                            flow.blocks[block_index].entry_hi = new_hi;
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
                            .update_block(
                                block_index,
                                flow.edges[e_start..e_end].iter().map(|edge| edge.target),
                            );
                        virtual_changed || unit_changed
                    };
                    schedule_predecessors(entry_changed);
                } else if can_use_unit_masks {
                    let mut unit_exit_mask = RegisterMask::EMPTY;
                    for edge in &flow.edges[e_start..e_end] {
                        unit_exit_mask |= flow.blocks[edge.target as usize].unit_entry_mask;
                    }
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
                        .update_block(
                            block_index,
                            flow.edges[e_start..e_end].iter().map(|edge| edge.target),
                        );
                    schedule_predecessors(entry_changed);
                }
            }
        }
        if include_virtual && total_edges > 0 {
            if regs_identity {
                let full_words = decl_register_count / 64;
                let tail_bits = decl_register_count & 63;
                let tail_mask = if tail_bits == 0 {
                    0u64
                } else {
                    (1u64 << tail_bits) - 1
                };
                for (block_index, transfer) in transfers.iter().enumerate() {
                    if transfer.pred_start == transfer.pred_end {
                        continue;
                    }
                    let low = flow.blocks[block_index].entry_lo as usize;
                    let high = flow.blocks[block_index].entry_hi as usize;
                    if high > full_words {
                        let b_base = block_index * word_count;
                        let start_word = low.max(full_words);
                        for word_index in start_word..high {
                            let valid_word = if word_index == full_words {
                                tail_mask
                            } else {
                                0u64
                            };
                            if (virtual_entry_bits[b_base + word_index] & !valid_word) != 0 {
                                return Err(mismatch());
                            }
                        }
                    }
                }
            } else if !flow.valid_register_bits.is_empty() {
                for (block_index, transfer) in transfers.iter().enumerate() {
                    if transfer.pred_start == transfer.pred_end {
                        continue;
                    }
                    let low = flow.blocks[block_index].entry_lo as usize;
                    let high = flow.blocks[block_index].entry_hi as usize;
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
        }
        flow.virtual_pool.clear();
        flow.unit_pool.clear();
        if include_virtual && !materialize_virtual && can_use_unit_masks {
            return Ok(());
        }
        for block_index in 0..num_blocks {
            let e_start = flow.blocks[block_index].edge_start as usize;
            let e_end = flow.blocks[block_index].edge_end as usize;
            if include_virtual && materialize_virtual {
                let low = flow.blocks[block_index].entry_lo as usize;
                let high = flow.blocks[block_index].entry_hi as usize;
                let v_entry_start = flow.virtual_pool.len() as u32;
                if low < high {
                    let b_base = block_index * word_count;
                    push_bits_vregs_range(
                        &virtual_entry_bits[b_base + low..b_base + high],
                        low,
                        &mut flow.virtual_pool,
                    );
                }
                let v_entry_end = flow.virtual_pool.len() as u32;
                let v_exit_start = v_entry_end;
                if e_end == e_start + 1
                    && flow.edges[e_start].sub_start == flow.edges[e_start].sub_end
                {
                    let target = flow.edges[e_start].target as usize;
                    let t_lo = flow.blocks[target].entry_lo as usize;
                    let t_hi = flow.blocks[target].entry_hi as usize;
                    if t_lo < t_hi {
                        let t_base = target * word_count;
                        push_bits_vregs_range(
                            &virtual_entry_bits[t_base + t_lo..t_base + t_hi],
                            t_lo,
                            &mut flow.virtual_pool,
                        );
                    }
                } else if e_start < e_end {
                    let mut exit_lo = word_count;
                    let mut exit_hi = 0usize;
                    for edge in &flow.edges[e_start..e_end] {
                        let target = edge.target as usize;
                        let sub_start = edge.sub_start as usize;
                        let sub_end = edge.sub_end as usize;
                        let t_lo = flow.blocks[target].entry_lo as usize;
                        let t_hi = flow.blocks[target].entry_hi as usize;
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
                        push_bits_vregs_range(
                            &next_exit_bits[exit_lo..exit_hi],
                            exit_lo,
                            &mut flow.virtual_pool,
                        );
                        next_exit_bits[exit_lo..exit_hi].fill(0);
                    }
                }
                let v_exit_end = flow.virtual_pool.len() as u32;
                let state = &mut flow.blocks[block_index];
                state.virtual_entry_start = v_entry_start;
                state.virtual_entry_end = v_entry_end;
                state.virtual_exit_start = v_exit_start;
                state.virtual_exit_end = v_exit_end;
            }
            if can_use_unit_masks {
                // Compact virtual-flow mode (`include_virtual && !materialize_virtual`) reads
                // `unit_entry_mask` and `unit_exit_mask` directly without materializing slices.
                if materialize_virtual || !include_virtual {
                    let entry_mask = flow.blocks[block_index].unit_entry_mask;
                    let exit_mask = flow.blocks[block_index].unit_exit_mask;
                    let u_entry_start = flow.unit_pool.len() as u32;
                    push_mask_units(entry_mask, &mut flow.unit_pool);
                    let u_entry_end = flow.unit_pool.len() as u32;
                    let u_exit_start = u_entry_end;
                    push_mask_units(exit_mask, &mut flow.unit_pool);
                    let u_exit_end = flow.unit_pool.len() as u32;
                    let state = &mut flow.blocks[block_index];
                    state.unit_entry_start = u_entry_start;
                    state.unit_entry_end = u_entry_end;
                    state.unit_exit_start = u_exit_start;
                    state.unit_exit_end = u_exit_end;
                }
            } else if let Some(units) = fallback_units.as_mut() {
                let u_entry_start = flow.unit_pool.len() as u32;
                units.push_entry_into(block_index, &mut flow.unit_pool);
                let u_entry_end = flow.unit_pool.len() as u32;
                let u_exit_start = u_entry_end;
                units.push_exit_into(
                    flow.edges[e_start..e_end].iter().map(|edge| edge.target),
                    &mut flow.unit_pool,
                );
                let u_exit_end = flow.unit_pool.len() as u32;
                let state = &mut flow.blocks[block_index];
                state.unit_entry_start = u_entry_start;
                state.unit_entry_end = u_entry_end;
                state.unit_exit_start = u_exit_start;
                state.unit_exit_end = u_exit_end;
            }
        }
        if include_virtual && materialize_virtual {
            for (block_index, state) in flow.blocks.iter_mut().enumerate() {
                let low = state.entry_lo as usize;
                let high = state.entry_hi as usize;
                if low < high {
                    let base = block_index * word_count;
                    virtual_entry_bits[base + low..base + high].fill(0);
                }
                state.entry_lo = word_count as u32;
                state.entry_hi = 0;
            }
        }
        Ok(())
    }

    #[inline]
    pub(crate) fn word_count(&self) -> usize {
        self.word_count
    }

    #[inline]
    pub(crate) fn has_edge_subs(&self) -> bool {
        !self.edge_subs.is_empty()
    }

    #[inline]
    pub(crate) fn is_compact_virtual(&self) -> bool {
        self.compact_virtual
    }

    #[inline]
    pub(crate) fn compact_virtual_entry_slice(&self, block_index: usize) -> (usize, &[u64]) {
        let block = &self.blocks[block_index];
        let low = block.entry_lo as usize;
        let high = block.entry_hi as usize;
        if low < high {
            let base = block_index * self.word_count;
            (low, &self.virtual_entry_bits[base + low..base + high])
        } else {
            (0, &[])
        }
    }

    #[inline]
    pub(crate) fn block_virtual_entry(&self, block_index: usize) -> &[VirtualRegisterId] {
        let block = self.blocks[block_index];
        &self.virtual_pool[block.virtual_entry_start as usize..block.virtual_entry_end as usize]
    }

    #[inline]
    pub(crate) fn block_virtual_exit(&self, block_index: usize) -> &[VirtualRegisterId] {
        let block = self.blocks[block_index];
        &self.virtual_pool[block.virtual_exit_start as usize..block.virtual_exit_end as usize]
    }

    #[inline]
    pub(crate) fn block_unit_entry(&self, block_index: usize) -> &[RegisterUnitId] {
        let block = self.blocks[block_index];
        &self.unit_pool[block.unit_entry_start as usize..block.unit_entry_end as usize]
    }

    #[inline]
    pub(crate) fn block_unit_exit(&self, block_index: usize) -> &[RegisterUnitId] {
        let block = self.blocks[block_index];
        &self.unit_pool[block.unit_exit_start as usize..block.unit_exit_end as usize]
    }

    #[inline]
    pub(crate) fn virtual_entry_contains(
        &self,
        block_index: usize,
        register: VirtualRegisterId,
    ) -> bool {
        let block = &self.blocks[block_index];
        if self.compact_virtual {
            let low = block.entry_lo as usize;
            let high = block.entry_hi as usize;
            let word_index = (register.0 as usize) >> 6;
            if word_index < low || word_index >= high {
                return false;
            }
            let base = block_index * self.word_count;
            (self.virtual_entry_bits[base + word_index] & (1u64 << (register.0 & 63))) != 0
        } else {
            self.block_virtual_entry(block_index)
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
        let block = &self.blocks[block_index];
        if self.compact_virtual {
            let low = block.entry_lo as usize;
            let high = block.entry_hi as usize;
            if low < high {
                let base = block_index * self.word_count;
                for (offset, &word) in self.virtual_entry_bits[base + low..base + high]
                    .iter()
                    .enumerate()
                {
                    let mut bits = word;
                    let base_register = (low + offset) << 6;
                    while bits != 0 {
                        let bit = bits.trailing_zeros() as usize;
                        bits &= bits - 1;
                        visit(VirtualRegisterId((base_register + bit) as u32));
                    }
                }
            }
        } else {
            for &reg in self.block_virtual_entry(block_index) {
                visit(reg);
            }
        }
    }

    pub(crate) fn for_each_virtual_exit(
        &self,
        block_index: usize,
        scratch_exit: &mut [u64],
        scratch_parameter: &mut [u64],
        mut visit: impl FnMut(VirtualRegisterId),
    ) {
        let block = &self.blocks[block_index];
        if !self.compact_virtual {
            for &reg in self.block_virtual_exit(block_index) {
                visit(reg);
            }
            return;
        }
        let e_start = block.edge_start as usize;
        let e_end = block.edge_end as usize;
        if e_start == e_end {
            return;
        }
        if e_end == e_start + 1 && self.edges[e_start].sub_start == self.edges[e_start].sub_end {
            self.for_each_virtual_entry(self.edges[e_start].target as usize, visit);
            return;
        }
        let word_count = self.word_count;
        let mut exit_lo = word_count;
        let mut exit_hi = 0usize;
        for edge in &self.edges[e_start..e_end] {
            let target = edge.target as usize;
            let sub_start = edge.sub_start as usize;
            let sub_end = edge.sub_end as usize;
            let t_lo = self.blocks[target].entry_lo as usize;
            let t_hi = self.blocks[target].entry_hi as usize;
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
                        bit_set(scratch_parameter, parameter.0);
                    }
                    for ((destination, &source), &param_w) in scratch_exit[t_lo..t_hi]
                        .iter_mut()
                        .zip(&target_entry[t_lo..t_hi])
                        .zip(&scratch_parameter[t_lo..t_hi])
                    {
                        *destination |= source & !param_w;
                    }
                    exit_lo = exit_lo.min(t_lo);
                    exit_hi = exit_hi.max(t_hi);
                    for &(parameter, _) in subs {
                        scratch_parameter[parameter.0 as usize / 64] = 0;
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
                let base_register = (exit_lo + offset) << 6;
                while bits != 0 {
                    let bit = bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    visit(VirtualRegisterId((base_register + bit) as u32));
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
        let edge = self.edges[self.blocks[block_index].edge_start as usize + ordinal];
        (
            edge.target as usize,
            &self.edge_subs[edge.sub_start as usize..edge.sub_end as usize],
        )
    }

    #[inline]
    pub(super) fn is_valid_register(&self, destination: VirtualRegisterId) -> bool {
        if let Some(count) = self.valid_identity_count {
            destination.0 < count
        } else {
            bit_test(&self.valid_register_bits, destination.0)
        }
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
                changed |= units.update_block(b, targets[b].iter().copied());
            }
            if !changed {
                break;
            }
        }
        let entry_of = |units: &FallbackUnitBitsets, block: usize| {
            let mut out = Vec::new();
            units.push_entry_into(block, &mut out);
            out
        };
        let exit_of = |units: &mut FallbackUnitBitsets, block: usize| {
            let mut out = Vec::new();
            units.push_exit_into(targets[block].iter().copied(), &mut out);
            out
        };
        // Block 3 uses umax and flows to 1 (which uses u130, kills umax) -> entry[3] = {u130, umax}.
        assert_eq!(entry_of(&units, 3), vec![u130, umax]);
        assert_eq!(exit_of(&mut units, 3), vec![u130]);
        // Block 1 kills umax, uses u130, exit={u130, umax} -> entry[1] = {u130}.
        assert_eq!(entry_of(&units, 1), vec![u130]);
        assert_eq!(exit_of(&mut units, 1), vec![u130, umax]);
        // Block 2 kills u500, uses u500, exit={u130, umax} -> entry[2] = {u130, u500, umax}.
        assert_eq!(entry_of(&units, 2), vec![u130, u500, umax]);
        // Block 0 uses u0, exit = entry[1] U entry[2] = {u130, u500, umax} -> entry[0] = {u0, u130, u500, umax}.
        assert_eq!(entry_of(&units, 0), vec![u0, u130, u500, umax]);
        assert_eq!(exit_of(&mut units, 0), vec![u130, u500, umax]);
    }

    #[test]
    fn sparse_compact_liveness_matches_materialized_across_loop_and_edge_transfers() {
        use super::{FlowScratch, FunctionFlow, VirtualRegisterId};
        use operation_operands::values::ValueBinding;
        use register_model::{RegisterClassId, RegisterConstraintKey, RegisterOperandAccess};
        use selected_instructions::{
            SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunction,
            SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
            SelectedInstructionKind, SelectedInstructionProvenance, SelectedOperand,
            SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator, SelectedValueBinding,
            SelectedValueTransport, VirtualRegister, VirtualRegisterOrigin,
        };
        use semantic_vocabulary::{BlockId, EdgeId, MachineId, ScalarType, ValueId};
        use std::sync::Arc;

        let class = RegisterClassId(0);
        let u64_type = ScalarType::boolean_storage_type(64).unwrap();
        let make_op = |operand, reg, access| SelectedOperand {
            operand,
            virtual_register: VirtualRegisterId(reg),
            access,
            class,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let make_inst = |id, kind, operands| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: RegisterConstraintKey::instruction(0),
            operands,
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let make_binding = |arg, param| SelectedValueBinding {
            semantic: ValueBinding {
                parameter: ValueId::new(2).unwrap(),
                argument: ValueId::new(1).unwrap(),
                scalar_type: u64_type,
            },
            transport: SelectedValueTransport::Registers {
                argument: VirtualRegisterId(arg),
                parameter: VirtualRegisterId(param),
            },
        };
        let make_succ = |target, bindings| SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: EdgeId::new(1),
            block: SelectedBlockId(target),
            source_target: BlockId::new(target as u64 + 1).unwrap(),
            bindings,
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        };

        // Include registers spanning multiple 64-bit words (0..=135) across a
        // 5-block diamond + backedge loop with edge-transfer substitutions:
        //   B0 (entry) -> B1 (header, param v70 = v0)
        //   B1 (uses v70, v130) -> [B2 (plain), B3 (plain)]
        //   B2 (defines v71 = v70 + v130) -> B4 (param v72 = v71)
        //   B3 (defines v131 = v70) -> B4 (param v72 = v131)
        //   B4 (uses v72, defines v73) -> [B1 (backedge param v70 = v73), return]
        let mut virtual_registers = Vec::new();
        for reg in [0u32, 70, 71, 72, 73, 130, 131] {
            virtual_registers.push(VirtualRegister {
                id: VirtualRegisterId(reg),
                scalar_type: u64_type,
                class,
                origin: if reg == 0 || reg == 130 {
                    VirtualRegisterOrigin::EntryParameter {
                        source_value: ValueId::new(reg as u64 + 1).unwrap(),
                        parameter_index: 0,
                    }
                } else if reg == 70 {
                    VirtualRegisterOrigin::BlockParameter {
                        block: SelectedBlockId(1),
                        source_value: ValueId::new(70).unwrap(),
                        parameter_index: 0,
                    }
                } else if reg == 72 {
                    VirtualRegisterOrigin::BlockParameter {
                        block: SelectedBlockId(4),
                        source_value: ValueId::new(72).unwrap(),
                        parameter_index: 0,
                    }
                } else {
                    VirtualRegisterOrigin::InstructionResult {
                        instruction: SelectedInstructionId(reg),
                        source_value: ValueId::new(reg as u64 + 1).unwrap(),
                    }
                },
                definition_site: None,
                entry_fixed_view: None,
            });
        }

        let blocks = vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![],
                terminator: SelectedTerminator::Jump {
                    instruction: make_inst(0, SelectedInstructionKind::Jump, Default::default()),
                    successor: make_succ(1, vec![make_binding(0, 70)]),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: vec![],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: make_inst(
                        1,
                        SelectedInstructionKind::ConditionalBranchNonZero,
                        vec![make_op(0, 70, RegisterOperandAccess::Use)].into(),
                    ),
                    when_nonzero: make_succ(2, vec![]),
                    when_zero: make_succ(3, vec![]),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                instructions: vec![make_inst(
                    2,
                    SelectedInstructionKind::WrappingAddI64,
                    vec![
                        make_op(0, 70, RegisterOperandAccess::Use),
                        make_op(1, 130, RegisterOperandAccess::Use),
                        make_op(2, 71, RegisterOperandAccess::Def),
                    ]
                    .into(),
                )],
                terminator: SelectedTerminator::Jump {
                    instruction: make_inst(3, SelectedInstructionKind::Jump, Default::default()),
                    successor: make_succ(4, vec![make_binding(71, 72)]),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(3),
                origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                instructions: vec![make_inst(
                    4,
                    SelectedInstructionKind::CopyI64,
                    vec![
                        make_op(0, 70, RegisterOperandAccess::Use),
                        make_op(1, 131, RegisterOperandAccess::Def),
                    ]
                    .into(),
                )],
                terminator: SelectedTerminator::Jump {
                    instruction: make_inst(5, SelectedInstructionKind::Jump, Default::default()),
                    successor: make_succ(4, vec![make_binding(131, 72)]),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(4),
                origin: SelectedBlockOrigin::Source(BlockId::new(5).unwrap()),
                instructions: vec![make_inst(
                    6,
                    SelectedInstructionKind::CopyI64,
                    vec![
                        make_op(0, 72, RegisterOperandAccess::Use),
                        make_op(1, 73, RegisterOperandAccess::Def),
                    ]
                    .into(),
                )],
                terminator: SelectedTerminator::ConditionalBranch {
                    instruction: make_inst(
                        7,
                        SelectedInstructionKind::ConditionalBranchNonZero,
                        vec![make_op(0, 73, RegisterOperandAccess::Use)].into(),
                    ),
                    when_nonzero: make_succ(1, vec![make_binding(73, 70)]),
                    when_zero: make_succ(5, vec![]),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(5),
                origin: SelectedBlockOrigin::Source(BlockId::new(6).unwrap()),
                instructions: vec![],
                terminator: SelectedTerminator::Return {
                    psi_return_edge: EdgeId::new(1).unwrap(),
                    instruction: make_inst(
                        8,
                        SelectedInstructionKind::ReturnScalar,
                        vec![make_op(0, 73, RegisterOperandAccess::Use)].into(),
                    ),
                },
            },
        ];
        let function = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                structural_block_parameters: vec![],
                local_storage_slots: vec![],
                outgoing_arguments: vec![],
                calls: vec![],
                normalized_foreign_calls: vec![],
                memory_accesses: vec![],
                boundary_settlements: vec![],
                virtual_registers,
            }),
            entry_block: SelectedBlockId(0),
            blocks: blocks.into(),
        };

        let full = FunctionFlow::compute(0, &function).unwrap();
        let mut scratch = FlowScratch::default();
        // Run twice across recycling + clear() to verify zero stale bit leaks.
        for _ in 0..2 {
            let mut compact = scratch.take_flow();
            FunctionFlow::compute_compact_into(&mut compact, 0, &function, None, &mut scratch)
                .unwrap();
            let mut scratch_exit = vec![0u64; compact.word_count()];
            let mut scratch_param = vec![0u64; compact.word_count()];
            for block_index in 0..function.blocks.len() {
                let mut compact_entry = Vec::new();
                compact.for_each_virtual_entry(block_index, |reg| compact_entry.push(reg));
                assert_eq!(
                    compact_entry.as_slice(),
                    full.block_virtual_entry(block_index)
                );
                for &reg in full.block_virtual_entry(block_index) {
                    assert!(compact.virtual_entry_contains(block_index, reg));
                }
                let mut compact_exit = Vec::new();
                compact.for_each_virtual_exit(
                    block_index,
                    &mut scratch_exit,
                    &mut scratch_param,
                    |reg| compact_exit.push(reg),
                );
                assert_eq!(
                    compact_exit.as_slice(),
                    full.block_virtual_exit(block_index)
                );
            }
            assert!(scratch_exit.iter().all(|&word| word == 0));
            assert!(scratch_param.iter().all(|&word| word == 0));
            scratch.recycle_flow(compact);
            scratch.clear();
        }
        // Entry block 0 must require v0 and v130 live-in across the loop.
        assert_eq!(
            full.block_virtual_entry(0),
            &[VirtualRegisterId(0), VirtualRegisterId(130)]
        );
    }

    #[test]
    fn compact_word1_and_word4_match_full_across_word_boundaries() {
        use super::{FlowScratch, FunctionFlow};
        use operation_operands::values::ValueBinding;
        use register_model::{RegisterClassId, RegisterConstraintKey, RegisterOperandAccess};
        use selected_instructions::{
            SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedFunction,
            SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
            SelectedInstructionKind, SelectedInstructionProvenance, SelectedOperand,
            SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator, SelectedValueBinding,
            SelectedValueTransport, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
        };
        use semantic_vocabulary::{BlockId, EdgeId, MachineId, ScalarType, ValueId};
        use std::sync::Arc;

        let class = RegisterClassId(0);
        let u64_type = ScalarType::boolean_storage_type(64).unwrap();
        let make_op = |operand: u16, reg: u32, access| SelectedOperand {
            operand,
            virtual_register: VirtualRegisterId(reg),
            access,
            class,
            fixed_view: None,
            tied_to: None,
            early_clobber: false,
        };
        let make_inst = |id, kind, operands| SelectedInstruction {
            id: SelectedInstructionId(id),
            kind,
            constraint: RegisterConstraintKey::instruction(0),
            operands,
            implicit_uses: Default::default(),
            implicit_defs: Default::default(),
            clobbers: Default::default(),
            provenance: SelectedInstructionProvenance::default(),
        };
        let make_binding = |arg, param| SelectedValueBinding {
            semantic: ValueBinding {
                parameter: ValueId::new(2).unwrap(),
                argument: ValueId::new(1).unwrap(),
                scalar_type: u64_type,
            },
            transport: SelectedValueTransport::Registers {
                argument: VirtualRegisterId(arg),
                parameter: VirtualRegisterId(param),
            },
        };
        let make_succ = |target, bindings| SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: EdgeId::new(1),
            block: SelectedBlockId(target),
            source_target: BlockId::new(target as u64 + 1).unwrap(),
            bindings,
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        };

        for vreg_count in [1u32, 63, 64, 65, 128, 255, 256, 257] {
            let last = vreg_count - 1;
            let virtual_registers: Vec<_> = (0..vreg_count)
                .map(|id| VirtualRegister {
                    id: VirtualRegisterId(id),
                    scalar_type: u64_type,
                    class,
                    origin: if id == last && last > 0 {
                        VirtualRegisterOrigin::BlockParameter {
                            block: SelectedBlockId(1),
                            source_value: ValueId::new(id as u64 + 1).unwrap(),
                            parameter_index: 0,
                        }
                    } else {
                        VirtualRegisterOrigin::EntryParameter {
                            source_value: ValueId::new(id as u64 + 1).unwrap(),
                            parameter_index: id as usize,
                        }
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                })
                .collect();
            let bindings = if last > 0 {
                vec![make_binding(0, last)]
            } else {
                vec![]
            };
            let blocks = vec![
                SelectedBlock {
                    id: SelectedBlockId(0),
                    origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                    instructions: vec![],
                    terminator: SelectedTerminator::Jump {
                        instruction: make_inst(
                            1,
                            SelectedInstructionKind::Jump,
                            Default::default(),
                        ),
                        successor: make_succ(1, bindings.clone()),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(1),
                    origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                    instructions: vec![],
                    terminator: SelectedTerminator::ConditionalBranch {
                        instruction: make_inst(
                            2,
                            SelectedInstructionKind::ConditionalBranchNonZero,
                            vec![make_op(0, last, RegisterOperandAccess::Use)].into(),
                        ),
                        when_nonzero: make_succ(1, bindings),
                        when_zero: make_succ(2, vec![]),
                    },
                },
                SelectedBlock {
                    id: SelectedBlockId(2),
                    origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                    instructions: vec![],
                    terminator: SelectedTerminator::Return {
                        psi_return_edge: EdgeId::new(1).unwrap(),
                        instruction: make_inst(
                            3,
                            SelectedInstructionKind::ReturnScalar,
                            vec![make_op(0, last, RegisterOperandAccess::Use)].into(),
                        ),
                    },
                },
            ];
            let function = SelectedFunction {
                contracts: Arc::new(SelectedFunctionContracts {
                    payloads: Default::default(),
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: Default::default(),
                    structural: None,
                    structural_block_parameters: vec![],
                    local_storage_slots: vec![],
                    outgoing_arguments: vec![],
                    calls: vec![],
                    normalized_foreign_calls: vec![],
                    memory_accesses: vec![],
                    boundary_settlements: vec![],
                    virtual_registers,
                }),
                entry_block: SelectedBlockId(0),
                blocks: blocks.into(),
            };
            let full = FunctionFlow::compute(0, &function).unwrap();
            let mut scratch = FlowScratch::default();
            let mut compact = scratch.take_flow();
            FunctionFlow::compute_compact_into(&mut compact, 0, &function, None, &mut scratch)
                .unwrap();
            let mut scratch_exit = vec![0u64; compact.word_count()];
            let mut scratch_param = vec![0u64; compact.word_count()];
            for block_index in 0..function.blocks.len() {
                let mut compact_entry = Vec::new();
                compact.for_each_virtual_entry(block_index, |reg| compact_entry.push(reg));
                assert_eq!(
                    compact_entry.as_slice(),
                    full.block_virtual_entry(block_index)
                );
                let mut compact_exit = Vec::new();
                compact.for_each_virtual_exit(
                    block_index,
                    &mut scratch_exit,
                    &mut scratch_param,
                    |reg| compact_exit.push(reg),
                );
                assert_eq!(
                    compact_exit.as_slice(),
                    full.block_virtual_exit(block_index)
                );
            }
            scratch.recycle_flow(compact);
        }
    }
}
