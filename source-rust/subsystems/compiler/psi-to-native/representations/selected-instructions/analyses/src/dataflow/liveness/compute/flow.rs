use std::collections::{BTreeMap, BTreeSet, VecDeque};

use register_model::RegisterUnitId;
use selected_instructions::{SelectedFunction, SelectedValueTransport, VirtualRegisterId};

use super::{LivenessError, control};

#[derive(Default)]
pub(super) struct BlockFlow {
    pub(super) virtual_entry: Vec<VirtualRegisterId>,
    pub(super) virtual_exit: Vec<VirtualRegisterId>,
    pub(super) unit_entry: Vec<RegisterUnitId>,
    pub(super) unit_exit: Vec<RegisterUnitId>,
    pub(super) unit_entry_mask: u128,
    pub(super) unit_exit_mask: u128,
}

pub(super) struct EdgeFlow {
    pub(super) target: usize,
    pub(super) substitutions: Vec<(VirtualRegisterId, VirtualRegisterId)>,
}

pub(super) struct FunctionFlow {
    pub(super) blocks: Vec<BlockFlow>,
    pub(super) edges: Vec<Vec<EdgeFlow>>,
    pub(super) can_use_unit_masks: bool,
    valid_register_bits: Vec<u64>,
}

#[derive(Default)]
struct BlockTransfer<'a> {
    virtual_uses_bits: &'a [u64],
    virtual_kills_bits: &'a [u64],
    use_lo: usize,
    use_hi: usize,
    unit_uses_mask: u128,
    unit_kills_mask: u128,
    unit_uses: BTreeSet<RegisterUnitId>,
    unit_kills: BTreeSet<RegisterUnitId>,
}

#[inline]
fn bit_test(words: &[u64], id: u32) -> bool {
    let idx = id as usize;
    words
        .get(idx / 64)
        .is_some_and(|&word| (word & (1u64 << (idx % 64))) != 0)
}

#[inline]
fn bit_set(words: &mut [u64], id: u32) {
    let idx = id as usize;
    words[idx / 64] |= 1u64 << (idx % 64);
}

pub(super) fn mask_to_units(mut mask: u128) -> Vec<RegisterUnitId> {
    if mask == 0 {
        return Vec::new();
    }
    let mut out = Vec::with_capacity(mask.count_ones() as usize);
    while mask != 0 {
        let bit = mask.trailing_zeros() as u16;
        mask &= mask - 1;
        out.push(RegisterUnitId(bit));
    }
    out
}

fn bits_to_vregs_range(words: &[u64], start_word: usize) -> Vec<VirtualRegisterId> {
    let mut count = 0usize;
    for &w in words {
        count += w.count_ones() as usize;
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

impl FunctionFlow {
    pub fn compute(
        function_index: usize,
        function: &SelectedFunction,
    ) -> Result<Self, LivenessError> {
        Self::compute_domains(function_index, function, true, None)
    }

    pub(super) fn compute_units_filtered(
        function_index: usize,
        function: &SelectedFunction,
        unit_filter: &[RegisterUnitId],
    ) -> Result<Self, LivenessError> {
        Self::compute_domains(function_index, function, false, Some(unit_filter))
    }

    fn compute_domains(
        function_index: usize,
        function: &SelectedFunction,
        include_virtual: bool,
        unit_filter: Option<&[RegisterUnitId]>,
    ) -> Result<Self, LivenessError> {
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
        let mut dense_ordinals = Vec::new();
        let mut sparse_ordinals = BTreeMap::new();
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
                for (block_index, block) in function.blocks.iter().enumerate() {
                    if sparse_ordinals.insert(block.id, block_index).is_some() {
                        return Err(mismatch());
                    }
                }
            }
        }
        let resolve_block =
            |id: selected_instructions::SelectedBlockId| -> Result<usize, LivenessError> {
                let idx = id.0 as usize;
                if blocks_identity {
                    if idx < function.blocks.len() {
                        Ok(idx)
                    } else {
                        Err(mismatch())
                    }
                } else if !dense_ordinals.is_empty() {
                    dense_ordinals
                        .get(idx)
                        .copied()
                        .filter(|&v| v != u32::MAX)
                        .map(|v| v as usize)
                        .ok_or_else(mismatch)
                } else {
                    sparse_ordinals.get(&id).copied().ok_or_else(mismatch)
                }
            };
        let word_count = if include_virtual {
            let max_decl_words = function
                .virtual_registers
                .last()
                .map_or(0, |last| (last.id.0 as usize / 64) + 1)
                .max(
                    function
                        .virtual_registers
                        .iter()
                        .map(|reg| (reg.id.0 as usize / 64) + 1)
                        .max()
                        .unwrap_or(0),
                );
            max_decl_words
                .max(function.blocks.max_referenced_register_word_count())
                .max(1)
        } else {
            0
        };
        let mut filter_mask = u128::MAX;
        let mut can_use_unit_masks = true;
        if let Some(filter) = unit_filter {
            filter_mask = 0;
            for &u in filter {
                if (u.0 as usize) < 128 {
                    filter_mask |= 1u128 << u.0;
                } else {
                    can_use_unit_masks = false;
                }
            }
        }
        let num_blocks = function.blocks.len();
        let mut pred_counts = vec![0u32; num_blocks];
        let mut total_edges = 0usize;
        let mut edges = Vec::with_capacity(num_blocks);
        let mut transfers = Vec::with_capacity(num_blocks);
        for (block_index, block) in function.blocks.iter().enumerate() {
            let mut block_edges = Vec::new();
            for successor in control::successors(&block.terminator) {
                let target = resolve_block(successor.block)?;
                pred_counts[target] += 1;
                total_edges += 1;
                let substitutions = if include_virtual {
                    let mut subs = successor
                        .bindings
                        .iter()
                        .filter_map(|binding| match binding.transport {
                            SelectedValueTransport::Registers {
                                argument,
                                parameter,
                            } => Some((parameter, argument)),
                            SelectedValueTransport::Unused => None,
                        })
                        .collect::<Vec<_>>();
                    if let Some(case) = &successor.structural_case {
                        subs.extend(case.payloads.iter().filter_map(|payload| {
                            match payload.transport {
                                selected_instructions::SelectedCasePayloadTransport::Registers { argument, parameter } => Some((parameter, argument)),
                                selected_instructions::SelectedCasePayloadTransport::Unused
                                | selected_instructions::SelectedCasePayloadTransport::Unmaterialized { .. } => None,
                            }
                        }));
                    }
                    subs.sort_unstable_by_key(|(parameter, _)| *parameter);
                    subs
                } else {
                    Vec::new()
                };
                block_edges.push(EdgeFlow {
                    target,
                    substitutions,
                });
            }
            edges.push(block_edges);
            let (virtual_uses_bits, virtual_kills_bits) = if include_virtual {
                function
                    .blocks
                    .block_virtual_transfer(block_index)
                    .unwrap_or((&[], &[]))
            } else {
                (&[][..], &[][..])
            };
            let mut use_lo = word_count;
            let mut use_hi = 0usize;
            if include_virtual {
                let scan_len = virtual_uses_bits.len().min(word_count);
                for (w, &word) in virtual_uses_bits[..scan_len].iter().enumerate() {
                    if word != 0 {
                        if use_lo == word_count {
                            use_lo = w;
                        }
                        use_hi = w + 1;
                    }
                }
            }
            let mut transfer = BlockTransfer {
                virtual_uses_bits,
                virtual_kills_bits,
                use_lo,
                use_hi,
                unit_uses_mask: 0,
                unit_kills_mask: 0,
                unit_uses: BTreeSet::new(),
                unit_kills: BTreeSet::new(),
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
        let mut pred_offsets = vec![0u32; num_blocks + 1];
        for i in 0..num_blocks {
            pred_offsets[i + 1] = pred_offsets[i] + pred_counts[i];
        }
        let mut pred_cursors = pred_offsets[..num_blocks].to_vec();
        let mut pred_entries = vec![0u32; total_edges];
        for (block_index, block_edges) in edges.iter().enumerate() {
            for edge in block_edges {
                let pos = pred_cursors[edge.target] as usize;
                pred_entries[pos] = block_index as u32;
                pred_cursors[edge.target] = (pos + 1) as u32;
            }
        }
        if !can_use_unit_masks {
            for (block_index, transfer) in transfers.iter_mut().enumerate() {
                if let Some((upward_unit_uses, unit_kills)) =
                    function.blocks.block_unit_transfer(block_index)
                {
                    if let Some(filter) = unit_filter {
                        for &unit in upward_unit_uses {
                            if filter.contains(&unit) {
                                transfer.unit_uses.insert(unit);
                            }
                        }
                        for &unit in unit_kills {
                            if filter.contains(&unit) {
                                transfer.unit_kills.insert(unit);
                            }
                        }
                    } else {
                        transfer.unit_uses.extend(upward_unit_uses.iter().copied());
                        transfer.unit_kills.extend(unit_kills.iter().copied());
                    }
                }
            }
        }
        let mut valid_register_bits = Vec::new();
        if include_virtual && total_edges > 0 {
            valid_register_bits.resize(word_count, 0);
            let mut duplicate_register_bits = vec![0u64; word_count];
            for register in &function.virtual_registers {
                let id = register.id.0;
                if bit_test(&valid_register_bits, id) {
                    bit_set(&mut duplicate_register_bits, id);
                } else {
                    bit_set(&mut valid_register_bits, id);
                }
            }
            for (valid, &dup) in valid_register_bits.iter_mut().zip(&duplicate_register_bits) {
                *valid &= !dup;
            }
        }
        let mut flow = Self {
            blocks: (0..num_blocks).map(|_| BlockFlow::default()).collect(),
            edges,
            can_use_unit_masks,
            valid_register_bits,
        };
        if !include_virtual
            && ((can_use_unit_masks && transfers.iter().all(|t| t.unit_uses_mask == 0))
                || (!can_use_unit_masks && transfers.iter().all(|t| t.unit_uses.is_empty())))
        {
            return Ok(flow);
        }
        let mut virtual_entry_bits = if include_virtual {
            vec![0u64; num_blocks * word_count]
        } else {
            Vec::new()
        };
        let mut entry_lo = if include_virtual {
            vec![word_count as u32; num_blocks]
        } else {
            Vec::new()
        };
        let mut entry_hi = if include_virtual {
            vec![0u32; num_blocks]
        } else {
            Vec::new()
        };
        let mut next_exit_bits = vec![0u64; word_count];
        let mut scratch_param_bits = vec![0u64; word_count];
        let mut unit_entry_sets = if can_use_unit_masks {
            Vec::new()
        } else {
            vec![BTreeSet::new(); num_blocks]
        };
        let mut unit_exit_sets = if can_use_unit_masks {
            Vec::new()
        } else {
            vec![BTreeSet::new(); num_blocks]
        };
        let mut pending = vec![true; num_blocks];
        let mut work = (0..num_blocks).rev().collect::<VecDeque<_>>();
        while let Some(block_index) = work.pop_front() {
            pending[block_index] = false;
            let mut schedule_predecessors = |entry_changed: bool| {
                if entry_changed {
                    let p_start = pred_offsets[block_index] as usize;
                    let p_end = pred_offsets[block_index + 1] as usize;
                    for &pred in &pred_entries[p_start..p_end] {
                        let pred = pred as usize;
                        if !pending[pred] {
                            pending[pred] = true;
                            work.push_back(pred);
                        }
                    }
                }
            };
            if include_virtual {
                let mut exit_lo = word_count;
                let mut exit_hi = 0usize;
                let mut unit_exit_mask = 0u128;
                let mut unit_exit = BTreeSet::new();
                for edge in &flow.edges[block_index] {
                    let t_lo = entry_lo[edge.target] as usize;
                    let t_hi = entry_hi[edge.target] as usize;
                    if t_lo < t_hi {
                        let t_base = edge.target * word_count;
                        let target_entry = &virtual_entry_bits[t_base..t_base + word_count];
                        if edge.substitutions.is_empty() {
                            for (dst, &src) in next_exit_bits[t_lo..t_hi]
                                .iter_mut()
                                .zip(&target_entry[t_lo..t_hi])
                            {
                                *dst |= src;
                            }
                            exit_lo = exit_lo.min(t_lo);
                            exit_hi = exit_hi.max(t_hi);
                        } else {
                            for &(parameter, _) in &edge.substitutions {
                                bit_set(&mut scratch_param_bits, parameter.0);
                            }
                            for ((dst, &src), &param_w) in next_exit_bits[t_lo..t_hi]
                                .iter_mut()
                                .zip(&target_entry[t_lo..t_hi])
                                .zip(&scratch_param_bits[t_lo..t_hi])
                            {
                                *dst |= src & !param_w;
                            }
                            exit_lo = exit_lo.min(t_lo);
                            exit_hi = exit_hi.max(t_hi);
                            for &(parameter, _) in &edge.substitutions {
                                scratch_param_bits[parameter.0 as usize / 64] = 0;
                            }
                            for &(parameter, argument) in &edge.substitutions {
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
                        unit_exit_mask |= flow.blocks[edge.target].unit_entry_mask;
                    } else {
                        unit_exit.extend(unit_entry_sets[edge.target].iter().copied());
                    }
                }
                let transfer = &transfers[block_index];
                let old_lo = entry_lo[block_index] as usize;
                let old_hi = entry_hi[block_index] as usize;
                let lo = exit_lo.min(transfer.use_lo).min(old_lo);
                let hi = exit_hi.max(transfer.use_hi).max(old_hi);
                let mut diff = 0u64;
                if lo < hi {
                    let b_base = block_index * word_count;
                    let entry_slice = &mut virtual_entry_bits[b_base..b_base + word_count];
                    let kills = transfer.virtual_kills_bits;
                    let uses = transfer.virtual_uses_bits;
                    let kills_len = kills.len();
                    let uses_len = uses.len();
                    let mut new_lo = word_count;
                    let mut new_hi = 0usize;
                    for w in lo..hi {
                        let kill_w = if w < kills_len { kills[w] } else { 0 };
                        let use_w = if w < uses_len { uses[w] } else { 0 };
                        let entry_w = (next_exit_bits[w] & !kill_w) | use_w;
                        let old_w = entry_slice[w];
                        diff |= old_w ^ entry_w;
                        entry_slice[w] = entry_w;
                        if entry_w != 0 {
                            if new_lo == word_count {
                                new_lo = w;
                            }
                            new_hi = w + 1;
                        }
                    }
                    entry_lo[block_index] = new_lo as u32;
                    entry_hi[block_index] = new_hi as u32;
                }
                if exit_lo < exit_hi {
                    next_exit_bits[exit_lo..exit_hi].fill(0);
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
                    let unit_entry: BTreeSet<RegisterUnitId> = unit_exit
                        .difference(&transfer.unit_kills)
                        .copied()
                        .chain(transfer.unit_uses.iter().copied())
                        .collect();
                    let changed = virtual_changed || unit_entry_sets[block_index] != unit_entry;
                    unit_entry_sets[block_index] = unit_entry;
                    unit_exit_sets[block_index] = unit_exit;
                    changed
                };
                schedule_predecessors(entry_changed);
            } else if can_use_unit_masks {
                let mut unit_exit_mask = 0u128;
                for edge in &flow.edges[block_index] {
                    unit_exit_mask |= flow.blocks[edge.target].unit_entry_mask;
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
                let mut unit_exit = BTreeSet::new();
                for edge in &flow.edges[block_index] {
                    unit_exit.extend(unit_entry_sets[edge.target].iter().copied());
                }
                let transfer = &transfers[block_index];
                let unit_entry: BTreeSet<RegisterUnitId> = unit_exit
                    .difference(&transfer.unit_kills)
                    .copied()
                    .chain(transfer.unit_uses.iter().copied())
                    .collect();
                let entry_changed = unit_entry_sets[block_index] != unit_entry;
                unit_entry_sets[block_index] = unit_entry;
                unit_exit_sets[block_index] = unit_exit;
                schedule_predecessors(entry_changed);
            }
        }
        if include_virtual && !flow.valid_register_bits.is_empty() {
            for block_index in 0..num_blocks {
                if pred_offsets[block_index] == pred_offsets[block_index + 1] {
                    continue;
                }
                let lo = entry_lo[block_index] as usize;
                let hi = entry_hi[block_index] as usize;
                if lo < hi {
                    let b_base = block_index * word_count;
                    let entry_slice = &virtual_entry_bits[b_base..b_base + word_count];
                    for (&entry_w, &valid_w) in entry_slice[lo..hi]
                        .iter()
                        .zip(&flow.valid_register_bits[lo..hi])
                    {
                        if (entry_w & !valid_w) != 0 {
                            return Err(mismatch());
                        }
                    }
                }
            }
        }
        for (block_index, state) in flow.blocks.iter_mut().enumerate() {
            if include_virtual {
                let lo = entry_lo[block_index] as usize;
                let hi = entry_hi[block_index] as usize;
                if lo < hi {
                    let b_base = block_index * word_count;
                    state.virtual_entry =
                        bits_to_vregs_range(&virtual_entry_bits[b_base + lo..b_base + hi], lo);
                }
                let mut exit_lo = word_count;
                let mut exit_hi = 0usize;
                for edge in &flow.edges[block_index] {
                    let t_lo = entry_lo[edge.target] as usize;
                    let t_hi = entry_hi[edge.target] as usize;
                    if t_lo < t_hi {
                        let t_base = edge.target * word_count;
                        let target_entry = &virtual_entry_bits[t_base..t_base + word_count];
                        if edge.substitutions.is_empty() {
                            for (dst, &src) in next_exit_bits[t_lo..t_hi]
                                .iter_mut()
                                .zip(&target_entry[t_lo..t_hi])
                            {
                                *dst |= src;
                            }
                            exit_lo = exit_lo.min(t_lo);
                            exit_hi = exit_hi.max(t_hi);
                        } else {
                            for &(parameter, _) in &edge.substitutions {
                                bit_set(&mut scratch_param_bits, parameter.0);
                            }
                            for ((dst, &src), &param_w) in next_exit_bits[t_lo..t_hi]
                                .iter_mut()
                                .zip(&target_entry[t_lo..t_hi])
                                .zip(&scratch_param_bits[t_lo..t_hi])
                            {
                                *dst |= src & !param_w;
                            }
                            exit_lo = exit_lo.min(t_lo);
                            exit_hi = exit_hi.max(t_hi);
                            for &(parameter, _) in &edge.substitutions {
                                scratch_param_bits[parameter.0 as usize / 64] = 0;
                            }
                            for &(parameter, argument) in &edge.substitutions {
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
            if can_use_unit_masks {
                state.unit_entry = mask_to_units(state.unit_entry_mask);
                state.unit_exit = mask_to_units(state.unit_exit_mask);
            } else {
                state.unit_entry = unit_entry_sets[block_index].iter().copied().collect();
                state.unit_exit = unit_exit_sets[block_index].iter().copied().collect();
            }
        }
        Ok(flow)
    }

    #[inline]
    pub(super) fn is_valid_register(&self, destination: VirtualRegisterId) -> bool {
        bit_test(&self.valid_register_bits, destination.0)
    }

    pub(super) fn incoming_argument(
        &self,
        function_index: usize,
        edge: &EdgeFlow,
        destination: VirtualRegisterId,
    ) -> Result<VirtualRegisterId, LivenessError> {
        if !self.is_valid_register(destination) {
            return Err(LivenessError::FunctionMismatch {
                function: function_index,
            });
        }
        Ok(edge
            .substitutions
            .binary_search_by_key(&destination, |(parameter, _)| *parameter)
            .map_or(destination, |binding_index| {
                edge.substitutions[binding_index].1
            }))
    }
}
