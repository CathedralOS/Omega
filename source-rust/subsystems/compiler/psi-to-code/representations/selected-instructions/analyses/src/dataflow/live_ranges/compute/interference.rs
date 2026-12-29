// Computes pairwise virtual-register `VirtualInterferences` from per-block live-range fragments using full-block bitsets and augmented interval trees.

use super::{
    BlockPointDomain, LiveRangeFragment, LiveRangePoint, RegisterOperandAccess, SelectedBlockId,
    VirtualFixedConstraint, VirtualFixedConstraintSite, VirtualInterference, VirtualInterferences,
    VirtualLiveRange, VirtualOccurrence,
};
use selected_instructions::{
    EdgeRegisterTransfer, SelectedCasePayloadTransport, SelectedFunction, SelectedInstructionKind,
    SelectedValueTransport, VirtualRegisterId, terminator_successors,
};

#[derive(Clone, Copy)]
struct Interval {
    start: u32,   // Inclusive fragment start point within its block.
    end: u32,     // Exclusive fragment end point (`start < end`).
    row: u32,     // Index into `rows: &[VirtualLiveRange]`.
    max_end: u32, // Subtree maximum `end` filled by `prepare` for implicit binary-tree pruning.
}

const _: () = assert!(std::mem::size_of::<Interval>() == 16);

fn prepare(intervals: &mut [Interval]) -> u32 {
    if intervals.is_empty() {
        return 0;
    }
    let middle = intervals.len() / 2;
    let (left, rest) = intervals.split_at_mut(middle);
    let (node, right) = rest.split_first_mut().expect("nonempty interval slice");
    node.max_end = node.end.max(prepare(left)).max(prepare(right));
    node.max_end
}

#[inline]
fn append_overlaps(
    intervals: &[Interval],
    frag_start: u32,
    frag_end: u32,
    lower_row: usize,
    lower_register: selected_instructions::VirtualRegisterId,
    rows: &[VirtualLiveRange],
    seen: &mut [u32],
    stack: &mut [(u32, u32); 32],
    pairs: &mut VirtualInterferences,
) {
    if intervals.is_empty() {
        return;
    }
    let lower_row_u32 = lower_row as u32;
    let mut sp = 1usize;
    stack[0] = (0, intervals.len() as u32);
    while sp > 0 {
        sp -= 1;
        let (low, high) = stack[sp];
        let low = low as usize;
        let high = high as usize;
        let middle = low + (high - low) / 2;
        let node = &intervals[middle];
        if node.max_end <= frag_start {
            continue;
        }
        if node.start < frag_end {
            if middle + 1 < high {
                stack[sp] = ((middle + 1) as u32, high as u32);
                sp += 1;
            }
            let higher_row = node.row as usize;
            if lower_row < higher_row && frag_start < node.end && seen[higher_row] != lower_row_u32
            {
                seen[higher_row] = lower_row_u32;
                pairs.push(VirtualInterference {
                    lower: lower_register,
                    higher: rows[higher_row].virtual_register,
                });
            }
        }
        if low < middle {
            stack[sp] = (low as u32, middle as u32);
            sp += 1;
        }
    }
}

#[inline]
fn append_overlaps_to_bits(
    intervals: &[Interval],
    frag_start: u32,
    frag_end: u32,
    lower_row: usize,
    stack: &mut [(u32, u32); 32],
    interf_bits: &mut [u64],
    dirty_hi: &mut usize,
) {
    if intervals.is_empty() {
        return;
    }
    let mut sp = 1usize;
    stack[0] = (0, intervals.len() as u32);
    while sp > 0 {
        sp -= 1;
        let (low, high) = stack[sp];
        let low = low as usize;
        let high = high as usize;
        let middle = low + (high - low) / 2;
        let node = &intervals[middle];
        if node.max_end <= frag_start {
            continue;
        }
        if node.start < frag_end {
            if middle + 1 < high {
                stack[sp] = ((middle + 1) as u32, high as u32);
                sp += 1;
            }
            let higher_row = node.row as usize;
            if lower_row < higher_row && frag_start < node.end {
                let word_index = higher_row >> 6;
                interf_bits[word_index] |= 1u64 << (higher_row & 63);
                if word_index + 1 > *dirty_hi {
                    *dirty_hi = word_index + 1;
                }
            }
        }
        if low < middle {
            stack[sp] = (low as u32, middle as u32);
            sp += 1;
        }
    }
}

#[cfg(test)]
pub(super) fn interference(
    rows: &[VirtualLiveRange],
    virtual_fragments: &[LiveRangeFragment],
) -> VirtualInterferences {
    InterferenceScratch::default().compute(rows, virtual_fragments, &[])
}

#[derive(Clone, Copy, Default)]
struct BlockInterferenceSlot {
    bound_start: u32,
    bound_end: u32,
    full_lo: u32,
    full_hi: u32,
    full_offset: u32,
    partial_bits_lo: u32,
    partial_bits_hi: u32,
    partial_bits_offset: u32,
    partial_start: u32,
    partial_end: u32,
}

#[derive(Clone, Copy)]
struct CopyRowState {
    parent: u32,
    root: u32,
    param_start: u32,
    param_end: u32,
    is_copy_source: bool,
}

/// Caller-owned reusable buffers for `InterferenceScratch::compute` and
/// `InterferenceScratch::filter_copy_equivalent`.
#[derive(Default)]
pub(super) struct InterferenceScratch {
    blocks: Vec<BlockInterferenceSlot>,
    full_bits: Vec<u64>,
    partial_bits: Vec<u64>,
    intervals: Vec<Interval>,
    interf_bits: Vec<u64>,
    row_highers: Vec<VirtualRegisterId>,
    /// Reused as `seen` in interference fallback and `reg_to_row` in copy filtering.
    row_scratch: Vec<u32>,
    copy_rows: Vec<CopyRowState>,
    param_write_pairs: Vec<(u32, LiveRangePoint)>,
}
impl InterferenceScratch {
    pub(crate) fn buffer_bytes(&self) -> usize {
        self.blocks.capacity() * size_of::<BlockInterferenceSlot>()
            + self.full_bits.capacity() * size_of::<u64>()
            + self.partial_bits.capacity() * size_of::<u64>()
            + self.intervals.capacity() * size_of::<Interval>()
            + self.interf_bits.capacity() * size_of::<u64>()
            + self.row_highers.capacity() * size_of::<VirtualRegisterId>()
            + self.row_scratch.capacity() * size_of::<u32>()
            + self.copy_rows.capacity() * size_of::<CopyRowState>()
            + self.param_write_pairs.capacity() * size_of::<(u32, LiveRangePoint)>()
    }
}

/// Borrowed live-range and CFG slices used by `InterferenceScratch::filter_copy_equivalent`.
pub(super) struct CopyEquivalenceInputs<'a> {
    pub(super) selected: &'a SelectedFunction,
    pub(super) virtual_rows: &'a [VirtualLiveRange],
    pub(super) virtual_occurrences: &'a [VirtualOccurrence],
    pub(super) virtual_fixed_constraints: &'a [VirtualFixedConstraint],
    pub(super) virtual_fragments: &'a [LiveRangeFragment],
    pub(super) block_domains: &'a [BlockPointDomain],
    pub(super) edge_transfers: &'a [EdgeRegisterTransfer],
}

impl InterferenceScratch {
    pub(super) fn compute(
        &mut self,
        rows: &[VirtualLiveRange],
        virtual_fragments: &[LiveRangeFragment],
        block_domains: &[BlockPointDomain],
    ) -> VirtualInterferences {
        let scratch = self;
        if rows.len() <= 1 {
            return VirtualInterferences::new();
        }
        let rows_sorted = rows
            .windows(2)
            .all(|pair| pair[0].virtual_register < pair[1].virtual_register);

        // Derive `max_block_id` directly from `block_domains` (O(B)) instead of
        // scanning every fragment (O(F)) before the full/partial classification pass.
        let mut max_block_id = 0usize;
        let domain_max_block_id = if !block_domains.is_empty() {
            let mut max_id = 0usize;
            for domain in block_domains {
                let bid = domain.block.0 as usize;
                if bid > max_id {
                    max_id = bid;
                }
            }
            Some(max_id)
        } else {
            None
        };

        // Fast path when block IDs are dense (< 65536) and block domains are known: partition each
        // block's fragments into full-block live ranges (OR'd via word-parallel bitsets) and partial
        // fragments (linear-scanned up to `LINEAR_SCAN_LIMIT` or queried via an interval tree).
        if let Some(d_max) = domain_max_block_id
            && d_max < 65536
        {
            max_block_id = d_max;
            let num_slots = max_block_id + 1;
            let word_count = rows.len().div_ceil(64);
            let default_slot = BlockInterferenceSlot {
                bound_start: u32::MAX,
                bound_end: 0,
                full_lo: word_count as u32,
                full_hi: 0,
                full_offset: 0,
                partial_bits_lo: word_count as u32,
                partial_bits_hi: 0,
                partial_bits_offset: 0,
                partial_start: 0,
                partial_end: 0,
            };
            scratch.blocks.clear();
            scratch.blocks.resize(num_slots, default_slot);
            let blocks = &mut scratch.blocks;
            for domain in block_domains {
                let bid = domain.block.0 as usize;
                if bid < num_slots {
                    blocks[bid].bound_start = domain.start.0;
                    blocks[bid].bound_end = domain.end.0;
                }
            }

            let mut total_partials = 0usize;
            let mut any_interval = false;
            for (row, range) in rows.iter().enumerate() {
                let word_index = (row >> 6) as u32;
                for fragment in &virtual_fragments[range.fragments.as_range()] {
                    if fragment.start < fragment.end {
                        any_interval = true;
                        let bid = fragment.block.0 as usize;
                        let slot = &mut blocks[bid];
                        if slot.bound_start < slot.bound_end
                            && fragment.start.0 <= slot.bound_start
                            && fragment.end.0 >= slot.bound_end
                        {
                            if word_index < slot.full_lo {
                                slot.full_lo = word_index;
                            }
                            if word_index + 1 > slot.full_hi {
                                slot.full_hi = word_index + 1;
                            }
                        } else {
                            if word_index < slot.partial_bits_lo {
                                slot.partial_bits_lo = word_index;
                            }
                            if word_index + 1 > slot.partial_bits_hi {
                                slot.partial_bits_hi = word_index + 1;
                            }
                            slot.partial_end += 1;
                            total_partials += 1;
                        }
                    }
                }
            }
            if !any_interval {
                return VirtualInterferences::new();
            }

            let mut total_full_words = 0usize;
            let mut total_partial_words = 0usize;
            for slot in blocks.iter() {
                if slot.full_lo < slot.full_hi {
                    total_full_words += (slot.full_hi - slot.full_lo) as usize;
                }
                if slot.partial_bits_lo < slot.partial_bits_hi {
                    total_partial_words += (slot.partial_bits_hi - slot.partial_bits_lo) as usize;
                }
            }

            const MAX_FULL_BITSET_WORDS: usize = 8_000_000;
            if total_full_words.saturating_add(total_partial_words) <= MAX_FULL_BITSET_WORDS {
                let mut full_offset = 0u32;
                let mut partial_bits_offset = 0u32;
                let mut partial_offset = 0u32;
                for slot in blocks.iter_mut() {
                    let fw = slot.full_hi.saturating_sub(slot.full_lo);
                    slot.full_offset = full_offset;
                    full_offset += fw;
                    let pw = slot.partial_bits_hi.saturating_sub(slot.partial_bits_lo);
                    slot.partial_bits_offset = partial_bits_offset;
                    partial_bits_offset += pw;
                    let pc = slot.partial_end;
                    slot.partial_start = partial_offset;
                    slot.partial_end = partial_offset;
                    partial_offset += pc;
                }

                scratch.full_bits.clear();
                scratch.full_bits.resize(total_full_words, 0u64);
                let full_bits = &mut scratch.full_bits;
                scratch.partial_bits.clear();
                scratch.partial_bits.resize(total_partial_words, 0u64);
                let partial_bits = &mut scratch.partial_bits;
                // Each active interval is overwritten by the scatter below.
                scratch.intervals.resize(
                    total_partials,
                    Interval {
                        start: 0,
                        end: 0,
                        row: 0,
                        max_end: 0,
                    },
                );
                let partial_intervals = &mut scratch.intervals;

                for (row, range) in rows.iter().enumerate() {
                    let row_u32 = row as u32;
                    let word_index = (row >> 6) as u32;
                    let bit = 1u64 << (row & 63);
                    for fragment in &virtual_fragments[range.fragments.as_range()] {
                        if fragment.start < fragment.end {
                            let bid = fragment.block.0 as usize;
                            let slot = &mut blocks[bid];
                            if slot.bound_start < slot.bound_end
                                && fragment.start.0 <= slot.bound_start
                                && fragment.end.0 >= slot.bound_end
                            {
                                let bit_index = slot.full_offset as usize
                                    + (word_index - slot.full_lo) as usize;
                                full_bits[bit_index] |= bit;
                            } else {
                                let partial_bit_index = slot.partial_bits_offset as usize
                                    + (word_index - slot.partial_bits_lo) as usize;
                                partial_bits[partial_bit_index] |= bit;
                                let write_position = slot.partial_end as usize;
                                partial_intervals[write_position] = Interval {
                                    start: fragment.start.0,
                                    end: fragment.end.0,
                                    row: row_u32,
                                    max_end: 0,
                                };
                                slot.partial_end = (write_position + 1) as u32;
                            }
                        }
                    }
                }

                const LINEAR_SCAN_LIMIT: usize = 32;
                for slot in blocks.iter() {
                    let low = slot.partial_start as usize;
                    let high = slot.partial_end as usize;
                    let len = high - low;
                    if len > 1 {
                        let slice = &mut partial_intervals[low..high];
                        if !slice.is_sorted_by_key(|node| (node.start, node.row)) {
                            slice.sort_unstable_by_key(|node| (node.start, node.row));
                        }
                        if len > LINEAR_SCAN_LIMIT {
                            prepare(slice);
                        }
                    }
                }

                let mut pairs = VirtualInterferences::new();
                scratch.interf_bits.clear();
                scratch.interf_bits.resize(word_count, 0u64);
                let interf_bits = &mut scratch.interf_bits;
                scratch.row_highers.clear();
                let row_highers = &mut scratch.row_highers;
                let mut stack = [(0u32, 0u32); 32];

                for (row, range) in rows.iter().enumerate() {
                    if range.fragments.is_empty() {
                        continue;
                    }
                    let start_word = row >> 6;
                    let mut dirty_hi = start_word;
                    for fragment in &virtual_fragments[range.fragments.as_range()] {
                        if fragment.start >= fragment.end {
                            continue;
                        }
                        let slot = blocks[fragment.block.0 as usize];
                        let f_lo = slot.full_lo as usize;
                        let f_hi = slot.full_hi as usize;
                        let w_lo = f_lo.max(start_word);
                        if w_lo < f_hi {
                            let base = slot.full_offset as usize + (w_lo - f_lo);
                            let source = &full_bits[base..base + (f_hi - w_lo)];
                            let destination = &mut interf_bits[w_lo..f_hi];
                            for (dest_word, &src_word) in destination.iter_mut().zip(source) {
                                *dest_word |= src_word;
                            }
                            if f_hi > dirty_hi {
                                dirty_hi = f_hi;
                            }
                        }
                        let p_lo = slot.partial_start as usize;
                        let p_hi = slot.partial_end as usize;
                        if p_lo < p_hi {
                            let is_full = slot.bound_start < slot.bound_end
                                && fragment.start.0 <= slot.bound_start
                                && fragment.end.0 >= slot.bound_end;
                            let p_slice = &partial_intervals[p_lo..p_hi];
                            if is_full {
                                let pb_lo = slot.partial_bits_lo as usize;
                                let pb_hi = slot.partial_bits_hi as usize;
                                let w_lo = pb_lo.max(start_word);
                                if w_lo < pb_hi {
                                    let base = slot.partial_bits_offset as usize + (w_lo - pb_lo);
                                    let source = &partial_bits[base..base + (pb_hi - w_lo)];
                                    let destination = &mut interf_bits[w_lo..pb_hi];
                                    for (dest_word, &src_word) in destination.iter_mut().zip(source)
                                    {
                                        *dest_word |= src_word;
                                    }
                                    if pb_hi > dirty_hi {
                                        dirty_hi = pb_hi;
                                    }
                                }
                            } else if p_slice.len() <= LINEAR_SCAN_LIMIT {
                                let frag_start = fragment.start.0;
                                let frag_end = fragment.end.0;
                                for partial in p_slice {
                                    if partial.start >= frag_end {
                                        break;
                                    }
                                    let higher_row = partial.row as usize;
                                    if higher_row > row && frag_start < partial.end {
                                        let word_index = higher_row >> 6;
                                        interf_bits[word_index] |= 1u64 << (higher_row & 63);
                                        if word_index + 1 > dirty_hi {
                                            dirty_hi = word_index + 1;
                                        }
                                    }
                                }
                            } else {
                                append_overlaps_to_bits(
                                    p_slice,
                                    fragment.start.0,
                                    fragment.end.0,
                                    row,
                                    &mut stack,
                                    interf_bits,
                                    &mut dirty_hi,
                                );
                            }
                        }
                    }
                    if dirty_hi > start_word {
                        let bit_in_word = row & 63;
                        if bit_in_word == 63 {
                            interf_bits[start_word] = 0;
                        } else {
                            interf_bits[start_word] &= !0u64 << (bit_in_word + 1);
                        }
                        row_highers.clear();
                        for (offset, word) in
                            interf_bits[start_word..dirty_hi].iter_mut().enumerate()
                        {
                            let mut bits = *word;
                            if bits == 0 {
                                continue;
                            }
                            *word = 0;
                            let base_row = (start_word + offset) << 6;
                            while bits != 0 {
                                let bit_index = bits.trailing_zeros() as usize;
                                bits &= bits - 1;
                                row_highers.push(rows[base_row + bit_index].virtual_register);
                            }
                        }
                        if !row_highers.is_empty() {
                            if !rows_sorted && row_highers.len() > 1 && !row_highers.is_sorted() {
                                row_highers.sort_unstable();
                            }
                            pairs.extend_lower_run_from_slice(range.virtual_register, row_highers);
                        }
                    }
                }

                if !rows_sorted {
                    pairs.sort_unstable_and_dedup();
                }
                return pairs;
            }
        }

        if domain_max_block_id.is_none() {
            let mut any_interval = false;
            for range in rows {
                for fragment in &virtual_fragments[range.fragments.as_range()] {
                    if fragment.start < fragment.end {
                        any_interval = true;
                        let bid = fragment.block.0 as usize;
                        if bid > max_block_id {
                            max_block_id = bid;
                        }
                    }
                }
            }
            if !any_interval {
                return VirtualInterferences::new();
            }
        }

        let mut pairs = VirtualInterferences::new();
        scratch.row_scratch.clear();
        scratch.row_scratch.resize(rows.len(), u32::MAX);
        let seen = &mut scratch.row_scratch;
        let mut stack = [(0u32, 0u32); 32];

        if max_block_id < 65536 {
            let num_slots = max_block_id + 1;
            scratch.blocks.clear();
            scratch
                .blocks
                .resize(num_slots, BlockInterferenceSlot::default());
            let blocks = &mut scratch.blocks;
            for range in rows {
                for fragment in &virtual_fragments[range.fragments.as_range()] {
                    if fragment.start < fragment.end {
                        blocks[fragment.block.0 as usize].partial_end += 1;
                    }
                }
            }
            let mut offset = 0u32;
            for slot in blocks.iter_mut() {
                let count = slot.partial_end;
                slot.partial_start = offset;
                slot.partial_end = offset;
                offset += count;
            }
            let total_intervals = offset as usize;
            scratch.intervals.resize(
                total_intervals,
                Interval {
                    start: 0,
                    end: 0,
                    row: 0,
                    max_end: 0,
                },
            );
            let intervals = &mut scratch.intervals;
            for (row, range) in rows.iter().enumerate() {
                let row_u32 = row as u32;
                for fragment in &virtual_fragments[range.fragments.as_range()] {
                    if fragment.start < fragment.end {
                        let slot = &mut blocks[fragment.block.0 as usize];
                        let write_position = slot.partial_end as usize;
                        intervals[write_position] = Interval {
                            start: fragment.start.0,
                            end: fragment.end.0,
                            row: row_u32,
                            max_end: 0,
                        };
                        slot.partial_end = (write_position + 1) as u32;
                    }
                }
            }
            for slot in blocks.iter() {
                let low = slot.partial_start as usize;
                let high = slot.partial_end as usize;
                if low < high {
                    let slice = &mut intervals[low..high];
                    if slice.len() > 1 && !slice.is_sorted_by_key(|node| (node.start, node.row)) {
                        slice.sort_unstable_by_key(|node| (node.start, node.row));
                    }
                    prepare(slice);
                }
            }
            for (row, range) in rows.iter().enumerate() {
                let first_pair = pairs.len();
                let lower_register = range.virtual_register;
                for fragment in &virtual_fragments[range.fragments.as_range()] {
                    if fragment.start < fragment.end {
                        let slot = blocks[fragment.block.0 as usize];
                        let low = slot.partial_start as usize;
                        let high = slot.partial_end as usize;
                        append_overlaps(
                            &intervals[low..high],
                            fragment.start.0,
                            fragment.end.0,
                            row,
                            lower_register,
                            rows,
                            seen,
                            &mut stack,
                            &mut pairs,
                        );
                    }
                }
                pairs.sort_lower_tail(first_pair);
            }
        } else {
            let mut tagged = Vec::new();
            for (row, range) in rows.iter().enumerate() {
                for fragment in &virtual_fragments[range.fragments.as_range()] {
                    if fragment.start < fragment.end {
                        tagged.push((
                            fragment.block,
                            Interval {
                                start: fragment.start.0,
                                end: fragment.end.0,
                                row: row as u32,
                                max_end: 0,
                            },
                        ));
                    }
                }
            }
            if tagged.len() > 1
                && !tagged.is_sorted_by_key(|&(block, node)| (block, node.start, node.row))
            {
                tagged.sort_unstable_by_key(|&(block, node)| (block, node.start, node.row));
            }
            let mut intervals = Vec::with_capacity(tagged.len());
            let mut block_ranges: Vec<(SelectedBlockId, usize, usize)> = Vec::new();
            let mut cursor = 0usize;
            while cursor < tagged.len() {
                let block = tagged[cursor].0;
                let start = intervals.len();
                while cursor < tagged.len() && tagged[cursor].0 == block {
                    intervals.push(tagged[cursor].1);
                    cursor += 1;
                }
                let end = intervals.len();
                prepare(&mut intervals[start..end]);
                block_ranges.push((block, start, end));
            }
            for (row, range) in rows.iter().enumerate() {
                let first_pair = pairs.len();
                let lower_register = range.virtual_register;
                for fragment in &virtual_fragments[range.fragments.as_range()] {
                    if fragment.start < fragment.end {
                        let range_position = block_ranges
                            .binary_search_by_key(&fragment.block, |&(entry_block, _, _)| {
                                entry_block
                            })
                            .expect("fragment block indexed in block_ranges");
                        let (_, start, end) = block_ranges[range_position];
                        append_overlaps(
                            &intervals[start..end],
                            fragment.start.0,
                            fragment.end.0,
                            row,
                            lower_register,
                            rows,
                            seen,
                            &mut stack,
                            &mut pairs,
                        );
                    }
                }
                pairs.sort_lower_tail(first_pair);
            }
        }
        if !rows_sorted {
            pairs.sort_unstable_and_dedup();
        }
        pairs
    }
}

#[inline]
fn is_pure_same_class_copy(kind: SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::CopyI64
            | SelectedInstructionKind::CopyFloat64
            | SelectedInstructionKind::PackedCopy128Reg
            | SelectedInstructionKind::PackedCopy256Reg
            | SelectedInstructionKind::PackedCopy512Reg
    )
}

#[inline]
fn register_live_at(fragments: &[LiveRangeFragment], point: LiveRangePoint) -> bool {
    if fragments.len() <= 8 {
        return fragments
            .iter()
            .any(|fragment| fragment.start <= point && point < fragment.end);
    }
    let position = fragments.partition_point(|fragment| fragment.start <= point);
    position > 0 && point < fragments[position - 1].end
}

impl InterferenceScratch {
    /// Filters out false interference edges between value-equivalent pure copies.
    ///
    /// Interval-overlap interference marks `dst = Copy(src)` as conflicting with
    /// `src` whenever `src` remains live after the copy (for example, base-pointer
    /// copies feeding `[base + offset]` loads/stores). When `dst` is defined solely
    /// by a pure same-class register copy from `src` and `src` is never written
    /// while `dst` is live, both registers hold the exact same value throughout
    /// their overlap and may safely share one physical register.
    pub(super) fn filter_copy_equivalent(
        &mut self,
        mut interference: VirtualInterferences,
        inputs: CopyEquivalenceInputs<'_>,
    ) -> VirtualInterferences {
        let scratch = self;
        let CopyEquivalenceInputs {
            selected,
            virtual_rows,
            virtual_occurrences,
            virtual_fixed_constraints,
            virtual_fragments,
            block_domains,
            edge_transfers,
        } = inputs;
        const NO_ROW: u32 = u32::MAX;
        const MULTI_COPY: u32 = u32::MAX - 1;
        let row_count = virtual_rows.len();
        if interference.is_empty() || row_count <= 1 {
            return interference;
        }

        let mut rows_identity = true;
        let mut max_reg_id = 0usize;
        for (row_index, range) in virtual_rows.iter().enumerate() {
            let reg_id = range.virtual_register.0 as usize;
            if reg_id != row_index {
                rows_identity = false;
            }
            if reg_id > max_reg_id {
                max_reg_id = reg_id;
            }
        }
        scratch.row_scratch.clear();
        if !rows_identity {
            scratch.row_scratch.resize(max_reg_id + 1, NO_ROW);
            for (row_index, range) in virtual_rows.iter().enumerate() {
                let slot = &mut scratch.row_scratch[range.virtual_register.0 as usize];
                if *slot == NO_ROW {
                    *slot = row_index as u32;
                }
            }
        }
        let register_to_row = &scratch.row_scratch;
        let lookup_row = |register: VirtualRegisterId| -> Option<usize> {
            let reg_id = register.0 as usize;
            if rows_identity {
                (reg_id < row_count).then_some(reg_id)
            } else {
                register_to_row
                    .get(reg_id)
                    .copied()
                    .filter(|&row| row != NO_ROW)
                    .map(|row| row as usize)
            }
        };

        // Collect candidate pure same-class copies first so eligibility checks and
        // parameter-write collection only touch registers that actually participate
        // in a copy chain.
        scratch.copy_rows.clear();
        scratch.copy_rows.resize(
            row_count,
            CopyRowState {
                parent: NO_ROW,
                root: 0,
                param_start: 0,
                param_end: 0,
                is_copy_source: false,
            },
        );
        let copy_rows = &mut scratch.copy_rows;
        let mut candidate_copy_count = 0usize;
        for (block_index, block) in selected.blocks.iter().enumerate() {
            if let Some((affinities, false)) = selected.blocks.block_copy_affinities(block_index)
                && affinities.is_empty()
            {
                continue;
            }
            let mut process_copy = |instruction: &selected_instructions::SelectedInstruction| {
                if !is_pure_same_class_copy(instruction.kind) {
                    return;
                }
                let [source_op, dest_op] = instruction.operands.as_slice() else {
                    return;
                };
                if source_op.access != RegisterOperandAccess::Use
                    || dest_op.access != RegisterOperandAccess::Def
                    || source_op.early_clobber
                    || dest_op.early_clobber
                    || source_op.virtual_register == dest_op.virtual_register
                {
                    return;
                }
                let (Some(source_row), Some(dest_row)) = (
                    lookup_row(source_op.virtual_register),
                    lookup_row(dest_op.virtual_register),
                ) else {
                    return;
                };
                if virtual_rows[source_row].class != virtual_rows[dest_row].class {
                    return;
                }
                let existing_parent = copy_rows[dest_row].parent;
                if existing_parent == NO_ROW {
                    copy_rows[dest_row].parent = source_row as u32;
                    candidate_copy_count += 1;
                } else if existing_parent != MULTI_COPY {
                    copy_rows[dest_row].parent = MULTI_COPY;
                    candidate_copy_count -= 1;
                }
            };
            if let Some(copy_indices) = selected.blocks.block_pure_copy_indices(block_index) {
                for &instruction_index in copy_indices {
                    process_copy(&block.instructions[instruction_index as usize]);
                }
            } else {
                for instruction in &block.instructions {
                    process_copy(instruction);
                }
            }
        }
        if candidate_copy_count == 0 {
            return interference;
        }

        let max_block_id = block_domains
            .iter()
            .map(|domain| domain.block.0 as usize)
            .max()
            .unwrap_or(0);
        scratch.blocks.clear();
        scratch.blocks.resize(
            max_block_id + 1,
            BlockInterferenceSlot {
                bound_start: u32::MAX,
                ..BlockInterferenceSlot::default()
            },
        );
        let blocks = &mut scratch.blocks;
        for domain in block_domains {
            blocks[domain.block.0 as usize].bound_start = domain.start.0;
        }
        let block_start_of = |block: SelectedBlockId| -> Option<LiveRangePoint> {
            blocks
                .get(block.0 as usize)
                .map(|slot| slot.bound_start)
                .filter(|&point| point != u32::MAX)
                .map(LiveRangePoint)
        };
        let entry_block_start = block_start_of(selected.entry_block);

        for (row_index, row_state) in copy_rows.iter_mut().enumerate() {
            if row_state.parent >= MULTI_COPY {
                continue;
            }
            let range = &virtual_rows[row_index];
            let mut def_count = 0u32;
            let mut has_use_def = false;
            for occurrence in &virtual_occurrences[range.occurrences.as_range()] {
                match occurrence.access {
                    RegisterOperandAccess::Use => {}
                    RegisterOperandAccess::Def => def_count += 1,
                    RegisterOperandAccess::UseDef => has_use_def = true,
                }
            }
            let has_entry_constraint = virtual_fixed_constraints
                [range.fixed_constraints.as_range()]
            .iter()
            .any(|constraint| matches!(constraint.site, VirtualFixedConstraintSite::Entry));
            let live_at_entry = entry_block_start.is_some_and(|entry_start| {
                register_live_at(&virtual_fragments[range.fragments.as_range()], entry_start)
            });
            if def_count != 1 || has_use_def || has_entry_constraint || live_at_entry {
                row_state.parent = NO_ROW;
                candidate_copy_count -= 1;
            }
        }
        if candidate_copy_count == 0 {
            return interference;
        }

        for row_index in 0..row_count {
            let parent = copy_rows[row_index].parent;
            if parent < MULTI_COPY {
                copy_rows[parent as usize].is_copy_source = true;
            }
        }

        scratch.param_write_pairs.clear();
        let parameter_write_pairs = &mut scratch.param_write_pairs;
        let mut record_param_write =
            |parameter: VirtualRegisterId, target_block: SelectedBlockId| {
                if let Some(param_row) = lookup_row(parameter) {
                    if copy_rows[param_row].parent < MULTI_COPY {
                        copy_rows[param_row].parent = NO_ROW;
                        candidate_copy_count -= 1;
                    }
                    if copy_rows[param_row].is_copy_source
                        && let Some(start_point) = block_start_of(target_block)
                    {
                        parameter_write_pairs.push((param_row as u32, start_point));
                    }
                }
            };
        for transfer in edge_transfers {
            record_param_write(transfer.parameter, transfer.target);
        }
        for block in &selected.blocks {
            for successor in terminator_successors(&block.terminator) {
                for binding in &successor.bindings {
                    if let SelectedValueTransport::Registers { parameter, .. } = binding.transport {
                        record_param_write(parameter, successor.block);
                    }
                }
                if let Some(case) = &successor.structural_case {
                    for payload in &case.payloads {
                        if let SelectedCasePayloadTransport::Registers { parameter, .. } =
                            payload.transport
                        {
                            record_param_write(parameter, successor.block);
                        }
                    }
                }
            }
        }
        if candidate_copy_count == 0 {
            return interference;
        }

        if parameter_write_pairs.len() > 1 {
            parameter_write_pairs.sort_unstable();
            parameter_write_pairs.dedup();
        }
        for (pair_index, &(row_id, _)) in parameter_write_pairs.iter().enumerate() {
            let slot = &mut copy_rows[row_id as usize];
            let pos = pair_index as u32;
            if slot.param_start == slot.param_end {
                slot.param_start = pos;
            }
            slot.param_end = pos + 1;
        }

        let source_written_while_dest_live = |copy_rows: &[CopyRowState],
                                              source_row: usize,
                                              dest_row: usize|
         -> bool {
            let dest_fragments = &virtual_fragments[virtual_rows[dest_row].fragments.as_range()];
            if dest_fragments.is_empty() {
                return false;
            }
            for occurrence in &virtual_occurrences[virtual_rows[source_row].occurrences.as_range()]
            {
                if occurrence.access != RegisterOperandAccess::Use
                    && register_live_at(dest_fragments, occurrence.point)
                {
                    return true;
                }
            }
            let source = copy_rows[source_row];
            let start = source.param_start as usize;
            let end = source.param_end as usize;
            for &(_, entry_point) in &parameter_write_pairs[start..end] {
                if register_live_at(dest_fragments, entry_point) {
                    return true;
                }
            }
            false
        };

        let mut any_valid_copy = false;
        for dest_row in 0..row_count {
            let source_row = copy_rows[dest_row].parent;
            if source_row >= MULTI_COPY {
                continue;
            }
            if source_written_while_dest_live(copy_rows, source_row as usize, dest_row) {
                copy_rows[dest_row].parent = NO_ROW;
            } else {
                any_valid_copy = true;
            }
        }
        if !any_valid_copy {
            return interference;
        }

        for (row_index, row_state) in copy_rows.iter_mut().enumerate() {
            row_state.root = row_index as u32;
        }
        for row_index in 0..row_count {
            let direct_parent = copy_rows[row_index].parent;
            if direct_parent >= MULTI_COPY {
                continue;
            }
            let mut root = direct_parent as usize;
            let mut steps = 0usize;
            while steps < row_count {
                let next = copy_rows[root].parent;
                if next >= MULTI_COPY {
                    break;
                }
                let next_row = next as usize;
                if next_row == row_index
                    || virtual_rows[next_row].class != virtual_rows[row_index].class
                    || source_written_while_dest_live(copy_rows, next_row, row_index)
                {
                    break;
                }
                root = next_row;
                steps += 1;
            }
            if root != row_index
                && (steps == 0 || !source_written_while_dest_live(copy_rows, root, row_index))
            {
                copy_rows[row_index].root = root as u32;
            }
        }

        let should_keep = |edge: VirtualInterference| -> bool {
            let (Some(lower_row), Some(higher_row)) =
                (lookup_row(edge.lower), lookup_row(edge.higher))
            else {
                return true;
            };
            if copy_rows[lower_row].root != copy_rows[higher_row].root {
                return true;
            }
            virtual_rows[lower_row].class != virtual_rows[higher_row].class
        };

        interference.retain(should_keep);
        interference
    }
}

#[cfg(test)]
mod tests;
