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
    lower_reg: selected_instructions::VirtualRegisterId,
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
                    lower: lower_reg,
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
    interference_with_domains(rows, virtual_fragments, &[])
}

/// Caller-owned reusable buffers for `interference_with_domains_scratch` and
/// `filter_copy_equivalent_interference_scratch`.
#[derive(Default)]
pub(super) struct InterferenceScratch {
    block_bounds: Vec<(u32, u32)>,
    full_lo: Vec<u32>,
    full_hi: Vec<u32>,
    partial_counts: Vec<u32>,
    full_offsets: Vec<u32>,
    partial_offsets: Vec<u32>,
    full_bits: Vec<u64>,
    partial_cursors: Vec<u32>,
    partial_intervals: Vec<Interval>,
    interf_bits: Vec<u64>,
    row_highers: Vec<VirtualRegisterId>,
    seen: Vec<u32>,
    counts: Vec<u32>,
    offsets: Vec<u32>,
    cursors: Vec<u32>,
    intervals: Vec<Interval>,
    reg_to_row: Vec<u32>,
    block_starts: Vec<LiveRangePoint>,
    ineligible: Vec<bool>,
    param_write_pairs: Vec<(u32, LiveRangePoint)>,
    copy_parent: Vec<u32>,
    copy_root: Vec<u32>,
    param_write_offsets: Vec<u32>,
    param_write_points: Vec<LiveRangePoint>,
    param_cursors: Vec<u32>,
}

pub(super) fn interference_with_domains(
    rows: &[VirtualLiveRange],
    virtual_fragments: &[LiveRangeFragment],
    block_domains: &[BlockPointDomain],
) -> VirtualInterferences {
    let mut scratch = InterferenceScratch::default();
    interference_with_domains_scratch(rows, virtual_fragments, block_domains, &mut scratch)
}

pub(super) fn interference_with_domains_scratch(
    rows: &[VirtualLiveRange],
    virtual_fragments: &[LiveRangeFragment],
    block_domains: &[BlockPointDomain],
    scratch: &mut InterferenceScratch,
) -> VirtualInterferences {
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
        scratch.block_bounds.clear();
        scratch.block_bounds.resize(num_slots, (u32::MAX, 0u32));
        let block_bounds = &mut scratch.block_bounds;
        for domain in block_domains {
            let bid = domain.block.0 as usize;
            if bid < num_slots {
                block_bounds[bid] = (domain.start.0, domain.end.0);
            }
        }

        scratch.full_lo.clear();
        scratch.full_lo.resize(num_slots, word_count as u32);
        let full_lo = &mut scratch.full_lo;
        scratch.full_hi.clear();
        scratch.full_hi.resize(num_slots, 0u32);
        let full_hi = &mut scratch.full_hi;
        scratch.partial_counts.clear();
        scratch.partial_counts.resize(num_slots, 0u32);
        let partial_counts = &mut scratch.partial_counts;
        let mut total_partials = 0usize;
        let mut any_interval = false;
        for (row, range) in rows.iter().enumerate() {
            let word_index = (row >> 6) as u32;
            for fragment in &virtual_fragments[range.fragments.as_range()] {
                if fragment.start < fragment.end {
                    any_interval = true;
                    let bid = fragment.block.0 as usize;
                    let (b_start, b_end) = block_bounds[bid];
                    if b_start < b_end && fragment.start.0 <= b_start && fragment.end.0 >= b_end {
                        if word_index < full_lo[bid] {
                            full_lo[bid] = word_index;
                        }
                        if word_index + 1 > full_hi[bid] {
                            full_hi[bid] = word_index + 1;
                        }
                    } else {
                        partial_counts[bid] += 1;
                        total_partials += 1;
                    }
                }
            }
        }
        if !any_interval {
            return VirtualInterferences::new();
        }

        let mut total_full_words = 0usize;
        for bid in 0..num_slots {
            if full_lo[bid] < full_hi[bid] {
                total_full_words += (full_hi[bid] - full_lo[bid]) as usize;
            }
        }

        const MAX_FULL_BITSET_WORDS: usize = 8_000_000;
        if total_full_words <= MAX_FULL_BITSET_WORDS {
            scratch.full_offsets.clear();
            scratch.full_offsets.resize(num_slots + 1, 0u32);
            let full_offsets = &mut scratch.full_offsets;
            scratch.partial_offsets.clear();
            scratch.partial_offsets.resize(num_slots + 1, 0u32);
            let partial_offsets = &mut scratch.partial_offsets;
            for bid in 0..num_slots {
                let fw = full_hi[bid].saturating_sub(full_lo[bid]);
                full_offsets[bid + 1] = full_offsets[bid] + fw;
                partial_offsets[bid + 1] = partial_offsets[bid] + partial_counts[bid];
            }

            scratch.full_bits.clear();
            scratch.full_bits.resize(total_full_words, 0u64);
            let full_bits = &mut scratch.full_bits;
            scratch.partial_cursors.clear();
            scratch
                .partial_cursors
                .extend_from_slice(&partial_offsets[..num_slots]);
            let partial_cursors = &mut scratch.partial_cursors;
            scratch.partial_intervals.clear();
            scratch.partial_intervals.resize(
                total_partials,
                Interval {
                    start: 0,
                    end: 0,
                    row: 0,
                    max_end: 0,
                },
            );
            let partial_intervals = &mut scratch.partial_intervals;

            for (row, range) in rows.iter().enumerate() {
                let row_u32 = row as u32;
                let word_index = (row >> 6) as u32;
                let bit = 1u64 << (row & 63);
                for fragment in &virtual_fragments[range.fragments.as_range()] {
                    if fragment.start < fragment.end {
                        let bid = fragment.block.0 as usize;
                        let (b_start, b_end) = block_bounds[bid];
                        if b_start < b_end && fragment.start.0 <= b_start && fragment.end.0 >= b_end
                        {
                            let bit_index =
                                full_offsets[bid] as usize + (word_index - full_lo[bid]) as usize;
                            full_bits[bit_index] |= bit;
                        } else {
                            let write_position = partial_cursors[bid] as usize;
                            partial_intervals[write_position] = Interval {
                                start: fragment.start.0,
                                end: fragment.end.0,
                                row: row_u32,
                                max_end: 0,
                            };
                            partial_cursors[bid] = (write_position + 1) as u32;
                        }
                    }
                }
            }

            const LINEAR_SCAN_LIMIT: usize = 32;
            for bid in 0..num_slots {
                let low = partial_offsets[bid] as usize;
                let high = partial_offsets[bid + 1] as usize;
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
                    let bid = fragment.block.0 as usize;
                    let f_lo = full_lo[bid] as usize;
                    let f_hi = full_hi[bid] as usize;
                    let w_lo = f_lo.max(start_word);
                    if w_lo < f_hi {
                        let base = full_offsets[bid] as usize + (w_lo - f_lo);
                        let source = &full_bits[base..base + (f_hi - w_lo)];
                        let destination = &mut interf_bits[w_lo..f_hi];
                        for (dest_word, &src_word) in destination.iter_mut().zip(source) {
                            *dest_word |= src_word;
                        }
                        if f_hi > dirty_hi {
                            dirty_hi = f_hi;
                        }
                    }
                    let p_lo = partial_offsets[bid] as usize;
                    let p_hi = partial_offsets[bid + 1] as usize;
                    if p_lo < p_hi {
                        let (b_start, b_end) = block_bounds[bid];
                        let is_full = b_start < b_end
                            && fragment.start.0 <= b_start
                            && fragment.end.0 >= b_end;
                        let p_slice = &partial_intervals[p_lo..p_hi];
                        if is_full {
                            for partial in p_slice {
                                let higher_row = partial.row as usize;
                                if higher_row > row {
                                    let word_index = higher_row >> 6;
                                    interf_bits[word_index] |= 1u64 << (higher_row & 63);
                                    if word_index + 1 > dirty_hi {
                                        dirty_hi = word_index + 1;
                                    }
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
                    for (offset, word) in interf_bits[start_word..dirty_hi].iter_mut().enumerate() {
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
    scratch.seen.clear();
    scratch.seen.resize(rows.len(), u32::MAX);
    let seen = &mut scratch.seen;
    let mut stack = [(0u32, 0u32); 32];

    if max_block_id < 65536 {
        let num_slots = max_block_id + 1;
        scratch.counts.clear();
        scratch.counts.resize(num_slots, 0u32);
        let counts = &mut scratch.counts;
        for range in rows {
            for fragment in &virtual_fragments[range.fragments.as_range()] {
                if fragment.start < fragment.end {
                    counts[fragment.block.0 as usize] += 1;
                }
            }
        }
        scratch.offsets.clear();
        scratch.offsets.resize(num_slots + 1, 0u32);
        let offsets = &mut scratch.offsets;
        for slot_index in 0..num_slots {
            offsets[slot_index + 1] = offsets[slot_index] + counts[slot_index];
        }
        scratch.cursors.clear();
        scratch.cursors.extend_from_slice(&offsets[..num_slots]);
        let cursors = &mut scratch.cursors;
        let total_intervals = offsets[num_slots] as usize;
        scratch.intervals.clear();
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
                    let bid = fragment.block.0 as usize;
                    let write_position = cursors[bid] as usize;
                    intervals[write_position] = Interval {
                        start: fragment.start.0,
                        end: fragment.end.0,
                        row: row_u32,
                        max_end: 0,
                    };
                    cursors[bid] = (write_position + 1) as u32;
                }
            }
        }
        for slot_index in 0..num_slots {
            let low = offsets[slot_index] as usize;
            let high = offsets[slot_index + 1] as usize;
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
            let lower_reg = range.virtual_register;
            for fragment in &virtual_fragments[range.fragments.as_range()] {
                if fragment.start < fragment.end {
                    let bid = fragment.block.0 as usize;
                    let low = offsets[bid] as usize;
                    let high = offsets[bid + 1] as usize;
                    append_overlaps(
                        &intervals[low..high],
                        fragment.start.0,
                        fragment.end.0,
                        row,
                        lower_reg,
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
            let lower_reg = range.virtual_register;
            for fragment in &virtual_fragments[range.fragments.as_range()] {
                if fragment.start < fragment.end {
                    let range_position = block_ranges
                        .binary_search_by_key(&fragment.block, |&(entry_block, _, _)| entry_block)
                        .expect("fragment block indexed in block_ranges");
                    let (_, start, end) = block_ranges[range_position];
                    append_overlaps(
                        &intervals[start..end],
                        fragment.start.0,
                        fragment.end.0,
                        row,
                        lower_reg,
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

/// Filters out false interference edges between value-equivalent pure copies.
///
/// Interval-overlap interference marks `dst = Copy(src)` as conflicting with
/// `src` whenever `src` remains live after the copy (for example, base-pointer
/// copies feeding `[base + offset]` loads/stores). When `dst` is defined solely
/// by a pure same-class register copy from `src` and `src` is never written
/// while `dst` is live, both registers hold the exact same value throughout
/// their overlap and may safely share one physical register.
#[allow(clippy::too_many_arguments)]
pub(super) fn filter_copy_equivalent_interference(
    interference: VirtualInterferences,
    selected: &SelectedFunction,
    virtual_rows: &[VirtualLiveRange],
    virtual_occurrences: &[VirtualOccurrence],
    virtual_fixed_constraints: &[VirtualFixedConstraint],
    virtual_fragments: &[LiveRangeFragment],
    block_domains: &[BlockPointDomain],
    edge_transfers: &[EdgeRegisterTransfer],
) -> VirtualInterferences {
    let mut scratch = InterferenceScratch::default();
    filter_copy_equivalent_interference_scratch(
        interference,
        selected,
        virtual_rows,
        virtual_occurrences,
        virtual_fixed_constraints,
        virtual_fragments,
        block_domains,
        edge_transfers,
        &mut scratch,
    )
}

#[allow(clippy::too_many_arguments)]
pub(super) fn filter_copy_equivalent_interference_scratch(
    interference: VirtualInterferences,
    selected: &SelectedFunction,
    virtual_rows: &[VirtualLiveRange],
    virtual_occurrences: &[VirtualOccurrence],
    virtual_fixed_constraints: &[VirtualFixedConstraint],
    virtual_fragments: &[LiveRangeFragment],
    block_domains: &[BlockPointDomain],
    edge_transfers: &[EdgeRegisterTransfer],
    scratch: &mut InterferenceScratch,
) -> VirtualInterferences {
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
    scratch.reg_to_row.clear();
    if !rows_identity {
        scratch.reg_to_row.resize(max_reg_id + 1, NO_ROW);
        for (row_index, range) in virtual_rows.iter().enumerate() {
            let slot = &mut scratch.reg_to_row[range.virtual_register.0 as usize];
            if *slot == NO_ROW {
                *slot = row_index as u32;
            }
        }
    }
    let reg_to_row = &scratch.reg_to_row;
    let lookup_row = |register: VirtualRegisterId| -> Option<usize> {
        let reg_id = register.0 as usize;
        if rows_identity {
            (reg_id < row_count).then_some(reg_id)
        } else {
            reg_to_row
                .get(reg_id)
                .copied()
                .filter(|&row| row != NO_ROW)
                .map(|row| row as usize)
        }
    };

    // Collect candidate pure same-class copies first so eligibility checks and
    // parameter-write collection only touch registers that actually participate
    // in a copy chain.
    scratch.copy_parent.clear();
    scratch.copy_parent.resize(row_count, NO_ROW);
    let copy_parent = &mut scratch.copy_parent;
    let mut candidate_copy_count = 0usize;
    for (block_index, block) in selected.blocks.iter().enumerate() {
        if let Some((affinities, false)) = selected.blocks.block_copy_affinities(block_index)
            && affinities.is_empty()
        {
            continue;
        }
        for instruction in &block.instructions {
            if !is_pure_same_class_copy(instruction.kind) {
                continue;
            }
            let [source_op, dest_op] = instruction.operands.as_slice() else {
                continue;
            };
            if source_op.access != RegisterOperandAccess::Use
                || dest_op.access != RegisterOperandAccess::Def
                || source_op.early_clobber
                || dest_op.early_clobber
                || source_op.virtual_register == dest_op.virtual_register
            {
                continue;
            }
            let (Some(source_row), Some(dest_row)) = (
                lookup_row(source_op.virtual_register),
                lookup_row(dest_op.virtual_register),
            ) else {
                continue;
            };
            if virtual_rows[source_row].class != virtual_rows[dest_row].class {
                continue;
            }
            let existing_parent = copy_parent[dest_row];
            if existing_parent == NO_ROW {
                copy_parent[dest_row] = source_row as u32;
                candidate_copy_count += 1;
            } else if existing_parent != MULTI_COPY {
                copy_parent[dest_row] = MULTI_COPY;
                candidate_copy_count -= 1;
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
    scratch.block_starts.clear();
    scratch
        .block_starts
        .resize(max_block_id + 1, LiveRangePoint(u32::MAX));
    let block_starts = &mut scratch.block_starts;
    for domain in block_domains {
        block_starts[domain.block.0 as usize] = domain.start;
    }
    let block_start_of = |block: SelectedBlockId| -> Option<LiveRangePoint> {
        block_starts
            .get(block.0 as usize)
            .copied()
            .filter(|point| point.0 != u32::MAX)
    };
    let entry_block_start = block_start_of(selected.entry_block);

    for (row_index, parent_slot) in copy_parent.iter_mut().enumerate() {
        if *parent_slot >= MULTI_COPY {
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
        let has_entry_constraint = virtual_fixed_constraints[range.fixed_constraints.as_range()]
            .iter()
            .any(|constraint| matches!(constraint.site, VirtualFixedConstraintSite::Entry));
        let live_at_entry = entry_block_start.is_some_and(|entry_start| {
            register_live_at(&virtual_fragments[range.fragments.as_range()], entry_start)
        });
        if def_count != 1 || has_use_def || has_entry_constraint || live_at_entry {
            *parent_slot = NO_ROW;
            candidate_copy_count -= 1;
        }
    }
    if candidate_copy_count == 0 {
        return interference;
    }

    scratch.ineligible.clear();
    scratch.ineligible.resize(row_count, false);
    let is_copy_source = &mut scratch.ineligible;
    for &parent in copy_parent.iter() {
        if parent < MULTI_COPY {
            is_copy_source[parent as usize] = true;
        }
    }

    scratch.param_write_pairs.clear();
    let param_write_pairs = &mut scratch.param_write_pairs;
    let mut record_param_write = |parameter: VirtualRegisterId, target_block: SelectedBlockId| {
        if let Some(param_row) = lookup_row(parameter) {
            if copy_parent[param_row] < MULTI_COPY {
                copy_parent[param_row] = NO_ROW;
                candidate_copy_count -= 1;
            }
            if is_copy_source[param_row]
                && let Some(start_point) = block_start_of(target_block)
            {
                param_write_pairs.push((param_row as u32, start_point));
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

    if param_write_pairs.len() > 1 {
        param_write_pairs.sort_unstable();
        param_write_pairs.dedup();
    }
    scratch.param_write_offsets.clear();
    scratch.param_write_points.clear();
    let param_write_offsets = &mut scratch.param_write_offsets;
    let param_write_points = &mut scratch.param_write_points;
    if !param_write_pairs.is_empty() {
        param_write_offsets.resize(row_count + 1, 0u32);
        for &(row_id, _) in param_write_pairs.iter() {
            param_write_offsets[row_id as usize + 1] += 1;
        }
        for row_index in 0..row_count {
            param_write_offsets[row_index + 1] += param_write_offsets[row_index];
        }
        param_write_points.resize(param_write_pairs.len(), LiveRangePoint(0));
        scratch.param_cursors.clear();
        scratch
            .param_cursors
            .extend_from_slice(&param_write_offsets[..row_count]);
        let cursors = &mut scratch.param_cursors;
        for &(row_id, point) in param_write_pairs.iter() {
            let slot = cursors[row_id as usize] as usize;
            param_write_points[slot] = point;
            cursors[row_id as usize] += 1;
        }
    }

    let source_written_while_dest_live = |source_row: usize, dest_row: usize| -> bool {
        let dest_fragments = &virtual_fragments[virtual_rows[dest_row].fragments.as_range()];
        if dest_fragments.is_empty() {
            return false;
        }
        for occurrence in &virtual_occurrences[virtual_rows[source_row].occurrences.as_range()] {
            if occurrence.access != RegisterOperandAccess::Use
                && register_live_at(dest_fragments, occurrence.point)
            {
                return true;
            }
        }
        if !param_write_offsets.is_empty() {
            let start = param_write_offsets[source_row] as usize;
            let end = param_write_offsets[source_row + 1] as usize;
            for &entry_point in &param_write_points[start..end] {
                if register_live_at(dest_fragments, entry_point) {
                    return true;
                }
            }
        }
        false
    };

    let mut any_valid_copy = false;
    for (dest_row, parent_slot) in copy_parent.iter_mut().enumerate() {
        let source_row = *parent_slot;
        if source_row >= MULTI_COPY {
            continue;
        }
        if source_written_while_dest_live(source_row as usize, dest_row) {
            *parent_slot = NO_ROW;
        } else {
            any_valid_copy = true;
        }
    }
    if !any_valid_copy {
        return interference;
    }

    scratch.copy_root.clear();
    scratch.copy_root.extend(0..row_count as u32);
    let copy_root = &mut scratch.copy_root;
    for row_index in 0..row_count {
        let direct_parent = copy_parent[row_index];
        if direct_parent >= MULTI_COPY {
            continue;
        }
        let mut root = direct_parent as usize;
        let mut steps = 0usize;
        while steps < row_count {
            let next = copy_parent[root];
            if next >= MULTI_COPY {
                break;
            }
            let next_row = next as usize;
            if next_row == row_index
                || virtual_rows[next_row].class != virtual_rows[row_index].class
                || source_written_while_dest_live(next_row, row_index)
            {
                break;
            }
            root = next_row;
            steps += 1;
        }
        if root != row_index && (steps == 0 || !source_written_while_dest_live(root, row_index)) {
            copy_root[row_index] = root as u32;
        }
    }

    let should_keep = |edge: VirtualInterference| -> bool {
        let (Some(lower_row), Some(higher_row)) = (lookup_row(edge.lower), lookup_row(edge.higher))
        else {
            return true;
        };
        if copy_root[lower_row] != copy_root[higher_row] {
            return true;
        }
        virtual_rows[lower_row].class != virtual_rows[higher_row].class
    };

    let Some(first_removed) = interference.iter().position(|edge| !should_keep(edge)) else {
        return interference;
    };

    let mut filtered = VirtualInterferences::new();
    for (edge_index, edge) in interference.iter().enumerate() {
        if edge_index < first_removed || (edge_index > first_removed && should_keep(edge)) {
            filtered.push(edge);
        }
    }
    filtered
}

#[cfg(test)]
mod tests;
