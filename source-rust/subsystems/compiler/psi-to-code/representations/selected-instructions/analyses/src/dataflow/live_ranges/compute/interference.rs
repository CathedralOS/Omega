// Computes pairwise virtual-register `VirtualInterferences` from per-block live-range fragments using full-block bitsets and augmented interval trees.

#[cfg(test)]
use super::LiveRangeFragment;
use super::{
    BlockPointDomain, SelectedBlockId, VirtualInterference, VirtualInterferences, VirtualLiveRange,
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
        let (lo, hi) = stack[sp];
        let lo = lo as usize;
        let hi = hi as usize;
        let middle = lo + (hi - lo) / 2;
        let node = &intervals[middle];
        if node.max_end <= frag_start {
            continue;
        }
        if node.start < frag_end {
            if middle + 1 < hi {
                stack[sp] = ((middle + 1) as u32, hi as u32);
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
        if lo < middle {
            stack[sp] = (lo as u32, middle as u32);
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
        let (lo, hi) = stack[sp];
        let lo = lo as usize;
        let hi = hi as usize;
        let middle = lo + (hi - lo) / 2;
        let node = &intervals[middle];
        if node.max_end <= frag_start {
            continue;
        }
        if node.start < frag_end {
            if middle + 1 < hi {
                stack[sp] = ((middle + 1) as u32, hi as u32);
                sp += 1;
            }
            let higher_row = node.row as usize;
            if lower_row < higher_row && frag_start < node.end {
                let w = higher_row >> 6;
                interf_bits[w] |= 1u64 << (higher_row & 63);
                if w + 1 > *dirty_hi {
                    *dirty_hi = w + 1;
                }
            }
        }
        if lo < middle {
            stack[sp] = (lo as u32, middle as u32);
            sp += 1;
        }
    }
}

#[cfg(test)]
pub(super) fn interference(rows: &[VirtualLiveRange]) -> VirtualInterferences {
    interference_with_domains(rows, &[])
}

pub(super) fn interference_with_domains(
    rows: &[VirtualLiveRange],
    block_domains: &[BlockPointDomain],
) -> VirtualInterferences {
    if rows.len() <= 1 {
        return VirtualInterferences::new();
    }
    let mut max_block_id = 0usize;
    let mut total_intervals = 0usize;
    for range in rows {
        for fragment in &range.fragments {
            if fragment.start < fragment.end {
                total_intervals += 1;
                let bid = fragment.block.0 as usize;
                if bid > max_block_id {
                    max_block_id = bid;
                }
            }
        }
    }
    if total_intervals == 0 {
        return VirtualInterferences::new();
    }

    let rows_sorted = rows
        .windows(2)
        .all(|pair| pair[0].virtual_register < pair[1].virtual_register);

    // Fast path when block IDs are dense (< 65536) and block domains are known: partition each
    // block's fragments into full-block live ranges (OR'd via word-parallel bitsets) and partial
    // fragments (linear-scanned up to `LINEAR_SCAN_LIMIT` or queried via an interval tree).
    if max_block_id < 65536 && !block_domains.is_empty() {
        let num_slots = max_block_id + 1;
        let word_count = rows.len().div_ceil(64);
        let mut block_bounds = vec![(u32::MAX, 0u32); num_slots];
        for domain in block_domains {
            let bid = domain.block.0 as usize;
            if bid < num_slots {
                block_bounds[bid] = (domain.start.0, domain.end.0);
            }
        }

        let mut full_lo = vec![word_count as u32; num_slots];
        let mut full_hi = vec![0u32; num_slots];
        let mut partial_counts = vec![0u32; num_slots];
        let mut total_partials = 0usize;
        for (row, range) in rows.iter().enumerate() {
            let w = (row >> 6) as u32;
            for fragment in &range.fragments {
                if fragment.start < fragment.end {
                    let bid = fragment.block.0 as usize;
                    let (b_start, b_end) = block_bounds[bid];
                    if b_start < b_end && fragment.start.0 <= b_start && fragment.end.0 >= b_end {
                        if w < full_lo[bid] {
                            full_lo[bid] = w;
                        }
                        if w + 1 > full_hi[bid] {
                            full_hi[bid] = w + 1;
                        }
                    } else {
                        partial_counts[bid] += 1;
                        total_partials += 1;
                    }
                }
            }
        }

        let mut total_full_words = 0usize;
        for bid in 0..num_slots {
            if full_lo[bid] < full_hi[bid] {
                total_full_words += (full_hi[bid] - full_lo[bid]) as usize;
            }
        }

        const MAX_FULL_BITSET_WORDS: usize = 8_000_000;
        if total_full_words <= MAX_FULL_BITSET_WORDS {
            let mut full_offsets = vec![0u32; num_slots + 1];
            let mut partial_offsets = vec![0u32; num_slots + 1];
            for bid in 0..num_slots {
                let fw = full_hi[bid].saturating_sub(full_lo[bid]);
                full_offsets[bid + 1] = full_offsets[bid] + fw;
                partial_offsets[bid + 1] = partial_offsets[bid] + partial_counts[bid];
            }

            let mut full_bits = vec![0u64; total_full_words];
            let mut partial_cursors = partial_offsets[..num_slots].to_vec();
            let mut partial_intervals = vec![
                Interval {
                    start: 0,
                    end: 0,
                    row: 0,
                    max_end: 0,
                };
                total_partials
            ];

            for (row, range) in rows.iter().enumerate() {
                let row_u32 = row as u32;
                let w = (row >> 6) as u32;
                let bit = 1u64 << (row & 63);
                for fragment in &range.fragments {
                    if fragment.start < fragment.end {
                        let bid = fragment.block.0 as usize;
                        let (b_start, b_end) = block_bounds[bid];
                        if b_start < b_end && fragment.start.0 <= b_start && fragment.end.0 >= b_end
                        {
                            let idx = full_offsets[bid] as usize + (w - full_lo[bid]) as usize;
                            full_bits[idx] |= bit;
                        } else {
                            let pos = partial_cursors[bid] as usize;
                            partial_intervals[pos] = Interval {
                                start: fragment.start.0,
                                end: fragment.end.0,
                                row: row_u32,
                                max_end: 0,
                            };
                            partial_cursors[bid] = (pos + 1) as u32;
                        }
                    }
                }
            }

            const LINEAR_SCAN_LIMIT: usize = 32;
            for bid in 0..num_slots {
                let lo = partial_offsets[bid] as usize;
                let hi = partial_offsets[bid + 1] as usize;
                let len = hi - lo;
                if len > 1 {
                    let slice = &mut partial_intervals[lo..hi];
                    if !slice.is_sorted_by_key(|node| (node.start, node.row)) {
                        slice.sort_unstable_by_key(|node| (node.start, node.row));
                    }
                    if len > LINEAR_SCAN_LIMIT {
                        prepare(slice);
                    }
                }
            }

            let mut pairs = VirtualInterferences::new();
            let mut interf_bits = vec![0u64; word_count];
            let mut row_highers = Vec::<selected_instructions::VirtualRegisterId>::new();
            let mut stack = [(0u32, 0u32); 32];

            for (row, range) in rows.iter().enumerate() {
                if range.fragments.is_empty() {
                    continue;
                }
                let start_word = row >> 6;
                let mut dirty_hi = start_word;
                for fragment in &range.fragments {
                    if fragment.start >= fragment.end {
                        continue;
                    }
                    let bid = fragment.block.0 as usize;
                    let f_lo = full_lo[bid] as usize;
                    let f_hi = full_hi[bid] as usize;
                    let w_lo = f_lo.max(start_word);
                    if w_lo < f_hi {
                        let base = full_offsets[bid] as usize + (w_lo - f_lo);
                        let src = &full_bits[base..base + (f_hi - w_lo)];
                        let dst = &mut interf_bits[w_lo..f_hi];
                        for (d, &s) in dst.iter_mut().zip(src) {
                            *d |= s;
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
                            for p in p_slice {
                                let higher_row = p.row as usize;
                                if higher_row > row {
                                    let w = higher_row >> 6;
                                    interf_bits[w] |= 1u64 << (higher_row & 63);
                                    if w + 1 > dirty_hi {
                                        dirty_hi = w + 1;
                                    }
                                }
                            }
                        } else if p_slice.len() <= LINEAR_SCAN_LIMIT {
                            let frag_start = fragment.start.0;
                            let frag_end = fragment.end.0;
                            for p in p_slice {
                                if p.start >= frag_end {
                                    break;
                                }
                                let higher_row = p.row as usize;
                                if higher_row > row && frag_start < p.end {
                                    let w = higher_row >> 6;
                                    interf_bits[w] |= 1u64 << (higher_row & 63);
                                    if w + 1 > dirty_hi {
                                        dirty_hi = w + 1;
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
                                &mut interf_bits,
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
                            let b = bits.trailing_zeros() as usize;
                            bits &= bits - 1;
                            row_highers.push(rows[base_row + b].virtual_register);
                        }
                    }
                    if !row_highers.is_empty() {
                        if !rows_sorted && row_highers.len() > 1 && !row_highers.is_sorted() {
                            row_highers.sort_unstable();
                        }
                        pairs.extend_lower_run_from_slice(range.virtual_register, &row_highers);
                    }
                }
            }

            if !rows_sorted {
                pairs.sort_unstable_and_dedup();
            }
            return pairs;
        }
    }

    let mut pairs = VirtualInterferences::new();
    let mut seen = vec![u32::MAX; rows.len()];
    let mut stack = [(0u32, 0u32); 32];

    if max_block_id < 65536 {
        let num_slots = max_block_id + 1;
        let mut counts = vec![0u32; num_slots];
        for range in rows {
            for fragment in &range.fragments {
                if fragment.start < fragment.end {
                    counts[fragment.block.0 as usize] += 1;
                }
            }
        }
        let mut offsets = vec![0u32; num_slots + 1];
        for i in 0..num_slots {
            offsets[i + 1] = offsets[i] + counts[i];
        }
        let mut cursors = offsets[..num_slots].to_vec();
        let mut intervals = vec![
            Interval {
                start: 0,
                end: 0,
                row: 0,
                max_end: 0,
            };
            total_intervals
        ];
        for (row, range) in rows.iter().enumerate() {
            let row_u32 = row as u32;
            for fragment in &range.fragments {
                if fragment.start < fragment.end {
                    let bid = fragment.block.0 as usize;
                    let pos = cursors[bid] as usize;
                    intervals[pos] = Interval {
                        start: fragment.start.0,
                        end: fragment.end.0,
                        row: row_u32,
                        max_end: 0,
                    };
                    cursors[bid] = (pos + 1) as u32;
                }
            }
        }
        for i in 0..num_slots {
            let lo = offsets[i] as usize;
            let hi = offsets[i + 1] as usize;
            if lo < hi {
                let slice = &mut intervals[lo..hi];
                if slice.len() > 1 && !slice.is_sorted_by_key(|node| (node.start, node.row)) {
                    slice.sort_unstable_by_key(|node| (node.start, node.row));
                }
                prepare(slice);
            }
        }
        for (row, range) in rows.iter().enumerate() {
            let first_pair = pairs.len();
            let lower_reg = range.virtual_register;
            for fragment in &range.fragments {
                if fragment.start < fragment.end {
                    let bid = fragment.block.0 as usize;
                    let lo = offsets[bid] as usize;
                    let hi = offsets[bid + 1] as usize;
                    append_overlaps(
                        &intervals[lo..hi],
                        fragment.start.0,
                        fragment.end.0,
                        row,
                        lower_reg,
                        rows,
                        &mut seen,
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
            for fragment in &range.fragments {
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
            for fragment in &range.fragments {
                if fragment.start < fragment.end {
                    let pos = block_ranges
                        .binary_search_by_key(&fragment.block, |&(b, _, _)| b)
                        .expect("fragment block indexed in block_ranges");
                    let (_, start, end) = block_ranges[pos];
                    append_overlaps(
                        &intervals[start..end],
                        fragment.start.0,
                        fragment.end.0,
                        row,
                        lower_reg,
                        rows,
                        &mut seen,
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

#[cfg(test)]
mod tests;
