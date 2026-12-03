#[cfg(test)]
use super::LiveRangeFragment;
use super::{SelectedBlockId, VirtualInterference, VirtualInterferences, VirtualLiveRange};
use std::collections::BTreeMap;

#[derive(Clone, Copy)]
struct Interval {
    start: u32,
    end: u32,
    row: u32,
    max_end: u32,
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
#[allow(clippy::too_many_arguments)]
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

pub(super) fn interference(rows: &[VirtualLiveRange]) -> VirtualInterferences {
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
                slice.sort_unstable_by_key(|node| (node.start, node.row));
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
        let mut blocks = BTreeMap::<SelectedBlockId, Vec<Interval>>::new();
        for (row, range) in rows.iter().enumerate() {
            for fragment in &range.fragments {
                if fragment.start < fragment.end {
                    blocks.entry(fragment.block).or_default().push(Interval {
                        start: fragment.start.0,
                        end: fragment.end.0,
                        row: row as u32,
                        max_end: 0,
                    });
                }
            }
        }
        for intervals in blocks.values_mut() {
            intervals.sort_unstable_by_key(|node| (node.start, node.row));
            prepare(intervals);
        }
        for (row, range) in rows.iter().enumerate() {
            let first_pair = pairs.len();
            let lower_reg = range.virtual_register;
            for fragment in &range.fragments {
                if fragment.start < fragment.end {
                    append_overlaps(
                        &blocks[&fragment.block],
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
    if !rows
        .windows(2)
        .all(|pair| pair[0].virtual_register < pair[1].virtual_register)
    {
        pairs.sort_unstable_and_dedup();
    }
    pairs
}

#[cfg(test)]
mod tests;
