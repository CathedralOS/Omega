use super::{
    LiveRangeFragment, SelectedBlockId, VirtualInterference, VirtualInterferences, VirtualLiveRange,
};
use std::collections::BTreeMap;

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

fn append_overlaps(
    intervals: &[Interval],
    fragment: &LiveRangeFragment,
    lower_row: usize,
    rows: &[VirtualLiveRange],
    seen: &mut [usize],
    pairs: &mut VirtualInterferences,
) {
    if intervals.is_empty() {
        return;
    }
    let middle = intervals.len() / 2;
    let node = &intervals[middle];
    if node.max_end <= fragment.start.0 {
        return;
    }
    append_overlaps(&intervals[..middle], fragment, lower_row, rows, seen, pairs);
    if node.start >= fragment.end.0 {
        return;
    }
    let higher_row = node.row as usize;
    if lower_row < higher_row && fragment.start.0 < node.end && seen[higher_row] != lower_row {
        seen[higher_row] = lower_row;
        pairs.push(VirtualInterference {
            lower: rows[lower_row].virtual_register,
            higher: rows[higher_row].virtual_register,
        });
    }
    append_overlaps(
        &intervals[middle + 1..],
        fragment,
        lower_row,
        rows,
        seen,
        pairs,
    );
}

pub(super) fn interference(rows: &[VirtualLiveRange]) -> VirtualInterferences {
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

    let mut pairs = VirtualInterferences::new();
    let mut seen = vec![usize::MAX; rows.len()];
    for (row, range) in rows.iter().enumerate() {
        let first_pair = pairs.len();
        for fragment in &range.fragments {
            if fragment.start < fragment.end {
                append_overlaps(
                    &blocks[&fragment.block],
                    fragment,
                    row,
                    rows,
                    &mut seen,
                    &mut pairs,
                );
            }
        }
        pairs.sort_lower_tail(first_pair);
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
