// Finds a compact field permutation for a packed record, falling back to exact subset DP for small records when alignment sorting misses the lower bound.
//
// Candidate permutations keep each field intact; see `layout.md` for the lower
// bound, divisibility condition, and the `u24` counterexample.

use super::super::timings::bytes;
use super::{Placement, checked_align_up_u32};
use std::cmp::Reverse;

pub(super) fn candidate(
    fields: &[Placement],
    alignment: u32,
    lower_bound: u32,
    peak: &mut usize,
) -> Option<(u32, Vec<u32>)> {
    let mut order: Vec<_> = (0..u32::try_from(fields.len()).ok()?).collect();
    *peak = (*peak).max(bytes(&order));
    // Descending alignment is optimal whenever every field's size is a multiple
    // of its alignment. If it misses `lower_bound` (for instance, `u24` fields
    // of size 3 / alignment 4 leave 1-byte gaps that smaller fields can fill),
    // fall back to exact subset DP up to 12 fields (`1 << 12 = 4096` states).
    order.sort_unstable_by_key(|&index| (Reverse(fields[index as usize].alignment), index));
    let end = order
        .iter()
        .try_fold(0, |offset, &index| append(offset, &fields[index as usize]));
    let size = end.and_then(|end| checked_align_up_u32(end, alignment));
    if size != Some(lower_bound) && fields.len() <= 12 {
        return exact_small(fields, alignment, order, peak);
    }
    Some((size?, order))
}

fn append(offset: u32, field: &Placement) -> Option<u32> {
    checked_align_up_u32(offset, field.alignment)?.checked_add(field.size)
}

// For a fixed subset only the smallest end matters. Appending any given
// field is monotone, so a later end can never yield a smaller final size.
fn exact_small(
    fields: &[Placement],
    alignment: u32,
    mut order: Vec<u32>,
    peak: &mut usize,
) -> Option<(u32, Vec<u32>)> {
    let full = (1usize << fields.len()) - 1;
    let mut best = vec![None; full + 1];
    *peak = (*peak).max(bytes(&order) + bytes(&best));
    best[0] = Some((0, 0));
    for subset in 1..=full {
        for (index, field) in fields.iter().enumerate() {
            let bit = 1 << index;
            if subset & bit == 0 {
                continue;
            }
            let Some(end) = best[subset ^ bit].and_then(|(offset, _)| append(offset, field)) else {
                continue;
            };
            if best[subset].is_none_or(|(known, _)| end < known) {
                best[subset] = Some((end, index));
            }
        }
    }
    let size = checked_align_up_u32(best[full]?.0, alignment)?;
    let mut subset = full;
    order.clear();
    while subset != 0 {
        let (_, index) = best[subset]?;
        order.push(index as u32);
        subset ^= 1 << index;
    }
    order.reverse();
    Some((size, order))
}
