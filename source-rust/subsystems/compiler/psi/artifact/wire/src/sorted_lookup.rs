// Fast-path endpoint, dense 1-based/offset-relative, and binary-search lookup
// helpers shared across sorted canonical wire tables and validation passes.

use std::cmp::Ordering;

/// Finds the index of `target` in a strictly sorted slice using endpoint fast
/// paths before binary-searching the interior.
#[inline]
pub(crate) fn find_index_by_key<T, K: Ord>(
    items: &[T],
    target: &K,
    key: impl Fn(&T) -> K,
) -> Option<usize> {
    let first = items.first()?;
    match target.cmp(&key(first)) {
        Ordering::Less => return None,
        Ordering::Equal => return Some(0),
        Ordering::Greater => {}
    }
    let last_index = items.len() - 1;
    if last_index == 0 {
        return None;
    }
    match target.cmp(&key(&items[last_index])) {
        Ordering::Greater => return None,
        Ordering::Equal => return Some(last_index),
        Ordering::Less => {}
    }
    if last_index <= 1 {
        return None;
    }
    items[1..last_index]
        .binary_search_by(|item| key(item).cmp(target))
        .ok()
        .map(|offset| 1 + offset)
}

/// Finds the index of `target` in `items[start..]` (returning an index into
/// `items`) using endpoint fast paths before binary search.
#[inline]
pub(crate) fn find_index_by_key_from<T, K: Ord>(
    items: &[T],
    start: usize,
    target: &K,
    key: impl Fn(&T) -> K,
) -> Option<usize> {
    let tail = items.get(start..)?;
    find_index_by_key(tail, target, key).map(|offset| start + offset)
}

/// Finds the index of `target` in a strictly sorted slice of integer-keyed rows,
/// probing the dense 1-based slot and first-key-relative slot in O(1) before
/// falling back to binary search.
#[inline]
pub(crate) fn find_dense_index_by_key<T, K: Copy + Ord>(
    items: &[T],
    target: K,
    key: impl Fn(&T) -> K,
    raw_of: impl Fn(K) -> u64,
) -> Option<usize> {
    let first_key = key(items.first()?);
    if target <= first_key {
        return (target == first_key).then_some(0);
    }
    let last_index = items.len() - 1;
    let last_key = key(&items[last_index]);
    if target >= last_key {
        return (target == last_key).then_some(last_index);
    }
    if last_index <= 1 {
        return None;
    }
    let target_raw = raw_of(target);
    if let Some(slot) = target_raw
        .checked_sub(1)
        .and_then(|value| usize::try_from(value).ok())
        && items.get(slot).is_some_and(|item| key(item) == target)
    {
        return Some(slot);
    }
    if let Some(offset) = target_raw
        .checked_sub(raw_of(first_key))
        .and_then(|value| usize::try_from(value).ok())
        && items.get(offset).is_some_and(|item| key(item) == target)
    {
        return Some(offset);
    }
    items[1..last_index]
        .binary_search_by_key(&target, key)
        .ok()
        .map(|offset| 1 + offset)
}

/// Returns whether a sorted slice contains `target`, checking endpoints first.
#[inline]
pub(crate) fn contains_sorted<T: Ord>(items: &[T], target: &T) -> bool {
    let Some((first, rest)) = items.split_first() else {
        return false;
    };
    match target.cmp(first) {
        Ordering::Less => return false,
        Ordering::Equal => return true,
        Ordering::Greater => {}
    }
    let Some((last, middle)) = rest.split_last() else {
        return false;
    };
    match target.cmp(last) {
        Ordering::Greater => return false,
        Ordering::Equal => return true,
        Ordering::Less => {}
    }
    middle.binary_search(target).is_ok()
}

/// Returns whether a sorted slice of integer-keyed values contains `target`,
/// probing dense 1-based and first-relative slots before binary search.
#[inline]
pub(crate) fn contains_dense_sorted<T: Copy + Ord>(
    items: &[T],
    target: T,
    raw_of: impl Fn(T) -> u64,
) -> bool {
    find_dense_index_by_key(items, target, |&item| item, raw_of).is_some()
}

/// Returns the contiguous subslice of rows matching `target` in a key-sorted slice.
#[inline]
pub(crate) fn equal_range_by_key<T, K: Ord>(rows: &[T], target: K, key: impl Fn(&T) -> K) -> &[T] {
    let Some(first) = rows.first() else {
        return &[];
    };
    let first_key = key(first);
    if target < first_key {
        return &[];
    }
    let last_index = rows.len() - 1;
    let last_key = key(&rows[last_index]);
    if target > last_key {
        return &[];
    }
    if target == first_key {
        if target == last_key {
            return rows;
        }
        if key(&rows[1]) != target {
            return &rows[..1];
        }
        let count = 2 + rows[2..last_index].partition_point(|row| key(row) == target);
        return &rows[..count];
    }
    if last_index <= 1 {
        return if target == last_key { &rows[1..2] } else { &[] };
    }
    let start = 1 + rows[1..last_index].partition_point(|row| key(row) < target);
    if target == last_key {
        return &rows[start..];
    }
    let tail = &rows[start..];
    if key(&tail[0]) != target {
        return &[];
    }
    if key(&tail[1]) != target {
        return &tail[..1];
    }
    let count = 2 + tail[2..tail.len() - 1].partition_point(|row| key(row) == target);
    &tail[..count]
}
