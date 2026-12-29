// Endpoint-fast-path search helpers for sorted slices shared across `package-compilation`
// and `project-build`.
//
// Build-stage tables (source inventories, provider rosters, staged output trees, host
// bindings, and package-review lookups) are usually small (0-2 items) or queried/appended
// at their endpoints. Checking the boundary element(s) before entering binary search avoids
// interior midpoint probes on the common cases while preserving exact `O(log n)` worst-case
// bounds without heap maps.

use std::cmp::Ordering;

/// Return the index of the first element in `sorted_entries` for which `is_before_target`
/// returns `false`, checking endpoints before falling back to `partition_point`.
#[inline]
pub fn first_sorted_index_by<T>(
    sorted_entries: &[T],
    mut is_before_target: impl FnMut(&T) -> bool,
) -> usize {
    let Some(first_entry) = sorted_entries.first() else {
        return 0;
    };
    if !is_before_target(first_entry) {
        return 0;
    }
    let last_index = sorted_entries.len() - 1;
    if last_index == 0 {
        return 1;
    }
    if is_before_target(&sorted_entries[last_index]) {
        return sorted_entries.len();
    }
    if last_index == 1 || is_before_target(&sorted_entries[last_index - 1]) {
        return last_index;
    }
    1 + sorted_entries[1..last_index].partition_point(is_before_target)
}

/// Binary-search `sorted_entries` with a head-then-tail endpoint fast path, returning
/// `Ok(matched_index)` or `Err(insertion_index)`.
#[inline]
pub fn search_sorted_by<T>(
    sorted_entries: &[T],
    mut compare_entry: impl FnMut(&T) -> Ordering,
) -> Result<usize, usize> {
    let Some(first_entry) = sorted_entries.first() else {
        return Err(0);
    };
    match compare_entry(first_entry) {
        Ordering::Equal => return Ok(0),
        Ordering::Greater => return Err(0),
        Ordering::Less => {}
    }
    let last_index = sorted_entries.len() - 1;
    if last_index == 0 {
        return Err(1);
    }
    match compare_entry(&sorted_entries[last_index]) {
        Ordering::Equal => Ok(last_index),
        Ordering::Less => Err(sorted_entries.len()),
        Ordering::Greater => {
            if last_index == 1 {
                return Err(1);
            }
            match sorted_entries[1..last_index].binary_search_by(compare_entry) {
                Ok(interior_offset) => Ok(1 + interior_offset),
                Err(interior_offset) => Err(1 + interior_offset),
            }
        }
    }
}

/// Binary-search `sorted_entries` for `target_value` with a head-then-tail endpoint fast path.
#[inline]
pub fn search_sorted<T: Ord>(sorted_entries: &[T], target_value: &T) -> Result<usize, usize> {
    search_sorted_by(sorted_entries, |entry| entry.cmp(target_value))
}

/// Binary-search `sorted_entries` by extracted key with a head-then-tail endpoint fast path.
#[inline]
pub fn search_sorted_by_key<T, K: Ord>(
    sorted_entries: &[T],
    target_key: &K,
    mut extract_key: impl FnMut(&T) -> K,
) -> Result<usize, usize> {
    search_sorted_by(sorted_entries, |entry| extract_key(entry).cmp(target_key))
}

/// Look up an exact match in `sorted_entries` using a head-then-tail endpoint fast path.
#[inline]
pub fn lookup_sorted_by<T>(
    sorted_entries: &[T],
    compare_entry: impl FnMut(&T) -> Ordering,
) -> Option<usize> {
    search_sorted_by(sorted_entries, compare_entry).ok()
}

/// Look up `target_value` in `sorted_entries` using a head-then-tail endpoint fast path.
#[inline]
pub fn lookup_sorted<T: Ord>(sorted_entries: &[T], target_value: &T) -> Option<usize> {
    search_sorted(sorted_entries, target_value).ok()
}

/// Look up `target_key` in `sorted_entries` by extracted key using a head-then-tail endpoint fast path.
#[inline]
pub fn lookup_sorted_by_key<T, K: Ord>(
    sorted_entries: &[T],
    target_key: &K,
    extract_key: impl FnMut(&T) -> K,
) -> Option<usize> {
    search_sorted_by_key(sorted_entries, target_key, extract_key).ok()
}

/// Return whether `sorted_entries` contains `target_value`.
#[inline]
pub fn contains_sorted<T: Ord>(sorted_entries: &[T], target_value: &T) -> bool {
    lookup_sorted(sorted_entries, target_value).is_some()
}

/// Binary-search `sorted_entries` checking the tail element first, optimizing ascending-order
/// insertions and tail-skewed registrations.
#[inline]
pub fn search_sorted_tail_first_by<T>(
    sorted_entries: &[T],
    mut compare_entry: impl FnMut(&T) -> Ordering,
) -> Result<usize, usize> {
    let Some(last_entry) = sorted_entries.last() else {
        return Err(0);
    };
    let last_index = sorted_entries.len() - 1;
    match compare_entry(last_entry) {
        Ordering::Less => return Err(sorted_entries.len()),
        Ordering::Equal => return Ok(last_index),
        Ordering::Greater => {}
    }
    if last_index == 0 {
        return Err(0);
    }
    match compare_entry(&sorted_entries[0]) {
        Ordering::Greater => Err(0),
        Ordering::Equal => Ok(0),
        Ordering::Less => {
            if last_index == 1 {
                Err(1)
            } else {
                match sorted_entries[1..last_index].binary_search_by(compare_entry) {
                    Ok(interior_offset) => Ok(1 + interior_offset),
                    Err(interior_offset) => Err(1 + interior_offset),
                }
            }
        }
    }
}

/// Binary-search `sorted_entries` for `target_value`, checking the tail element first.
#[inline]
pub fn search_sorted_tail_first<T: Ord>(
    sorted_entries: &[T],
    target_value: &T,
) -> Result<usize, usize> {
    search_sorted_tail_first_by(sorted_entries, |entry| entry.cmp(target_value))
}

/// Binary-search `sorted_entries` by extracted key, checking the tail element first.
#[inline]
pub fn search_sorted_tail_first_by_key<T, K: Ord>(
    sorted_entries: &[T],
    target_key: &K,
    mut extract_key: impl FnMut(&T) -> K,
) -> Result<usize, usize> {
    search_sorted_tail_first_by(sorted_entries, |entry| extract_key(entry).cmp(target_key))
}

/// Sort `entries` in ascending order and deduplicate adjacent equal items,
/// skipping the sort when already non-decreasing.
#[inline]
pub fn sort_and_dedup<T: Ord>(entries: &mut Vec<T>) {
    if entries.len() > 1 {
        if !entries.is_sorted() {
            entries.sort_unstable();
        }
        entries.dedup();
    }
}

/// Sort `entries` by an extracted key and deduplicate adjacent items sharing that key,
/// skipping the sort when already non-decreasing.
#[inline]
pub fn sort_and_dedup_by_key<T, K: Ord>(
    entries: &mut Vec<T>,
    mut extract_key: impl FnMut(&T) -> K,
) {
    if entries.len() > 1 {
        if !entries.is_sorted_by_key(&mut extract_key) {
            entries.sort_unstable_by_key(&mut extract_key);
        }
        entries.dedup_by_key(|entry| extract_key(entry));
    }
}
