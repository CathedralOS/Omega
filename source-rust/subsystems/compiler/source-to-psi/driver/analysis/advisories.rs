// Sorted, deduplicated advisory key table and in-place merge helpers shared by Build and Product compilations.
use std::cmp::Ordering;
use std::path::Path;
use std::sync::Arc;

/// A stage-local source ID cannot identify an occurrence across compilations.
/// Field order is also warning order.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct AdvisoryKey {
    pub path: Arc<Path>, // Ordered first; field order defines warning emission order.
    pub byte_offset: usize,
    pub source: source_files::SlabStr,
}

impl AdvisoryKey {
    pub(super) fn new(path: &Path, byte_offset: usize, source: &source_files::SlabStr) -> Self {
        Self {
            path: Arc::from(path),
            byte_offset,
            source: source.clone(),
        }
    }
}

#[cfg(test)]
pub(super) fn upsert_sorted_ref<'a, V>(
    entries: &'a mut Vec<(AdvisoryKey, V)>,
    path: &Path,
    byte_offset: usize,
    source: &source_files::SlabStr,
    default: impl FnOnce() -> V,
) -> &'a mut V {
    let compare = |(key, _): &(AdvisoryKey, V)| {
        key.path
            .as_ref()
            .cmp(path)
            .then_with(|| key.byte_offset.cmp(&byte_offset))
            .then_with(|| key.source.cmp(source))
    };
    // Most advisories arrive in source order, so checking the tail first skips
    // binary search on the common append path.
    let slot = match entries.last().map(compare) {
        None | Some(Ordering::Less) => Err(entries.len()),
        Some(Ordering::Equal) => Ok(entries.len() - 1),
        Some(Ordering::Greater) => entries[..entries.len() - 1].binary_search_by(compare),
    };
    let index = slot.unwrap_or_else(|index| {
        // An equal path, when present, borders the insertion point.
        let path = entries[index.saturating_sub(1)..(index + 1).min(entries.len())]
            .iter()
            .find(|(key, _)| key.path.as_os_str() == path.as_os_str())
            .map_or_else(|| Arc::from(path), |(key, _)| Arc::clone(&key.path));
        let key = AdvisoryKey {
            path,
            byte_offset,
            source: source.clone(),
        };
        entries.insert(index, (key, default()));
        index
    });
    &mut entries[index].1
}

/// Merge two sorted, unique sets. Count missing rows first so an overlapping
/// stage only needs space for new occurrences. Fill backwards to reuse storage.
pub(super) fn merge_sorted_advisories<V: Clone + Default>(
    target: &mut Vec<(AdvisoryKey, V)>,
    incoming: &[(AdvisoryKey, V)],
    mut combine: impl FnMut(&mut V, &V),
) {
    let Some((first, _)) = incoming.first() else {
        return;
    };
    if target.last().is_none_or(|(last, _)| last < first) {
        target.extend_from_slice(incoming);
        return;
    }

    let mut existing = target.iter().peekable();
    let mut added = 0;
    for (key, _) in incoming {
        while existing.next_if(|(other, _)| other < key).is_some() {}
        if existing.next_if(|(other, _)| other == key).is_none() {
            added += 1;
        }
    }

    let mut left = target.len();
    let mut right = incoming.len();
    // New slots are overwritten below. Share the key while opening them.
    target.resize_with(left + added, || (first.clone(), V::default()));
    let mut write = target.len();
    while right > 0 {
        let row = &incoming[right - 1];
        write -= 1;
        let order = if left == 0 {
            Ordering::Less
        } else {
            target[left - 1].0.cmp(&row.0)
        };
        match order {
            Ordering::Greater => {
                left -= 1;
                target.swap(left, write);
            }
            Ordering::Less => {
                right -= 1;
                target[write] = row.clone();
            }
            Ordering::Equal => {
                left -= 1;
                right -= 1;
                if left != write {
                    target.swap(left, write);
                }
                combine(&mut target[write].1, &row.1);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sorted_merge_keeps_every_key_and_both_stages_flags() {
        let source = source_files::SlabStr::from("abcde");
        let rows = |mask: u8, flag: u8| {
            (0..source.len())
                .filter(|&offset| mask & (1 << offset) != 0)
                .map(|offset| {
                    (
                        AdvisoryKey::new(Path::new("file.omg"), offset, &source),
                        flag,
                    )
                })
                .collect::<Vec<_>>()
        };
        for left in 0..32 {
            for right in 0..32 {
                let mut merged = rows(left, 1);
                merge_sorted_advisories(&mut merged, &rows(right, 2), |flags, incoming| {
                    *flags |= incoming;
                });
                let expected = (0..source.len()).filter_map(|offset| {
                    let flags = ((left >> offset) & 1) | (((right >> offset) & 1) << 1);
                    (flags != 0).then_some((offset, flags))
                });
                assert!(
                    merged
                        .iter()
                        .map(|(key, flags)| (key.byte_offset, *flags))
                        .eq(expected),
                    "left {left:05b}, right {right:05b}"
                );
            }
        }
    }
}
