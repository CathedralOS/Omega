//! Sorted advisory rows shared across Build and Product compilations.
use std::cmp::Ordering;
use std::path::Path;
use std::sync::Arc;

/// A stage-local source ID cannot identify an occurrence across compilations.
/// Field order is also warning order.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct AdvisoryKey {
    pub path: Arc<Path>,
    pub byte_offset: usize,
    pub source: Arc<str>,
}

impl AdvisoryKey {
    pub(super) fn new(path: &Path, byte_offset: usize, source: &Arc<str>) -> Self {
        Self {
            path: Arc::from(path),
            byte_offset,
            source: Arc::clone(source),
        }
    }

    /// Construct an [`AdvisoryKey`] directly from a frozen syntax [`source_text::SourceSpan`]
    /// and [`crate::source_inputs::SourceMap`] without `TypedTrees`.
    #[allow(dead_code)]
    pub(super) fn from_source_span(
        sources: &crate::source_inputs::SourceMap,
        span: source_text::SourceSpan,
    ) -> Option<Self> {
        let file = sources.get(span.source_id)?;
        Some(Self::new(&file.path, span.span.start, &file.source))
    }
}

/// Upsert an advisory entry keyed directly by a frozen syntax [`source_text::SourceSpan`]
/// and [`crate::source_inputs::SourceMap`]. Returns `None` if the span's source is absent.
#[allow(dead_code)]
pub(super) fn upsert_sorted_span<'a, V>(
    entries: &'a mut Vec<(AdvisoryKey, V)>,
    sources: &crate::source_inputs::SourceMap,
    span: source_text::SourceSpan,
    default: impl FnOnce() -> V,
) -> Option<&'a mut V> {
    let file = sources.get(span.source_id)?;
    Some(upsert_sorted_ref(
        entries,
        &file.path,
        span.span.start,
        &file.source,
        default,
    ))
}

pub(super) fn upsert_sorted_ref<'a, V>(
    entries: &'a mut Vec<(AdvisoryKey, V)>,
    path: &Path,
    byte_offset: usize,
    source: &Arc<str>,
    default: impl FnOnce() -> V,
) -> &'a mut V {
    let compare = |(key, _): &(AdvisoryKey, V)| {
        key.path
            .as_ref()
            .cmp(path)
            .then_with(|| key.byte_offset.cmp(&byte_offset))
            .then_with(|| key.source.cmp(source))
    };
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
            source: Arc::clone(source),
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
        let source: Arc<str> = Arc::from("abcde");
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

    #[test]
    fn advisory_key_from_source_span_and_upsert_sorted_span() {
        let mut sources = crate::source_inputs::SourceMap::default();
        let file = sources.add_with_metadata(
            Path::new("main.omg").to_path_buf(),
            "machine main() -> u64 { 0 }".to_owned(),
            Path::new(".").to_path_buf(),
            None,
            source_admission::SourceOrigin::User,
        );
        let span = source_text::SourceSpan::new(file.source_id, source_text::Span::new(8, 12));
        let key = AdvisoryKey::from_source_span(&sources, span).expect("registered source");
        assert_eq!(key.byte_offset, 8);
        assert_eq!(key.path.as_ref(), Path::new("main.omg"));

        let mut entries: Vec<(AdvisoryKey, u32)> = Vec::new();
        *upsert_sorted_span(&mut entries, &sources, span, || 0).expect("upsert succeeds") += 1;
        *upsert_sorted_span(&mut entries, &sources, span, || 0).expect("second upsert hits") += 2;
        assert_eq!(entries.len(), 1);
        assert_eq!(entries[0].1, 3);

        let missing =
            source_text::SourceSpan::new(source_text::SourceId(999), source_text::Span::new(0, 1));
        assert!(AdvisoryKey::from_source_span(&sources, missing).is_none());
        assert!(upsert_sorted_span(&mut entries, &sources, missing, || 0).is_none());
    }
}
