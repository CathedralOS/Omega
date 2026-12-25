// In-process store of `SourceId`-independent `SourceOrigin::Toolchain` parses
// keyed by exact source length, fast non-crypto fingerprint, and exact source bytes.

use super::RetainedSourceParse;
use std::cmp::Ordering;
use std::sync::{Arc, RwLock};

const MAX_IN_PROCESS_UNITS: usize = 512;

struct RetainedParseSlot {
    source_len: usize,
    fingerprint: u64,
    unit: Arc<RetainedSourceParse>,
}

static RETAINED_PARSES: RwLock<Vec<RetainedParseSlot>> = RwLock::new(Vec::new());

pub(crate) fn clear_in_process_parses() {
    if let Ok(mut entries) = RETAINED_PARSES.write() {
        *entries = Vec::new();
    }
}

#[inline]
fn fast_source_fingerprint(bytes: &[u8]) -> u64 {
    const MIX_PRIME: u64 = 0x9e37_79b9_7f4a_7c15;
    const FINAL_MIX: u64 = 0xbf58_476d_1ce4_e5b9;
    let mut state = (bytes.len() as u64).wrapping_mul(MIX_PRIME);
    let (word_chunks, tail) = bytes.as_chunks::<8>();
    for chunk in word_chunks {
        let word = u64::from_le_bytes(*chunk);
        state = (state ^ word).rotate_left(27).wrapping_mul(MIX_PRIME);
    }
    if !tail.is_empty() {
        let mut tail_bytes = [0u8; 8];
        tail_bytes[..tail.len()].copy_from_slice(tail);
        let word = u64::from_le_bytes(tail_bytes);
        state = (state ^ word).rotate_left(27).wrapping_mul(MIX_PRIME);
    }
    state ^= state >> 30;
    state = state.wrapping_mul(FINAL_MIX);
    state ^ (state >> 27)
}

#[inline]
fn compare_slot(
    entry: &RetainedParseSlot,
    source_len: usize,
    fingerprint: u64,
    source: &str,
) -> Ordering {
    entry
        .source_len
        .cmp(&source_len)
        .then_with(|| entry.fingerprint.cmp(&fingerprint))
        .then_with(|| entry.unit.source().as_ref().cmp(source))
}

fn lookup_retained_parse(
    entries: &[RetainedParseSlot],
    source_len: usize,
    fingerprint: u64,
    source: &str,
) -> Option<Arc<RetainedSourceParse>> {
    let index = entries
        .binary_search_by(|entry| compare_slot(entry, source_len, fingerprint, source))
        .ok()?;
    Some(Arc::clone(&entries[index].unit))
}

fn insert_retained_parse_sorted(
    entries: &mut Vec<RetainedParseSlot>,
    source_len: usize,
    fingerprint: u64,
    unit: &Arc<RetainedSourceParse>,
) {
    let source = unit.source().as_ref();
    let Err(insert_index) =
        entries.binary_search_by(|entry| compare_slot(entry, source_len, fingerprint, source))
    else {
        return;
    };
    let slot = RetainedParseSlot {
        source_len,
        fingerprint,
        unit: Arc::clone(unit),
    };
    if entries.len() == MAX_IN_PROCESS_UNITS {
        // Evict the old minimum. Only entries below the new key move.
        entries[0] = slot;
        if insert_index > 1 {
            entries[..insert_index].rotate_left(1);
        }
    } else {
        if entries.is_empty() {
            entries.reserve_exact(MAX_IN_PROCESS_UNITS);
        }
        entries.insert(insert_index, slot);
    }
}

pub(super) struct ParseRequest<'source> {
    pub slot: usize, // Caller's batch index where the retained unit should be written.
    source_len: usize,
    fingerprint: u64, // Fast non-crypto ordering key; hits always check exact source text equality.
    source: &'source Arc<str>,
}

impl<'source> ParseRequest<'source> {
    pub(super) fn new(slot: usize, source: &'source Arc<str>) -> Self {
        Self {
            slot,
            source_len: source.len(),
            fingerprint: fast_source_fingerprint(source.as_bytes()),
            source,
        }
    }
}

pub(super) fn load_retained_parses(
    requests: &mut Vec<ParseRequest<'_>>,
    units: &mut [Option<Arc<RetainedSourceParse>>],
) {
    // Keep misses in request order. A poisoned lock leaves every request to parse fresh.
    if let Ok(entries) = RETAINED_PARSES.read() {
        requests.retain(|request| {
            if let Some(unit) = lookup_retained_parse(
                &entries,
                request.source_len,
                request.fingerprint,
                request.source,
            ) {
                units[request.slot] = Some(unit);
                false
            } else {
                true
            }
        });
    }
}

pub(super) fn store_retained_parses(
    requests: &[ParseRequest<'_>],
    units: &[Option<Arc<RetainedSourceParse>>],
) {
    if let Ok(mut guard) = RETAINED_PARSES.write() {
        for request in requests {
            if let Some(unit) = &units[request.slot] {
                insert_retained_parse_sorted(
                    &mut guard,
                    request.source_len,
                    request.fingerprint,
                    unit,
                );
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::SourceInput;
    use source_files::{DependencyScope, LoadedSource, LoadedSources, SourceOrigin};
    use source_text::SourceId;

    fn parse_sample(source: &str) -> RetainedSourceParse {
        let sources: LoadedSources = [LoadedSource {
            source_id: SourceId(0),
            path: std::path::Path::new("core/sample.omg").into(),
            source: Arc::from(source),
            origin: Some(SourceOrigin::Toolchain),
            scope: DependencyScope::Product,
        }]
        .into_iter()
        .collect();
        SourceInput(sources)
            .into_parsed_units(&mut artifacts::compile_timings::CompileTimings::default())
            .expect("parse sample")
            .into_iter()
            .next()
            .expect("one unit")
    }

    #[test]
    fn sorted_store_checks_full_identity_and_evicts_only_the_old_minimum() {
        let source = "data Item {}";
        let unit = Arc::new(parse_sample(source));
        let other = Arc::new(parse_sample("data Else {}"));
        let mut entries = Vec::new();
        assert!(lookup_retained_parse(&entries, source.len(), 2, source).is_none());
        for number in (1..=MAX_IN_PROCESS_UNITS).rev() {
            insert_retained_parse_sorted(&mut entries, source.len(), (number * 2) as u64, &unit);
        }
        let storage = entries.as_ptr();
        let middle = 512u64;
        // Same `(source_len, fingerprint)` with different source text must coexist cleanly,
        // evicting the previous minimum (`fingerprint = 2`).
        insert_retained_parse_sorted(&mut entries, other.source().len(), middle, &other);
        assert!(lookup_retained_parse(&entries, source.len(), 2, source).is_none());
        let other_hit =
            lookup_retained_parse(&entries, other.source().len(), middle, other.source()).unwrap();
        assert!(Arc::ptr_eq(&other_hit, &other));
        assert!(lookup_retained_parse(&entries, source.len(), 513, source).is_none());
        let hit = lookup_retained_parse(&entries, source.len(), middle, source).unwrap();
        assert!(Arc::ptr_eq(&hit, &unit));

        for (incoming, evicted) in [(513u64, 4u64), (1, 6), (3, 1), (1025, 3)] {
            insert_retained_parse_sorted(&mut entries, source.len(), incoming, &unit);
            assert_eq!(entries.len(), MAX_IN_PROCESS_UNITS);
            assert_eq!(entries.as_ptr(), storage);
            assert!(entries.windows(2).all(|pair| {
                compare_slot(
                    &pair[0],
                    pair[1].source_len,
                    pair[1].fingerprint,
                    pair[1].unit.source(),
                ) == Ordering::Less
            }));
            assert!(lookup_retained_parse(&entries, source.len(), incoming, source).is_some());
            assert!(lookup_retained_parse(&entries, source.len(), evicted, source).is_none());
            assert!(lookup_retained_parse(&entries, source.len(), middle, source).is_some());
        }
    }
}
