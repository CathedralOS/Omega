// In-process store of `SourceId`-independent `SourceOrigin::Toolchain` parses keyed by source-byte digest.

use super::RetainedSourceParse;
use crate::driver::core_store;
use std::sync::{Arc, RwLock};

const SOURCE_DOMAIN: &[u8] = b"omega-toolchain-parse-source-v1";
const MAX_IN_PROCESS_UNITS: usize = 512;

struct RetainedParseSlot {
    digest: [u8; 32],
    unit: Arc<RetainedSourceParse>,
}

static RETAINED_PARSES: RwLock<Vec<RetainedParseSlot>> = RwLock::new(Vec::new());

pub(crate) fn clear_in_process_parses() {
    if let Ok(mut entries) = RETAINED_PARSES.write() {
        *entries = Vec::new();
    }
}

fn lookup_retained_parse(
    entries: &[RetainedParseSlot],
    digest: &[u8; 32],
    source: &str,
) -> Option<Arc<RetainedSourceParse>> {
    let index = entries
        .binary_search_by(|entry| entry.digest.cmp(digest))
        .ok()?;
    let unit = &entries[index].unit;
    (unit.source().as_ref() == source).then(|| Arc::clone(unit))
}

fn insert_retained_parse_sorted(
    entries: &mut Vec<RetainedParseSlot>,
    digest: [u8; 32],
    unit: &Arc<RetainedSourceParse>,
) {
    let Err(insert_index) = entries.binary_search_by(|entry| entry.digest.cmp(&digest)) else {
        return;
    };
    let slot = RetainedParseSlot {
        digest,
        unit: Arc::clone(unit),
    };
    if entries.len() == MAX_IN_PROCESS_UNITS {
        // Evict the old minimum. Only entries below the new digest move.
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
    pub slot: usize,  // Caller's batch index where the retained unit should be written.
    digest: [u8; 32], // Domain-hashed over exact source bytes to index the in-process table.
    source: &'source Arc<str>,
}

impl<'source> ParseRequest<'source> {
    pub(super) fn new(slot: usize, source: &'source Arc<str>) -> Self {
        let digest = core_store::core_artifact_digest(SOURCE_DOMAIN, &[source.as_bytes()]);
        Self {
            slot,
            digest,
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
            if let Some(unit) = lookup_retained_parse(&entries, &request.digest, request.source) {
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
                insert_retained_parse_sorted(&mut guard, request.digest, unit);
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
            path: std::path::PathBuf::from("core/sample.omg"),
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
        fn digest(number: usize) -> [u8; 32] {
            let mut digest = [0; 32];
            digest[24..].copy_from_slice(&(number as u64).to_be_bytes());
            digest
        }

        let source = "data Item {}";
        let unit = Arc::new(parse_sample(source));
        let other = Arc::new(parse_sample("data Else {}"));
        let mut entries = Vec::new();
        assert!(lookup_retained_parse(&entries, &digest(2), source).is_none());
        for number in (1..=MAX_IN_PROCESS_UNITS).rev() {
            insert_retained_parse_sorted(&mut entries, digest(number * 2), &unit);
        }
        let storage = entries.as_ptr();
        let middle = digest(512);
        insert_retained_parse_sorted(&mut entries, middle, &other);
        assert!(lookup_retained_parse(&entries, &digest(2), source).is_some());
        assert!(lookup_retained_parse(&entries, &middle, "data Else {}").is_none());
        assert!(lookup_retained_parse(&entries, &digest(513), source).is_none());
        let hit = lookup_retained_parse(&entries, &middle, source).unwrap();
        assert!(Arc::ptr_eq(&hit, &unit));

        for (incoming, evicted) in [(513, 2), (1, 4), (3, 1), (1025, 3)] {
            insert_retained_parse_sorted(&mut entries, digest(incoming), &unit);
            assert_eq!(entries.len(), 512);
            assert_eq!(entries.as_ptr(), storage);
            assert!(
                entries
                    .windows(2)
                    .all(|pair| pair[0].digest < pair[1].digest)
            );
            assert!(lookup_retained_parse(&entries, &digest(incoming), source).is_some());
            assert!(lookup_retained_parse(&entries, &digest(evicted), source).is_none());
            assert!(lookup_retained_parse(&entries, &middle, source).is_some());
        }
    }
}
