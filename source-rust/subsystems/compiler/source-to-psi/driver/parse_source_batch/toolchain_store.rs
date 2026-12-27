// In-process store of `SourceId`-independent `SourceOrigin::Toolchain` parses
// keyed by exact source length, fast non-crypto fingerprint, and exact source bytes.

use super::RetainedSourceParse;
use arena::InlineProbeTable;
use std::sync::{Arc, RwLock};

type ToolchainParses = InlineProbeTable<Arc<RetainedSourceParse>>;
static RETAINED_PARSES: RwLock<ToolchainParses> = RwLock::new(ToolchainParses::new());

pub(crate) fn clear_in_process_parses() {
    let old = std::mem::take(
        &mut *RETAINED_PARSES
            .write()
            .expect("toolchain parse store poisoned"),
    );
    drop(old);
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

fn retain_parse(entries: &mut ToolchainParses, fingerprint: u64, unit: &Arc<RetainedSourceParse>) {
    entries.insert_or_get_index(
        fingerprint,
        |entry| super::same_source(entry.source(), unit.source()),
        || Arc::clone(unit),
    );
}

pub(super) struct ParseRequest<'source> {
    pub slot: usize,  // Caller's batch index where the retained unit should be written.
    fingerprint: u64, // Fast non-crypto ordering key; hits always check exact source text equality.
    source: &'source source_files::SlabStr,
}

impl<'source> ParseRequest<'source> {
    pub(super) fn new(slot: usize, source: &'source source_files::SlabStr) -> Self {
        Self {
            slot,
            fingerprint: fast_source_fingerprint(source.as_bytes()),
            source,
        }
    }
}

pub(super) fn load_retained_parses(
    requests: &mut Vec<ParseRequest<'_>>,
    units: &mut [Option<Arc<RetainedSourceParse>>],
) {
    let entries = RETAINED_PARSES
        .read()
        .expect("toolchain parse store poisoned");
    requests.retain(|request| {
        if let Some(unit) = entries.get(request.fingerprint, |entry| {
            super::same_source(entry.source(), request.source)
        }) {
            units[request.slot] = Some(Arc::clone(unit));
            false
        } else {
            true
        }
    });
}

pub(super) fn store_retained_parses(
    requests: &[ParseRequest<'_>],
    units: &[Option<Arc<RetainedSourceParse>>],
) {
    let mut entries = RETAINED_PARSES
        .write()
        .expect("toolchain parse store poisoned");
    for request in requests {
        let unit = units[request.slot]
            .as_ref()
            .expect("one parse per toolchain miss");
        retain_parse(&mut entries, request.fingerprint, unit);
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
            source: source_files::SlabStr::from(source),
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
    fn toolchain_store_preserves_collisions_and_reuses_equal_text_after_growth() {
        let unit = Arc::new(parse_sample("data Item {}"));
        let other = Arc::new(parse_sample("data Else {}"));
        let duplicate = Arc::new(parse_sample("data Item {}"));
        let mut entries = ToolchainParses::new();
        for fingerprint in 0..1024 {
            retain_parse(&mut entries, fingerprint, &unit);
        }
        retain_parse(&mut entries, 0, &other);
        retain_parse(&mut entries, 0, &duplicate);
        assert_eq!(entries.len(), 1025);
        for expected in [&unit, &other] {
            let hit = entries
                .get(0, |entry| entry.source() == expected.source())
                .unwrap();
            assert!(Arc::ptr_eq(hit, expected));
        }
    }
}
