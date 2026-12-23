// In-process and disk-backed store of `SourceId`-independent `SourceOrigin::Toolchain` parses keyed on compiler, toolchain, and source bytes.

use super::RetainedSourceParse;
use super::parsed_files::{EncodedSyntaxPayload, RetainedParseSummary};
use crate::driver::core_store;
use record_storage::RecordLimits;
#[cfg(test)]
use source_files::SourceOrigin;
use std::sync::{Arc, Condvar, Mutex, OnceLock, RwLock};

// @Volatile: bump when `RetainedParseSummary` or `ParsedUnit` wire layout changes.
const PARSE_MAGIC: &[u8; 8] = b"OMGPSE04";
const KEY_DOMAIN: &[u8] = b"omega-toolchain-parse-key-v2";
const SUMMARY_DOMAIN: &[u8] = b"omega-toolchain-parse-summary-v1";
const PAYLOAD_DOMAIN: &[u8] = b"omega-toolchain-parse-payload-v1";
const SOURCE_DOMAIN: &[u8] = b"omega-toolchain-parse-source-v1";
const MAXIMUM_PARSE_ENTRY_BYTES: usize = 16 * 1024 * 1024;
const MAX_IN_PROCESS_UNITS: usize = 512;

struct RetainedParseSlot {
    key: [u8; 32],
    unit: Arc<RetainedSourceParse>,
}

static RETAINED_PARSES: RwLock<Vec<RetainedParseSlot>> = RwLock::new(Vec::new());

struct PendingParseWrites {
    in_flight: Mutex<usize>,
    drained: Condvar,
}

impl PendingParseWrites {
    fn new() -> Self {
        Self {
            in_flight: Mutex::new(0),
            drained: Condvar::new(),
        }
    }

    fn begin(&self) {
        let mut guard = self
            .in_flight
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        *guard += 1;
    }

    fn finish(&self) {
        let mut guard = self
            .in_flight
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        *guard = guard.saturating_sub(1);
        if *guard == 0 {
            self.drained.notify_all();
        }
    }

    fn flush(&self) {
        let mut guard = self
            .in_flight
            .lock()
            .unwrap_or_else(|poisoned| poisoned.into_inner());
        while *guard > 0 {
            guard = self
                .drained
                .wait(guard)
                .unwrap_or_else(|poisoned| poisoned.into_inner());
        }
    }
}

static PENDING_PARSE_WRITES: OnceLock<PendingParseWrites> = OnceLock::new();

fn pending_parse_writes() -> &'static PendingParseWrites {
    PENDING_PARSE_WRITES.get_or_init(PendingParseWrites::new)
}

struct PendingParseWriteGuard;

impl Drop for PendingParseWriteGuard {
    fn drop(&mut self) {
        pending_parse_writes().finish();
    }
}

fn flush_pending_parse_writes() {
    if let Some(pending) = PENDING_PARSE_WRITES.get() {
        pending.flush();
    }
}

pub(crate) fn clear_in_process_parses() {
    flush_pending_parse_writes();
    if let Ok(mut entries) = RETAINED_PARSES.write() {
        *entries = Vec::new();
    }
}

fn lookup_retained_parse(
    entries: &[RetainedParseSlot],
    key: &[u8; 32],
    source: &str,
) -> Option<Arc<RetainedSourceParse>> {
    let index = entries.binary_search_by(|entry| entry.key.cmp(key)).ok()?;
    let unit = &entries[index].unit;
    (unit.source().as_ref() == source).then(|| Arc::clone(unit))
}

fn insert_retained_parse_sorted(
    entries: &mut Vec<RetainedParseSlot>,
    key: [u8; 32],
    unit: &Arc<RetainedSourceParse>,
) {
    let Err(insert_index) = entries.binary_search_by(|entry| entry.key.cmp(&key)) else {
        return;
    };
    let slot = RetainedParseSlot {
        key,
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

// Retain both digests across misses. The summary authenticates the exact
// source digest, and the v2 cache key binds it to the compiler and library.
pub(super) struct ParseRequest<'source> {
    pub slot: usize, // Caller's batch index where the loaded unit should be written.
    key: Option<[u8; 32]>, // Bound to `(compiler_binary_identity, toolchain_identity, digest)`; populated on load.
    digest: [u8; 32], // Domain-hashed over exact source bytes to authenticate the stored summary.
    source: &'source Arc<str>,
}

impl<'source> ParseRequest<'source> {
    // Standalone parsing can reuse exact source text in this process. Only a
    // compiler- and library-bound key can be used for persistent reads or writes.
    fn memory_key(&self) -> &[u8; 32] {
        self.key.as_ref().unwrap_or(&self.digest)
    }

    pub(super) fn new(slot: usize, source: &'source Arc<str>) -> Self {
        let digest = core_store::core_artifact_digest(SOURCE_DOMAIN, &[source.as_bytes()]);
        Self {
            slot,
            key: None,
            digest,
            source,
        }
    }
}

fn decode_requested_parses(
    requests: &[ParseRequest<'_>],
    raw_entries: Vec<Option<Vec<u8>>>,
) -> Vec<(usize, RetainedParseSlot)> {
    let decode = |(request, raw): (&ParseRequest<'_>, Option<Vec<u8>>)| {
        let unit = decode_parse_entry(&raw?, request)?;
        Some((
            request.slot,
            RetainedParseSlot {
                key: request.key?,
                unit: Arc::new(unit),
            },
        ))
    };
    if requests.len() > 1 && worker_budget::current_workers() > 1 {
        use worker_budget::prelude::*;
        requests
            .par_iter()
            .zip(raw_entries.into_par_iter())
            .filter_map(decode)
            .collect()
    } else {
        requests
            .iter()
            .zip(raw_entries)
            .filter_map(decode)
            .collect()
    }
}

pub(super) fn load_retained_parses(
    disk_needed: &mut Vec<ParseRequest<'_>>,
    units: &mut [Option<Arc<RetainedSourceParse>>],
) {
    let backend = core_store::backend();
    let toolchain = backend.and_then(|store| store.toolchain_identity());
    for request in disk_needed.iter_mut() {
        request.key = toolchain.as_ref().map(|library| {
            core_store::core_artifact_digest(
                KEY_DOMAIN,
                &[
                    core_store::compiler_binary_identity().as_bytes(),
                    library.as_bytes(),
                    &request.digest,
                ],
            )
        });
    }

    // Keep misses in request order. A poisoned lock leaves every request for disk.
    if let Ok(entries) = RETAINED_PARSES.read() {
        disk_needed.retain(|request| {
            if let Some(unit) =
                lookup_retained_parse(&entries, request.memory_key(), request.source)
            {
                units[request.slot] = Some(unit);
                false
            } else {
                true
            }
        });
    }

    if disk_needed.is_empty() || toolchain.is_none() {
        return;
    }
    let Some(backend) = backend else {
        return;
    };
    let key_hexes: Vec<String> = disk_needed
        .iter()
        .map(|request| core_store::format_hex_digest(request.key.as_ref().expect("keyed request")))
        .collect();
    let raw_entries = backend.read_entries("parses", &key_hexes, MAXIMUM_PARSE_ENTRY_BYTES);
    let loaded = decode_requested_parses(disk_needed, raw_entries);
    if loaded.is_empty() {
        return;
    }
    let mut retained = RETAINED_PARSES.write().ok();
    for (slot, entry) in loaded {
        if let Some(entries) = &mut retained {
            insert_retained_parse_sorted(entries, entry.key, &entry.unit);
        }
        units[slot] = Some(entry.unit);
    }
}

fn persist_retained_parses(
    backend: &'static dyn core_store::CoreArtifactBackend,
    pending: Vec<([u8; 32], [u8; 32], Arc<RetainedSourceParse>)>,
) {
    let batch: Vec<(String, Vec<u8>)> = if pending.len() > 1 && worker_budget::current_workers() > 1
    {
        use worker_budget::prelude::*;
        pending
            .par_iter()
            .filter_map(|(key, digest, unit)| {
                let bytes = encode_parse_entry(unit, *digest)?;
                Some((core_store::format_hex_digest(key), bytes))
            })
            .collect()
    } else {
        pending
            .iter()
            .filter_map(|(key, digest, unit)| {
                let bytes = encode_parse_entry(unit, *digest)?;
                Some((core_store::format_hex_digest(key), bytes))
            })
            .collect()
    };
    if !batch.is_empty() {
        backend.write_entries("parses", &batch);
    }
}

pub(super) fn store_retained_parses(
    requests: &[ParseRequest<'_>],
    units: &[Option<Arc<RetainedSourceParse>>],
) {
    if let Ok(mut guard) = RETAINED_PARSES.write() {
        for request in requests {
            if let Some(unit) = &units[request.slot] {
                insert_retained_parse_sorted(&mut guard, *request.memory_key(), unit);
            }
        }
    }
    let Some(backend) = core_store::backend() else {
        return;
    };
    if !backend.is_writable() {
        return;
    }
    let mut pending = Vec::with_capacity(requests.len());
    for request in requests {
        if let (Some(key), Some(unit)) = (request.key, &units[request.slot]) {
            pending.push((key, request.digest, Arc::clone(unit)));
        }
    }
    if pending.is_empty() {
        return;
    }
    if worker_budget::on_budget_worker() && worker_budget::current_workers() > 1 {
        pending_parse_writes().begin();
        let spawned = std::thread::Builder::new()
            .name("omega-parse-persist".to_owned())
            .spawn(move || {
                let _guard = PendingParseWriteGuard;
                persist_retained_parses(backend, pending);
            });
        if spawned.is_err() {
            pending_parse_writes().finish();
        }
    } else {
        persist_retained_parses(backend, pending);
    }
}

fn parse_record_limits() -> RecordLimits {
    RecordLimits {
        bytes: MAXIMUM_PARSE_ENTRY_BYTES,
        elements: 2_000_000,
        depth: 512,
        ..RecordLimits::default()
    }
}

// Summary and full syntax carry separate digests so deferred cache hits that
// only read imports/summaries never hash or decode the `ParsedUnit` payload.
fn encode_parse_entry(unit: &RetainedSourceParse, source_digest: [u8; 32]) -> Option<Vec<u8>> {
    let summary = unit.compute_summary()?;
    let summary_bytes =
        record_storage::encode(&(source_digest, summary), parse_record_limits()).ok()?;
    let summary_digest = core_store::core_artifact_digest(SUMMARY_DOMAIN, &[&summary_bytes]);
    let summary_len = u32::try_from(summary_bytes.len()).ok()?;

    let parsed = unit.parsed_unit().ok()?;
    let syntax_bytes = record_storage::encode(parsed, parse_record_limits()).ok()?;
    let syntax_digest = core_store::core_artifact_digest(PAYLOAD_DOMAIN, &[&syntax_bytes]);

    let mut out = Vec::with_capacity(
        PARSE_MAGIC.len() + 32 + 4 + summary_bytes.len() + 32 + syntax_bytes.len(),
    );
    out.extend_from_slice(PARSE_MAGIC);
    out.extend_from_slice(&summary_digest);
    out.extend_from_slice(&summary_len.to_le_bytes());
    out.extend_from_slice(&summary_bytes);
    out.extend_from_slice(&syntax_digest);
    out.extend_from_slice(&syntax_bytes);
    Some(out)
}

fn decode_parse_entry(bytes: &[u8], request: &ParseRequest<'_>) -> Option<RetainedSourceParse> {
    let prefix_len = PARSE_MAGIC.len() + 32 + 4;
    if bytes.len() < prefix_len || &bytes[..PARSE_MAGIC.len()] != PARSE_MAGIC {
        return None;
    }
    let stored_summary_digest = &bytes[PARSE_MAGIC.len()..PARSE_MAGIC.len() + 32];
    let summary_len =
        u32::from_le_bytes(bytes[PARSE_MAGIC.len() + 32..prefix_len].try_into().ok()?) as usize;
    let summary_end = prefix_len.checked_add(summary_len)?;
    let syntax_digest_end = summary_end.checked_add(32)?;
    if bytes.len() < syntax_digest_end {
        return None;
    }
    let summary_bytes = &bytes[prefix_len..summary_end];
    let actual_summary_digest = core_store::core_artifact_digest(SUMMARY_DOMAIN, &[summary_bytes]);
    if stored_summary_digest != actual_summary_digest {
        return None;
    }
    let (stored_source_digest, summary): ([u8; 32], RetainedParseSummary) =
        record_storage::decode(summary_bytes, parse_record_limits()).ok()?;
    if stored_source_digest != request.digest {
        return None;
    }
    let mut syntax_digest = [0u8; 32];
    syntax_digest.copy_from_slice(&bytes[summary_end..syntax_digest_end]);
    let syntax_bytes: Arc<[u8]> = Arc::from(&bytes[syntax_digest_end..]);
    Some(RetainedSourceParse::from_summary_and_encoded(
        Arc::clone(request.source),
        summary,
        EncodedSyntaxPayload {
            digest: syntax_digest,
            bytes: syntax_bytes,
        },
    ))
}

pub(super) fn decode_syntax_payload(
    payload: &EncodedSyntaxPayload,
    expected_source: &str,
) -> Option<syntax_trees::ParsedUnit> {
    let actual_digest = core_store::core_artifact_digest(PAYLOAD_DOMAIN, &[&payload.bytes]);
    if payload.digest != actual_digest {
        return None;
    }
    let decoded: syntax_trees::ParsedUnit =
        record_storage::decode(&payload.bytes, parse_record_limits()).ok()?;
    (decoded.source.as_ref() == expected_source).then_some(decoded)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::SourceInput;
    use source_files::{DependencyScope, LoadedSource, LoadedSources};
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
        fn key(number: usize) -> [u8; 32] {
            let mut key = [0; 32];
            key[24..].copy_from_slice(&(number as u64).to_be_bytes());
            key
        }

        let source = "data Item {}";
        let unit = Arc::new(parse_sample(source));
        let other = Arc::new(parse_sample("data Else {}"));
        let mut entries = Vec::new();
        assert!(lookup_retained_parse(&entries, &key(2), source).is_none());
        for number in (1..=MAX_IN_PROCESS_UNITS).rev() {
            insert_retained_parse_sorted(&mut entries, key(number * 2), &unit);
        }
        let storage = entries.as_ptr();
        let middle = key(512);
        insert_retained_parse_sorted(&mut entries, middle, &other);
        assert!(lookup_retained_parse(&entries, &key(2), source).is_some());
        assert!(lookup_retained_parse(&entries, &middle, "data Else {}").is_none());
        assert!(lookup_retained_parse(&entries, &key(513), source).is_none());
        let hit = lookup_retained_parse(&entries, &middle, source).unwrap();
        assert!(Arc::ptr_eq(&hit, &unit));

        for (incoming, evicted) in [(513, 2), (1, 4), (3, 1), (1025, 3)] {
            insert_retained_parse_sorted(&mut entries, key(incoming), &unit);
            assert_eq!(entries.len(), 512);
            assert_eq!(entries.as_ptr(), storage);
            assert!(entries.windows(2).all(|pair| pair[0].key < pair[1].key));
            assert!(lookup_retained_parse(&entries, &key(incoming), source).is_some());
            assert!(lookup_retained_parse(&entries, &key(evicted), source).is_none());
            assert!(lookup_retained_parse(&entries, &middle, source).is_some());
        }
    }

    #[test]
    fn decoded_hits_keep_request_order_across_misses_and_source_mismatches() {
        let source = "data Item {}";
        let text = Arc::from(source);
        let other = Arc::from("data Else {}");
        let bytes =
            encode_parse_entry(&parse_sample(source), ParseRequest::new(0, &text).digest).unwrap();
        for workers in [1, 4] {
            let budget = worker_budget::ExecutionBudget::with_workers(workers).unwrap();
            let hits = budget.run(|| {
                let requests =
                    [(7, &text), (3, &text), (4, &other), (2, &text)].map(|(slot, source)| {
                        ParseRequest {
                            key: Some([slot as u8; 32]),
                            ..ParseRequest::new(slot, source)
                        }
                    });
                let raw = vec![
                    Some(bytes.clone()),
                    None,
                    Some(bytes.clone()),
                    Some(bytes.clone()),
                ];
                decode_requested_parses(&requests, raw)
            });
            assert_eq!(hits.len(), 2);
            for ((slot, entry), expected) in hits.iter().zip([7, 2]) {
                assert_eq!(*slot, expected);
                assert_eq!(entry.key, [expected as u8; 32]);
                assert_eq!(entry.unit.source().as_ref(), source);
            }
        }
    }

    #[test]
    fn parse_entry_rejects_tampered_bytes_and_source_mismatch() {
        let source = "use values.omg; machine id(x: u64) -> u64 { |values|::id(x) }";
        let unit = parse_sample(source);
        let request = ParseRequest::new(0, unit.source());
        let bytes = encode_parse_entry(&unit, request.digest).expect("encode");
        let loaded = decode_parse_entry(&bytes, &request).expect("decode valid entry");
        assert!(Arc::ptr_eq(loaded.source(), unit.source()));
        let import = &loaded.summary().unwrap().imports[0];
        assert!(import.requires_build_binding());
        assert!(!import.used_in_declaration_query(DependencyScope::Product));
        let parsed = loaded.parsed_unit().unwrap();
        let syntax_trees::item::Item::Use(item) = parsed.syntax.root_item(parsed.root_items()[0])
        else {
            panic!("expected values import");
        };
        assert_eq!(
            parsed.syntax.items.file_qualifiers(item.qualifiers),
            import.qualifiers.as_ref()
        );

        let mut previous = bytes.clone();
        previous[..PARSE_MAGIC.len()].copy_from_slice(b"OMGPSE03");
        assert!(decode_parse_entry(&previous, &request).is_none());
        assert!(
            decode_parse_entry(
                &bytes,
                &ParseRequest::new(
                    0,
                    &Arc::from("use values.omg; machine id(x: u64) -> u64 { |values|::id(x + 1) }")
                )
            )
            .is_none()
        );

        let mut tampered_summary = bytes.clone();
        let summary_byte = PARSE_MAGIC.len() + 32 + 4;
        tampered_summary[summary_byte] ^= 0xff;
        assert!(decode_parse_entry(&tampered_summary, &request).is_none());

        let mut tampered_syntax = bytes;
        let last = tampered_syntax.len() - 1;
        tampered_syntax[last] ^= 0xff;
        let deferred = decode_parse_entry(&tampered_syntax, &request)
            .expect("summary still valid before syntax materialization");
        assert!(deferred.parsed_unit().is_err());
    }

    #[test]
    fn pending_parse_writes_barrier_waits_for_background_workers() {
        let tracker = PendingParseWrites::new();
        let completed = std::sync::atomic::AtomicBool::new(false);
        tracker.begin();
        std::thread::scope(|scope| {
            scope.spawn(|| {
                std::thread::sleep(std::time::Duration::from_millis(10));
                completed.store(true, std::sync::atomic::Ordering::Release);
                tracker.finish();
            });
            tracker.flush();
            assert!(completed.load(std::sync::atomic::Ordering::Acquire));
        });
    }

    #[test]
    fn parallel_eager_adoption_decodes_encoded_retained_parses_identically() {
        let budget = worker_budget::ExecutionBudget::with_workers(4).unwrap();
        let texts: Vec<Arc<str>> = (0..16)
            .map(|index| Arc::from(format!("data Unit{index} {{ value: u64 }}")))
            .collect();
        let encoded_units: Vec<Option<Arc<RetainedSourceParse>>> = texts
            .iter()
            .enumerate()
            .map(|(index, text)| {
                let parsed = parse_sample(text);
                let request = ParseRequest::new(index, text);
                let bytes = encode_parse_entry(&parsed, request.digest).expect("encode");
                let decoded = decode_parse_entry(&bytes, &request).expect("decode");
                assert!(!decoded.is_decoded());
                Some(Arc::new(decoded))
            })
            .collect();
        let make_loaded = || -> LoadedSources {
            texts
                .iter()
                .enumerate()
                .map(|(index, text)| LoadedSource {
                    source_id: SourceId(index),
                    path: std::path::PathBuf::from(format!("core/unit_{index}.omg")),
                    source: Arc::clone(text),
                    origin: Some(SourceOrigin::Toolchain),
                    scope: DependencyScope::Product,
                })
                .collect()
        };
        let mut expected = crate::SourceSyntax::default();
        SourceInput(make_loaded())
            .append(
                &mut expected,
                &mut artifacts::compile_timings::CompileTimings::default(),
            )
            .unwrap();
        let mut actual = crate::SourceSyntax::default();
        budget.run(|| {
            SourceInput(make_loaded())
                .append_reusing_arcs_eager(
                    Arc::make_mut(&mut actual.trees),
                    &mut artifacts::compile_timings::CompileTimings::default(),
                    encoded_units,
                )
                .unwrap()
        });
        assert_eq!(
            actual.trees.root_item_count(),
            expected.trees.root_item_count()
        );
    }
}
