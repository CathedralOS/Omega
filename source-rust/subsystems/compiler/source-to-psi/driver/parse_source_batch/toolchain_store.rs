//! Persistent and in-process store of parsed `SourceOrigin::Toolchain` units.
//! `RetainedSourceParse` is `SourceId`-independent and keyed on compiler binary
//! identity, toolchain library identity, and exact source bytes.

use super::RetainedSourceParse;
use super::parsed_files::{EncodedSyntaxPayload, RetainedParseSummary};
use crate::driver::core_store;
use record_storage::RecordLimits;
use source_files::SourceOrigin;
use std::sync::{Arc, Mutex};

const PARSE_MAGIC: &[u8; 8] = b"OMGPSE04";
const KEY_DOMAIN: &[u8] = b"omega-toolchain-parse-key-v1";
const SUMMARY_DOMAIN: &[u8] = b"omega-toolchain-parse-summary-v1";
const PAYLOAD_DOMAIN: &[u8] = b"omega-toolchain-parse-payload-v1";
const SOURCE_DOMAIN: &[u8] = b"omega-toolchain-parse-source-v1";
const MAXIMUM_PARSE_ENTRY_BYTES: usize = 16 * 1024 * 1024;
const MAX_IN_PROCESS_UNITS: usize = 512;

struct RetainedParseSlot {
    key: [u8; 32],
    unit: Arc<RetainedSourceParse>,
}

static RETAINED_PARSES: Mutex<Vec<RetainedParseSlot>> = Mutex::new(Vec::new());

pub(crate) fn clear_in_process_parses() {
    if let Ok(mut entries) = RETAINED_PARSES.lock() {
        *entries = Vec::new();
    }
}

fn parse_key_with_identities(compiler_id: &str, toolchain_id: &str, source: &str) -> [u8; 32] {
    core_store::hash_domain(
        KEY_DOMAIN,
        &[
            compiler_id.as_bytes(),
            toolchain_id.as_bytes(),
            source.as_bytes(),
        ],
    )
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

struct ParseRequest<'source> {
    slot: usize,
    key: [u8; 32],
    source: &'source str,
}

fn decode_requested_parses(
    requests: Vec<ParseRequest<'_>>,
    raw_entries: Vec<Option<Vec<u8>>>,
) -> Vec<(usize, RetainedParseSlot)> {
    let decode = |(request, raw): (ParseRequest<'_>, Option<Vec<u8>>)| {
        let unit = decode_parse_entry(&raw?, request.source)?;
        Some((
            request.slot,
            RetainedParseSlot {
                key: request.key,
                unit: Arc::new(unit),
            },
        ))
    };
    if requests.len() > 1 && worker_budget::current_workers() > 1 {
        use worker_budget::prelude::*;
        requests
            .into_par_iter()
            .zip(raw_entries.into_par_iter())
            .filter_map(decode)
            .collect()
    } else {
        requests
            .into_iter()
            .zip(raw_entries)
            .filter_map(decode)
            .collect()
    }
}

pub(super) fn load_retained_parses(
    requests: &[(usize, Option<SourceOrigin>, &str)],
    units: &mut [Option<Arc<RetainedSourceParse>>],
) {
    let has_toolchain = requests.iter().any(|&(slot, origin, _)| {
        origin.is_some_and(SourceOrigin::is_toolchain) && units[slot].is_none()
    });
    if !has_toolchain {
        return;
    }
    let compiler_id = core_store::compiler_binary_identity();
    let Some(toolchain_id) = core_store::toolchain_identity() else {
        return;
    };
    let mut disk_needed: Vec<_> = requests
        .iter()
        .filter(|&&(slot, origin, _)| {
            origin.is_some_and(SourceOrigin::is_toolchain) && units[slot].is_none()
        })
        .map(|&(slot, _, source)| ParseRequest {
            slot,
            key: parse_key_with_identities(compiler_id, &toolchain_id, source),
            source,
        })
        .collect();

    // Keep misses in request order. A poisoned lock leaves every request for disk.
    if let Ok(entries) = RETAINED_PARSES.lock() {
        disk_needed.retain(|request| {
            if let Some(unit) = lookup_retained_parse(&entries, &request.key, request.source) {
                units[request.slot] = Some(unit);
                false
            } else {
                true
            }
        });
    }

    if disk_needed.is_empty() {
        return;
    }
    let Some(backend) = core_store::backend() else {
        return;
    };
    let key_hexes: Vec<String> = disk_needed
        .iter()
        .map(|request| core_store::format_hex_digest(&request.key))
        .collect();
    let raw_entries = backend.read_entries("parses", &key_hexes, MAXIMUM_PARSE_ENTRY_BYTES);
    let loaded = decode_requested_parses(disk_needed, raw_entries);
    if loaded.is_empty() {
        return;
    }
    let mut cache = RETAINED_PARSES.lock().ok();
    for (slot, entry) in loaded {
        if let Some(entries) = &mut cache {
            insert_retained_parse_sorted(entries, entry.key, &entry.unit);
        }
        units[slot] = Some(entry.unit);
    }
}

pub(super) fn store_retained_parses(
    items: &[(Option<SourceOrigin>, &str, &Arc<RetainedSourceParse>)],
) {
    let has_toolchain = items
        .iter()
        .any(|&(origin, _, _)| origin.is_some_and(SourceOrigin::is_toolchain));
    if !has_toolchain {
        return;
    }
    let compiler_id = core_store::compiler_binary_identity();
    let Some(toolchain_id) = core_store::toolchain_identity() else {
        return;
    };
    let keyed: Vec<([u8; 32], &Arc<RetainedSourceParse>)> = items
        .iter()
        .filter(|&&(origin, _, _)| origin.is_some_and(SourceOrigin::is_toolchain))
        .map(|&(_, source, unit)| {
            (
                parse_key_with_identities(compiler_id, &toolchain_id, source),
                unit,
            )
        })
        .collect();
    if let Ok(mut guard) = RETAINED_PARSES.lock() {
        for &(key, unit) in &keyed {
            insert_retained_parse_sorted(&mut guard, key, unit);
        }
    }
    let Some(backend) = core_store::backend() else {
        return;
    };
    let mut batch = Vec::with_capacity(keyed.len());
    for (key, unit) in keyed {
        if let Some(bytes) = encode_parse_entry(unit) {
            batch.push((core_store::format_hex_digest(&key), bytes));
        }
    }
    backend.write_entries("parses", &batch);
}

fn parse_record_limits() -> RecordLimits {
    RecordLimits {
        bytes: MAXIMUM_PARSE_ENTRY_BYTES,
        elements: 2_000_000,
        depth: 512,
        ..RecordLimits::default()
    }
}

fn encode_parse_entry(unit: &RetainedSourceParse) -> Option<Vec<u8>> {
    let summary = unit.compute_summary()?;
    let source_digest = core_store::hash_domain(SOURCE_DOMAIN, &[unit.source().as_bytes()]);
    let summary_bytes =
        record_storage::encode(&(source_digest, summary), parse_record_limits()).ok()?;
    let summary_digest = core_store::hash_domain(SUMMARY_DOMAIN, &[&summary_bytes]);
    let summary_len = u32::try_from(summary_bytes.len()).ok()?;

    let parsed = unit.parsed_unit().ok()?;
    let syntax_bytes = record_storage::encode(parsed, parse_record_limits()).ok()?;
    let syntax_digest = core_store::hash_domain(PAYLOAD_DOMAIN, &[&syntax_bytes]);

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

fn decode_parse_entry(bytes: &[u8], expected_source: &str) -> Option<RetainedSourceParse> {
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
    let actual_summary_digest = core_store::hash_domain(SUMMARY_DOMAIN, &[summary_bytes]);
    if stored_summary_digest != actual_summary_digest {
        return None;
    }
    let (stored_source_digest, summary): ([u8; 32], RetainedParseSummary) =
        record_storage::decode(summary_bytes, parse_record_limits()).ok()?;
    let expected_source_digest =
        core_store::hash_domain(SOURCE_DOMAIN, &[expected_source.as_bytes()]);
    if stored_source_digest != expected_source_digest {
        return None;
    }
    let mut syntax_digest = [0u8; 32];
    syntax_digest.copy_from_slice(&bytes[summary_end..syntax_digest_end]);
    let syntax_bytes: Arc<[u8]> = Arc::from(&bytes[syntax_digest_end..]);
    Some(RetainedSourceParse::from_summary_and_encoded(
        Arc::from(expected_source),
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
    let actual_digest = core_store::hash_domain(PAYLOAD_DOMAIN, &[&payload.bytes]);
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
        let bytes = encode_parse_entry(&parse_sample(source)).unwrap();
        for workers in [1, 4] {
            let budget = worker_budget::ExecutionBudget::with_workers(workers).unwrap();
            let hits = budget.run(|| {
                let requests = [(7, source), (3, source), (4, "data Else {}"), (2, source)].map(
                    |(slot, source)| ParseRequest {
                        slot,
                        key: [slot as u8; 32],
                        source,
                    },
                );
                let raw = vec![
                    Some(bytes.clone()),
                    None,
                    Some(bytes.clone()),
                    Some(bytes.clone()),
                ];
                decode_requested_parses(requests.into(), raw)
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
        let bytes = encode_parse_entry(&unit).expect("encode");
        let loaded = decode_parse_entry(&bytes, source).expect("decode valid entry");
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
        assert!(decode_parse_entry(&previous, source).is_none());
        assert!(
            decode_parse_entry(
                &bytes,
                "use values.omg; machine id(x: u64) -> u64 { |values|::id(x + 1) }"
            )
            .is_none()
        );

        let mut tampered_summary = bytes.clone();
        let summary_byte = PARSE_MAGIC.len() + 32 + 4;
        tampered_summary[summary_byte] ^= 0xff;
        assert!(decode_parse_entry(&tampered_summary, source).is_none());

        let mut tampered_syntax = bytes;
        let last = tampered_syntax.len() - 1;
        tampered_syntax[last] ^= 0xff;
        let deferred = decode_parse_entry(&tampered_syntax, source)
            .expect("summary still valid before syntax materialization");
        assert!(deferred.parsed_unit().is_err());
    }
}
