//! Persistent and in-process store of parsed `SourceOrigin::Toolchain` units.
//! `RetainedSourceParse` is `SourceId`-independent and keyed on compiler binary
//! identity, toolchain library identity, and exact source bytes.

use super::RetainedSourceParse;
use super::parsed_files::{EncodedSyntaxPayload, RetainedParseSummary};
use crate::driver::core_store;
use record_storage::RecordLimits;
use source_files::SourceOrigin;
use std::sync::{Arc, Mutex, OnceLock};

const PARSE_MAGIC: &[u8; 8] = b"OMGPSE04";
const KEY_DOMAIN: &[u8] = b"omega-toolchain-parse-key-v1";
const SUMMARY_DOMAIN: &[u8] = b"omega-toolchain-parse-summary-v1";
const PAYLOAD_DOMAIN: &[u8] = b"omega-toolchain-parse-payload-v1";
const SOURCE_DOMAIN: &[u8] = b"omega-toolchain-parse-source-v1";
const MAXIMUM_PARSE_ENTRY_BYTES: usize = 16 * 1024 * 1024;
const MAX_IN_PROCESS_UNITS: usize = 512;

static RETAINED_PARSES: OnceLock<Mutex<Vec<([u8; 32], Arc<RetainedSourceParse>)>>> =
    OnceLock::new();

fn retained_parses() -> &'static Mutex<Vec<([u8; 32], Arc<RetainedSourceParse>)>> {
    RETAINED_PARSES.get_or_init(|| Mutex::new(Vec::new()))
}

pub(crate) fn clear_in_process_parses() {
    if let Some(table) = RETAINED_PARSES.get()
        && let Ok(mut guard) = table.lock()
    {
        guard.clear();
        guard.shrink_to_fit();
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

fn insert_retained_parse_sorted(
    entries: &mut Vec<([u8; 32], Arc<RetainedSourceParse>)>,
    key: [u8; 32],
    unit: Arc<RetainedSourceParse>,
) {
    match entries.binary_search_by_key(&key, |(entry_key, _)| *entry_key) {
        Ok(_) => {}
        Err(insert_index) => {
            if entries.len() >= MAX_IN_PROCESS_UNITS {
                entries.remove(0);
                let adjusted_index = insert_index.saturating_sub(1);
                entries.insert(adjusted_index, (key, unit));
            } else {
                entries.insert(insert_index, (key, unit));
            }
        }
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
    let keyed: Vec<(usize, [u8; 32], &str)> = requests
        .iter()
        .filter(|&&(slot, origin, _)| {
            origin.is_some_and(SourceOrigin::is_toolchain) && units[slot].is_none()
        })
        .map(|&(slot, _, source)| {
            (
                slot,
                parse_key_with_identities(compiler_id, &toolchain_id, source),
                source,
            )
        })
        .collect();

    let mut disk_needed: Vec<(usize, [u8; 32], &str)> = Vec::new();
    if let Ok(guard) = retained_parses().lock() {
        for &(slot, key, source) in &keyed {
            if let Ok(entry_index) = guard.binary_search_by_key(&key, |(entry_key, _)| *entry_key)
                && guard[entry_index].1.source().as_ref() == source
            {
                units[slot] = Some(Arc::clone(&guard[entry_index].1));
            } else {
                disk_needed.push((slot, key, source));
            }
        }
    } else {
        disk_needed.extend_from_slice(&keyed);
    }

    if disk_needed.is_empty() {
        return;
    }
    let Some(backend) = core_store::backend() else {
        return;
    };
    let key_hexes: Vec<String> = disk_needed
        .iter()
        .map(|(_, key, _)| core_store::format_hex_digest(key))
        .collect();
    let raw_entries = backend.read_entries("parses", &key_hexes, MAXIMUM_PARSE_ENTRY_BYTES);
    let decoded_entries: Vec<(usize, [u8; 32], Option<RetainedSourceParse>)> =
        if disk_needed.len() > 1 && worker_budget::current_workers() > 1 {
            use worker_budget::prelude::*;
            disk_needed
                .into_par_iter()
                .zip(raw_entries.into_par_iter())
                .map(|((slot, key, source), raw)| {
                    let decoded = raw.and_then(|bytes| decode_parse_entry(&bytes, source));
                    (slot, key, decoded)
                })
                .collect()
        } else {
            disk_needed
                .into_iter()
                .zip(raw_entries)
                .map(|((slot, key, source), raw)| {
                    let decoded = raw.and_then(|bytes| decode_parse_entry(&bytes, source));
                    (slot, key, decoded)
                })
                .collect()
        };
    let mut newly_loaded = Vec::new();
    for (slot, key, decoded) in decoded_entries {
        if let Some(decoded) = decoded {
            let shared = Arc::new(decoded);
            units[slot] = Some(Arc::clone(&shared));
            newly_loaded.push((key, shared));
        }
    }
    if !newly_loaded.is_empty()
        && let Ok(mut guard) = retained_parses().lock()
    {
        for (key, unit) in newly_loaded {
            insert_retained_parse_sorted(&mut guard, key, unit);
        }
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
    if let Ok(mut guard) = retained_parses().lock() {
        for &(key, unit) in &keyed {
            insert_retained_parse_sorted(&mut guard, key, Arc::clone(unit));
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

    #[test]
    fn parse_entry_rejects_tampered_bytes_and_source_mismatch() {
        let source = "use values.omg; machine id(x: u64) -> u64 { |values|::id(x) }";
        let sources: LoadedSources = [LoadedSource {
            source_id: SourceId(0),
            path: std::path::PathBuf::from("core/sample.omg"),
            source: Arc::from(source),
            origin: Some(SourceOrigin::Toolchain),
            scope: DependencyScope::Product,
        }]
        .into_iter()
        .collect();
        let unit = SourceInput(sources)
            .into_parsed_units(&mut artifacts::compile_timings::CompileTimings::default())
            .expect("parse sample")
            .into_iter()
            .next()
            .expect("one unit");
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
