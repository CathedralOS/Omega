//! Persistent and in-process store of parsed `SourceOrigin::Toolchain` units.
//! `RetainedSourceParse` is `SourceId`-independent and keyed on compiler binary
//! identity, toolchain library identity, and exact source bytes.

use super::RetainedSourceParse;
use crate::driver::core_store;
use record_storage::RecordLimits;
use source_files::SourceOrigin;
use std::sync::{Arc, Mutex, OnceLock};

const PARSE_MAGIC: &[u8; 8] = b"OMGPSE01";
const KEY_DOMAIN: &[u8] = b"omega-toolchain-parse-key-v1";
const PAYLOAD_DOMAIN: &[u8] = b"omega-toolchain-parse-payload-v1";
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

pub(super) fn load_retained_parses(
    requests: &[(usize, Option<SourceOrigin>, &str)],
    units: &mut [Option<Arc<RetainedSourceParse>>],
) {
    let toolchain_positions: Vec<(usize, &str)> = requests
        .iter()
        .filter_map(|&(slot, origin, source)| {
            (origin == Some(SourceOrigin::Toolchain) && units[slot].is_none())
                .then_some((slot, source))
        })
        .collect();
    if toolchain_positions.is_empty() {
        return;
    }
    let compiler_id = core_store::compiler_binary_identity();
    let Some(toolchain_id) = core_store::toolchain_identity() else {
        return;
    };
    let keyed: Vec<(usize, [u8; 32], &str)> = toolchain_positions
        .into_iter()
        .map(|(slot, source)| {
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
            if let Some((_, unit)) = guard.iter().find(|(entry_key, _)| *entry_key == key)
                && unit.unit.source.as_ref() == source
            {
                units[slot] = Some(Arc::clone(unit));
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
            if guard.iter().any(|(entry_key, _)| *entry_key == key) {
                continue;
            }
            if guard.len() >= MAX_IN_PROCESS_UNITS {
                guard.remove(0);
            }
            guard.push((key, unit));
        }
    }
}

pub(super) fn store_retained_parses(
    items: &[(Option<SourceOrigin>, &str, &Arc<RetainedSourceParse>)],
) {
    let toolchain_items: Vec<(&str, &Arc<RetainedSourceParse>)> = items
        .iter()
        .filter_map(|&(origin, source, unit)| {
            (origin == Some(SourceOrigin::Toolchain)).then_some((source, unit))
        })
        .collect();
    if toolchain_items.is_empty() {
        return;
    }
    let compiler_id = core_store::compiler_binary_identity();
    let Some(toolchain_id) = core_store::toolchain_identity() else {
        return;
    };
    let keyed: Vec<([u8; 32], &Arc<RetainedSourceParse>)> = toolchain_items
        .into_iter()
        .map(|(source, unit)| {
            (
                parse_key_with_identities(compiler_id, &toolchain_id, source),
                unit,
            )
        })
        .collect();
    if let Ok(mut guard) = retained_parses().lock() {
        for &(key, unit) in &keyed {
            if guard.iter().any(|(entry_key, _)| *entry_key == key) {
                continue;
            }
            if guard.len() >= MAX_IN_PROCESS_UNITS {
                guard.remove(0);
            }
            guard.push((key, Arc::clone(unit)));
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
    let payload = record_storage::encode(unit, parse_record_limits()).ok()?;
    let digest = core_store::hash_domain(PAYLOAD_DOMAIN, &[&payload]);
    let mut out = Vec::with_capacity(PARSE_MAGIC.len() + digest.len() + payload.len());
    out.extend_from_slice(PARSE_MAGIC);
    out.extend_from_slice(&digest);
    out.extend_from_slice(&payload);
    Some(out)
}

fn decode_parse_entry(bytes: &[u8], expected_source: &str) -> Option<RetainedSourceParse> {
    let header_len = PARSE_MAGIC.len() + 32;
    if bytes.len() < header_len || &bytes[..PARSE_MAGIC.len()] != PARSE_MAGIC {
        return None;
    }
    let stored_digest = &bytes[PARSE_MAGIC.len()..header_len];
    let payload = &bytes[header_len..];
    let actual_digest = core_store::hash_domain(PAYLOAD_DOMAIN, &[payload]);
    if stored_digest != actual_digest {
        return None;
    }
    let decoded: RetainedSourceParse =
        record_storage::decode(payload, parse_record_limits()).ok()?;
    (decoded.unit.source.as_ref() == expected_source).then_some(decoded)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::SourceInput;
    use source_files::{DependencyScope, LoadedSource, LoadedSources};
    use source_text::SourceId;

    #[test]
    fn parse_entry_rejects_tampered_bytes_and_source_mismatch() {
        let sources: LoadedSources = [LoadedSource {
            source_id: SourceId(0),
            path: std::path::PathBuf::from("core/sample.omg"),
            source: Arc::from("machine id(x: u64) -> u64 { x }"),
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
        let mut bytes = encode_parse_entry(&unit).expect("encode");
        assert!(decode_parse_entry(&bytes, "machine id(x: u64) -> u64 { x }").is_some());
        assert!(decode_parse_entry(&bytes, "machine id(x: u64) -> u64 { x + 1 }").is_none());
        let last = bytes.len() - 1;
        bytes[last] ^= 0xff;
        assert!(decode_parse_entry(&bytes, "machine id(x: u64) -> u64 { x }").is_none());
    }
}
