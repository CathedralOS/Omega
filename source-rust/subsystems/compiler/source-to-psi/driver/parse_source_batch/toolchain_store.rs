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

pub(super) fn parse_key(origin: Option<SourceOrigin>, source: &str) -> Option<[u8; 32]> {
    if origin != Some(SourceOrigin::Toolchain) {
        return None;
    }
    let compiler_id = core_store::compiler_binary_identity();
    let toolchain_id = core_store::toolchain_identity()?;
    Some(core_store::hash_domain(
        KEY_DOMAIN,
        &[
            compiler_id.as_bytes(),
            toolchain_id.as_bytes(),
            source.as_bytes(),
        ],
    ))
}

pub(super) fn load_retained_parse(
    origin: Option<SourceOrigin>,
    source: &str,
) -> Option<Arc<RetainedSourceParse>> {
    let key = parse_key(origin, source)?;
    if let Ok(guard) = retained_parses().lock()
        && let Some((_, unit)) = guard.iter().find(|(entry_key, _)| *entry_key == key)
        && unit.unit.source.as_ref() == source
    {
        return Some(Arc::clone(unit));
    }
    let backend = core_store::backend()?;
    let key_hex = core_store::format_hex_digest(&key);
    let bytes = backend.read_entry("parses", &key_hex, MAXIMUM_PARSE_ENTRY_BYTES)?;
    let decoded = decode_parse_entry(&bytes, source)?;
    let shared = Arc::new(decoded);
    insert_in_process(key, Arc::clone(&shared));
    Some(shared)
}

pub(super) fn store_retained_parse(
    origin: Option<SourceOrigin>,
    source: &str,
    unit: &Arc<RetainedSourceParse>,
) {
    let Some(key) = parse_key(origin, source) else {
        return;
    };
    insert_in_process(key, Arc::clone(unit));
    let Some(backend) = core_store::backend() else {
        return;
    };
    let Some(bytes) = encode_parse_entry(unit) else {
        return;
    };
    let key_hex = core_store::format_hex_digest(&key);
    backend.write_entry("parses", &key_hex, &bytes);
}

fn insert_in_process(key: [u8; 32], unit: Arc<RetainedSourceParse>) {
    if let Ok(mut guard) = retained_parses().lock() {
        if guard.iter().any(|(entry_key, _)| *entry_key == key) {
            return;
        }
        if guard.len() >= MAX_IN_PROCESS_UNITS {
            guard.remove(0);
        }
        guard.push((key, unit));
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
