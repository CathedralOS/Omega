//! Reuse only the result of successful declaration admission. Source binding,
//! Product selection and independent dependency checks still run on every open.

// Support module for `planning::source`: content-addressed cache entry in the
// `"handoff"` lane storing a serialized `PackageBuildHandoff` prefixed with a
// 32-byte key-bound domain digest so tampered or colliding cache entries fail
// closed on `load()`.

use crate::build_evaluation_result::{ComputedBuildConfig, bundled_record::write_handoff_policy};
use build_consent::source_acquisition::bundled_store::format_hex_digest;
use package_compilation::{
    PackageBuildHandoff,
    bundled_record::{read_build_handoff, write_build_handoff},
};
use record_storage::{RecordLimits, RecordReader, RecordWriter};
use source_compiler::CoreArtifactBackend;

// @Volatile: bump `KEY` or `PAYLOAD` whenever `write_build_handoff` or
// `write_handoff_policy` changes wire layout so old cache entries cannot decode
// against a new schema.
const LANE: &str = "handoff";
const KEY: &[u8] = b"omega-admitted-handoff-v5";
const PAYLOAD: &[u8] = b"omega-admitted-handoff-payload-v2";

thread_local! {
    static HANDOFF_BYTES: std::cell::Cell<Vec<u8>> = const { std::cell::Cell::new(Vec::new()) };
}

// Take the buffer out before encoding. A nested package load cannot observe
// the outer writer, even when the backend calls back on this worker.
fn handoff_writer() -> RecordWriter {
    let bytes = HANDOFF_BYTES
        .try_with(std::cell::Cell::take)
        .unwrap_or_default();
    RecordWriter::with_buffer(RecordLimits::default(), bytes)
}

fn recycle(mut bytes: Vec<u8>) {
    // Bound only idle capacity. Larger records retain the ordinary wire limits.
    if bytes.capacity() <= 8 << 20 {
        bytes.clear();
        let _ = HANDOFF_BYTES.try_with(|slot| slot.set(bytes));
    }
}

pub(super) struct Entry<'store> {
    backend: &'store dyn CoreArtifactBackend,
    key: [u8; 32], // Domain hash binding source key, initial handoff, and Build handoff policy.
}

fn entry_key(backend: &dyn CoreArtifactBackend, source: [u8; 32], bytes: &[u8]) -> [u8; 32] {
    backend.hash_domain(
        KEY,
        &[
            backend.compiler_binary_identity().as_bytes(),
            &source,
            bytes,
        ],
    )
}

impl<'store> Entry<'store> {
    pub(super) fn new(
        backend: &'store dyn CoreArtifactBackend,
        source: [u8; 32],
        initial: &PackageBuildHandoff,
        build: &ComputedBuildConfig,
    ) -> Option<Self> {
        let mut writer = handoff_writer();
        // The initial handoff binds both profiles, package, closure, generated
        // sources, source consumption commitment and enabled unsafe atoms.
        write_build_handoff(initial, &mut writer).ok()?;
        write_handoff_policy(build, &mut writer).ok()?;
        let bytes = writer.finish();
        let key = entry_key(backend, source, &bytes);
        recycle(bytes);
        Some(Self { backend, key })
    }

    pub(super) fn load(&self) -> Option<PackageBuildHandoff> {
        let limits = RecordLimits::default();
        let bytes =
            self.backend
                .read_entry(LANE, &format_hex_digest(&self.key), limits.bytes + 32)?;
        let (digest, payload) = bytes.split_at_checked(32)?;
        if digest != self.backend.hash_domain(PAYLOAD, &[&self.key, payload]) {
            return None;
        }
        let mut reader = RecordReader::<()>::new(payload, limits).ok()?;
        let handoff = read_build_handoff(&mut reader).ok()?;
        reader.finish().ok()?;
        Some(handoff)
    }

    pub(super) fn save(&self, handoff: &PackageBuildHandoff) {
        if !self.backend.is_writable() {
            return;
        }
        let mut writer = handoff_writer();
        if write_build_handoff(handoff, &mut writer).is_err() {
            return;
        }
        let mut bytes = writer.finish();
        let digest = self.backend.hash_domain(PAYLOAD, &[&self.key, &bytes]);
        // The digest is outside the payload's byte budget. Prefix it only
        // after encoding so record offsets and bounds stay payload-relative.
        bytes.splice(..0, digest);
        self.backend
            .write_entry(LANE, &format_hex_digest(&self.key), &bytes);
        recycle(bytes);
    }
}

#[test]
fn package_writers_isolate_nested_records_and_reuse_capacity() {
    let mut outer = handoff_writer();
    outer.extend(&[7; 4096]).unwrap();
    let mut nested = handoff_writer();
    nested.push(3).unwrap();
    assert_eq!(nested.finish(), [3]);
    let bytes = outer.finish();
    assert_eq!(bytes, [7; 4096]);
    let pointer = bytes.as_ptr();
    recycle(bytes);
    let mut next = handoff_writer();
    next.push(9).unwrap();
    let bytes = next.finish();
    assert_eq!(bytes.as_ptr(), pointer);
    assert_eq!(bytes, [9]);
}

#[test]
fn handoff_cache_key_changes_with_compiler_binary_identity() {
    struct StubBackend(&'static str);

    impl CoreArtifactBackend for StubBackend {
        fn compiler_binary_identity(&self) -> &str {
            self.0
        }

        fn toolchain_identity(&self) -> Option<String> {
            None
        }

        fn is_writable(&self) -> bool {
            false
        }

        fn hash_domain(&self, domain: &[u8], segments: &[&[u8]]) -> [u8; 32] {
            let mut digest = [0u8; 32];
            let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
            for part in std::iter::once(domain).chain(segments.iter().copied()) {
                for byte in (part.len() as u64).to_le_bytes() {
                    hash ^= u64::from(byte);
                    hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
                }
                for &byte in part {
                    hash ^= u64::from(byte);
                    hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
                }
            }
            digest[..8].copy_from_slice(&hash.to_le_bytes());
            digest
        }

        fn read_entry(&self, _: &str, _: &str, _: usize) -> Option<Vec<u8>> {
            None
        }

        fn write_entry(&self, _: &str, _: &str, _: &[u8]) {}
    }

    let first = StubBackend("compiler-a");
    let second = StubBackend("compiler-b");
    let key_a = entry_key(&first, [3; 32], b"handoff");
    let key_b = entry_key(&second, [3; 32], b"handoff");
    assert_ne!(key_a, key_b);
    assert_eq!(key_a, entry_key(&first, [3; 32], b"handoff"));
    assert_ne!(key_a, entry_key(&first, [4; 32], b"handoff"));
    assert_ne!(key_a, entry_key(&first, [3; 32], b"other"));
}
