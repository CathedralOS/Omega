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
const KEY: &[u8] = b"omega-admitted-handoff-v4";
const PAYLOAD: &[u8] = b"omega-admitted-handoff-payload-v2";

pub(super) struct Entry<'store> {
    backend: &'store dyn CoreArtifactBackend,
    key: [u8; 32], // Domain hash binding source key, initial handoff, and Build handoff policy.
}

impl<'store> Entry<'store> {
    pub(super) fn new(
        backend: &'store dyn CoreArtifactBackend,
        source: [u8; 32],
        initial: &PackageBuildHandoff,
        build: &ComputedBuildConfig,
    ) -> Option<Self> {
        let mut writer = RecordWriter::new(RecordLimits::default());
        // The initial handoff binds both profiles, package, closure, generated
        // sources, source consumption commitment and enabled unsafe atoms.
        write_build_handoff(initial, &mut writer).ok()?;
        write_handoff_policy(build, &mut writer).ok()?;
        let key = backend.hash_domain(KEY, &[&source, &writer.finish()]);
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
        let mut writer = RecordWriter::new(RecordLimits::default());
        if write_build_handoff(handoff, &mut writer).is_err() {
            return;
        }
        let payload = writer.finish();
        let digest = self.backend.hash_domain(PAYLOAD, &[&self.key, &payload]);
        let mut bytes = Vec::with_capacity(32 + payload.len());
        bytes.extend_from_slice(&digest);
        bytes.extend_from_slice(&payload);
        self.backend
            .write_entry(LANE, &format_hex_digest(&self.key), &bytes);
    }
}
