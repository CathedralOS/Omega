// Registers the custody-verified local core-state and toolchain parse store
// backend with `source-compiler` under `<cache>/CathedralOS/Omega/core-state-store/v1/`.

use build_consent::source_acquisition::bundled_store::PrivateArtifactStoreRoot;
use source_compiler::CoreArtifactBackend;
use std::sync::OnceLock;
use worker_budget::prelude::*;

// Each verified store write otherwise walks the entire directory for eviction.
// Stage only successful, already key-bound handoffs, never live Build results.
// Readers still go through the verified store even for a repeated key.
#[derive(Default)]
pub struct HandoffWrites(std::sync::Mutex<HandoffBatch>);

#[derive(Default)]
struct HandoffBatch {
    entries: Vec<(String, Vec<u8>)>,
    bytes: usize,
}

impl HandoffBatch {
    fn push(&mut self, key: String, bytes: Vec<u8>) -> Option<Self> {
        self.bytes += bytes.capacity();
        self.entries.push((key, bytes));
        // Limit retained allocations across large dependency graphs.
        (self.bytes >= 8 << 20).then(|| std::mem::take(self))
    }

    fn publish(&self) {
        if !self.entries.is_empty()
            && let Some(backend) = source_compiler::core_artifact_backend()
        {
            backend.write_entries("handoff", &self.entries);
        }
    }
}

impl HandoffWrites {
    pub fn submit(&self, key: String, bytes: Vec<u8>) {
        let full = self
            .0
            .lock()
            .unwrap_or_else(|error| error.into_inner())
            .push(key, bytes);
        // Never hold the batch lock during verified filesystem operations.
        if let Some(batch) = full {
            batch.publish();
        }
    }
}

impl Drop for HandoffWrites {
    fn drop(&mut self) {
        self.0
            .get_mut()
            .unwrap_or_else(|error| error.into_inner())
            .publish();
    }
}

#[test]
fn handoff_batch_drains_complete_entries_at_the_allocation_limit() {
    let mut pending = HandoffBatch::default();
    assert!(pending.push("one".into(), vec![1, 2]).is_none());
    let mut large = Vec::with_capacity(8 << 20);
    large.push(3);
    let full = pending.push("two".into(), large).unwrap();
    assert_eq!(
        full.entries,
        [("one".into(), vec![1, 2]), ("two".into(), vec![3])]
    );
    assert!(pending.entries.is_empty());
    assert_eq!(pending.bytes, 0);
}

struct PackageCoreArtifactBackend {
    toolchain_digest: OnceLock<Option<String>>, // Lazily initialized once the toolchain library root is confirmed.
    store_root: OnceLock<Option<PrivateArtifactStoreRoot>>, // Lazily opened; `None` degrades cleanly to an uncached run.
}

impl PackageCoreArtifactBackend {
    fn store_root(&self) -> Option<&PrivateArtifactStoreRoot> {
        self.store_root
            .get_or_init(|| PrivateArtifactStoreRoot::open_core_state_v1().ok())
            .as_ref()
    }
}

impl CoreArtifactBackend for PackageCoreArtifactBackend {
    fn toolchain_identity(&self) -> Option<String> {
        self.toolchain_digest
            .get_or_init(|| {
                // Every `parses`, `core`, and `base` key already hashes the exact
                // bytes of every participating source file plus `compiler_identity`.
                // Release builds additionally carry the pinned distribution digest;
                // development builds avoid walking and hashing unrelated `source/library`
                // packages on every invocation while still confirming the library root.
                crate::source::toolchain_library::root().ok()?;
                Some(
                    option_env!("OMEGA_RELEASE_LIBRARY_SHA256")
                        .unwrap_or("content-addressed")
                        .to_owned(),
                )
            })
            .clone()
    }

    fn is_writable(&self) -> bool {
        self.store_root().is_some()
    }

    fn read_entry(&self, sublane: &str, key_hex: &str, maximum_bytes: usize) -> Option<Vec<u8>> {
        let root = self.store_root()?;
        let entry_name = format!("{sublane}-{key_hex}.bin");
        root.read_verified_entry(&entry_name, maximum_bytes).ok()?
    }

    fn write_entry(&self, sublane: &str, key_hex: &str, bytes: &[u8]) {
        let Some(root) = self.store_root() else {
            return;
        };
        let entry_name = format!("{sublane}-{key_hex}.bin");
        let _ = root.write_verified_entry(&entry_name, bytes);
    }

    fn read_entries(
        &self,
        sublane: &str,
        key_hexes: &[String],
        maximum_bytes: usize,
    ) -> Vec<Option<Vec<u8>>> {
        if key_hexes.is_empty() {
            return Vec::new();
        }
        let Some(root) = self.store_root() else {
            return vec![None; key_hexes.len()];
        };
        let read_one = |key_hex: &String| {
            let entry_name = format!("{sublane}-{key_hex}.bin");
            root.read_verified_entry(&entry_name, maximum_bytes)
                .ok()
                .flatten()
        };
        if key_hexes.len() > 1 && worker_budget::current_workers() > 1 {
            key_hexes.par_iter().map(read_one).collect()
        } else {
            key_hexes.iter().map(read_one).collect()
        }
    }

    fn write_entries(&self, sublane: &str, entries: &[(String, Vec<u8>)]) {
        if entries.is_empty() {
            return;
        }
        let Some(root) = self.store_root() else {
            return;
        };
        let named: Vec<(String, &[u8])> = entries
            .iter()
            .map(|(key_hex, bytes)| (format!("{sublane}-{key_hex}.bin"), bytes.as_slice()))
            .collect();
        root.write_verified_entries(named.iter().map(|(name, bytes)| (name.as_str(), *bytes)));
    }
}

static BACKEND_INSTANCE: OnceLock<PackageCoreArtifactBackend> = OnceLock::new();

pub(crate) fn ensure_registered() {
    let instance = BACKEND_INSTANCE.get_or_init(|| PackageCoreArtifactBackend {
        toolchain_digest: OnceLock::new(),
        store_root: OnceLock::new(),
    });
    source_compiler::register_core_artifact_backend(instance);
}
