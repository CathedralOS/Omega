// Registers the custody-verified local core-state and toolchain parse store
// backend with `source-compiler` under `<cache>/CathedralOS/Omega/core-state-store/v1/`.

use build_consent::source_acquisition::bundled_store::PrivateArtifactStoreRoot;
use record_storage::{Record, RecordLimits, RecordWriter};
use source_compiler::CoreArtifactBackend;
use source_compiler::representations::source_inputs::SourceMap;
use std::sync::OnceLock;
use wire::crypto::blake3::Hasher;
use worker_budget::prelude::*;

// Each verified store write otherwise walks the entire directory for eviction.
// Stage only successful, already key-bound handoffs, never live Build results.
// Readers still go through the verified store even for a repeated key.
#[derive(Default)]
pub struct HandoffWrites {
    pending: std::sync::Mutex<HandoffBatch>,
    prefix: OnceLock<Option<(SourceMap, Hasher)>>,
}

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
            .pending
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
        self.pending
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

// Only immutable catalogue coordinates are shared. Selection, roots, imports,
// policy and target remain properties of each individual handoff.
impl HandoffWrites {
    pub fn remember_catalogue(&self, catalogue: &source_compiler::CompilationSources) {
        self.prefix.get_or_init(|| {
            let files = catalogue.admission.begin_selection();
            let state = hash_coordinates(&files, 0, Hasher::new())?;
            Some((files, state))
        });
    }

    /// Continue the same byte stream only for identical admitted rows. A
    /// different fork, shorter map or replaced row takes the full path.
    pub fn coordinate_digest(&self, files: &SourceMap) -> Option<([u8; 32], usize)> {
        let (start, state) = match self.prefix.get().and_then(Option::as_ref) {
            Some((prefix, state))
                if files.len() >= prefix.len()
                    && prefix
                        .files()
                        .zip(files.files())
                        .all(|(original, current)| std::ptr::eq(original, current)) =>
            {
                (prefix.len(), state.clone())
            }
            _ => (0, Hasher::new()),
        };
        let digest = hash_coordinates(files, start, state)?.finalize();
        Some((*digest.as_bytes(), files.len() - start))
    }
}

fn hash_coordinates(files: &SourceMap, start: usize, mut state: Hasher) -> Option<Hasher> {
    let mut output = RecordWriter::new(RecordLimits::default());
    for (index, file) in files.files().enumerate().skip(start) {
        if file.source_id.0 != index {
            return None;
        }
        for path in [&file.path, &file.package_root] {
            let bytes = path.as_os_str().as_encoded_bytes();
            output.sequence(bytes.len()).ok()?;
            output.extend(bytes).ok()?;
        }
        file.origin.write(&mut output).ok()?;
        file.resolution_stratum.write(&mut output).ok()?;
        file.dependency_scope.write(&mut output).ok()?;
        file.package_identity.write(&mut output).ok()?;
        output.extend(&files.content_digest(file.source_id)?).ok()?;
    }
    state.update(&output.finish());
    Some(state)
}

#[test]
fn handoff_prefix_matches_full_encoding_and_rejects_replaced_coordinates() {
    use source_admission::{SourceOrigin, SourceResolutionStratum};
    use source_provenance::DependencyScope;

    let mut catalogue = source_compiler::CompilationSources::default();
    let mut files = catalogue.admission.begin_selection();
    let mut first = None;
    for index in 0..64 {
        let row = catalogue
            .admission
            .admit_checked_instance(
                &mut files,
                format!("/package/{index}.omg").into(),
                "machine original() {}",
                "/package".into(),
                None,
                SourceOrigin::User,
                SourceResolutionStratum::Base,
                DependencyScope::Build,
            )
            .unwrap();
        first.get_or_insert(row.source_id);
    }
    let project = HandoffWrites::default();
    project.remember_catalogue(&catalogue);
    let fresh = HandoffWrites::default();
    let compare = |map: &SourceMap, expected| {
        let (digest, encoded) = project.coordinate_digest(map).unwrap();
        assert_eq!(encoded, expected);
        assert_eq!(digest, fresh.coordinate_digest(map).unwrap().0);
        digest
    };
    compare(&files, 0);
    let mut branch = catalogue.fork();
    branch
        .admission
        .admit_checked_instance(
            &mut files,
            "/package/product.omg".into(),
            "machine product() {}",
            "/package".into(),
            None,
            SourceOrigin::User,
            SourceResolutionStratum::Base,
            DependencyScope::Product,
        )
        .unwrap();
    let original = compare(&files, 1);
    let replaced = files
        .with_replaced_sources(&[(first.unwrap(), std::sync::Arc::from("machine changed() {}"))])
        .unwrap();
    assert_ne!(original, compare(&replaced, replaced.len()));
    compare(&SourceMap::default(), 0);
}
