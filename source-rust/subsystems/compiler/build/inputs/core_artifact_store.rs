//! Registers the custody-verified core state and toolchain parse store backend
//! with `source-compiler` under `<cache>/CathedralOS/Omega/core-state-store/v1/`.

use build_consent::source_acquisition::bundled_store::{
    DomainSha256, PrivateArtifactStoreRoot, format_hex_digest,
};
use source_compiler::CoreArtifactBackend;
use std::sync::OnceLock;

struct PackageCoreArtifactBackend {
    compiler_identity: String,
    toolchain_digest: OnceLock<Option<String>>,
}

impl CoreArtifactBackend for PackageCoreArtifactBackend {
    fn compiler_binary_identity(&self) -> &str {
        &self.compiler_identity
    }

    fn toolchain_identity(&self) -> Option<String> {
        self.toolchain_digest
            .get_or_init(|| crate::source::toolchain_library::identity().ok())
            .clone()
    }

    fn hash_domain(&self, domain: &[u8], segments: &[&[u8]]) -> [u8; 32] {
        let mut hasher = DomainSha256::new(domain);
        for segment in segments {
            hasher.update_bytes(segment);
        }
        hasher.finish()
    }

    fn read_entry(&self, sublane: &str, key_hex: &str, maximum_bytes: usize) -> Option<Vec<u8>> {
        let root = PrivateArtifactStoreRoot::open_core_state_v1().ok()?;
        let entry_name = format!("{sublane}-{key_hex}.bin");
        root.read_verified_entry(&entry_name, maximum_bytes).ok()?
    }

    fn write_entry(&self, sublane: &str, key_hex: &str, bytes: &[u8]) {
        let Ok(root) = PrivateArtifactStoreRoot::open_core_state_v1() else {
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
        let Ok(root) = PrivateArtifactStoreRoot::open_core_state_v1() else {
            return vec![None; key_hexes.len()];
        };
        key_hexes
            .iter()
            .map(|key_hex| {
                let entry_name = format!("{sublane}-{key_hex}.bin");
                root.read_verified_entry(&entry_name, maximum_bytes)
                    .ok()
                    .flatten()
            })
            .collect()
    }

    fn write_entries(&self, sublane: &str, entries: &[(String, Vec<u8>)]) {
        if entries.is_empty() {
            return;
        }
        let Ok(root) = PrivateArtifactStoreRoot::open_core_state_v1() else {
            return;
        };
        for (key_hex, bytes) in entries {
            let entry_name = format!("{sublane}-{key_hex}.bin");
            let _ = root.write_verified_entry(&entry_name, bytes);
        }
    }
}

static BACKEND_INSTANCE: OnceLock<PackageCoreArtifactBackend> = OnceLock::new();

pub(crate) fn ensure_registered() {
    let instance = BACKEND_INSTANCE.get_or_init(|| PackageCoreArtifactBackend {
        compiler_identity: format!(
            "{}-{}-{}",
            format_hex_digest(&compiler_identity::compiler_identity()),
            std::env::consts::OS,
            std::env::consts::ARCH
        ),
        toolchain_digest: OnceLock::new(),
    });
    source_compiler::register_core_artifact_backend(instance);
}
