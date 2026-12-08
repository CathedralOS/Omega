//! Registers the custody-verified core state and toolchain parse store backend
//! with `source-compiler` under `<cache>/CathedralOS/Omega/core-state-store/v1/`.

use build_consent::source_acquisition::bundled_store::{
    DomainSha256, PrivateArtifactStoreRoot, format_hex_digest,
};
use source_compiler::CoreArtifactBackend;
use std::sync::OnceLock;

struct PackageCoreArtifactBackend {
    compiler_identity: String,
}

impl CoreArtifactBackend for PackageCoreArtifactBackend {
    fn compiler_binary_identity(&self) -> &str {
        &self.compiler_identity
    }

    fn toolchain_identity(&self) -> Option<String> {
        crate::source::toolchain_library::identity().ok()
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
    });
    source_compiler::register_core_artifact_backend(instance);
}
