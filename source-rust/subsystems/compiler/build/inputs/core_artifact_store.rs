// Registers the custody-verified local core-state and toolchain parse store
// backend with `source-compiler` under `<cache>/CathedralOS/Omega/core-state-store/v1/`.

use build_consent::source_acquisition::bundled_store::{
    PrivateArtifactStoreRoot, format_hex_digest,
};
use source_compiler::CoreArtifactBackend;
use std::sync::OnceLock;
use worker_budget::prelude::*;

const PARALLEL_HASH_CHUNK_BYTES: usize = 1 << 20;

struct PackageCoreArtifactBackend {
    compiler_identity: String, // `<hex-digest>-<os>-<arch>` key scoping cached entries to this compiler build.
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

/// Domain-separated, length-prefixed BLAKE3 commitment for local core-state
/// and toolchain parse store keys and payload integrity checks.
///
/// Segments of at least two chunks (`>= 2 MiB`) hash fixed 1 MiB leaves (in
/// parallel when multiple workers are available) and fold those leaf digests
/// in order, so the output is identical regardless of worker count.
fn blake3_hash_domain_with_workers(domain: &[u8], segments: &[&[u8]], parallel: bool) -> [u8; 32] {
    let mut hasher = wire::crypto::blake3::Hasher::new();
    hasher.update(&(domain.len() as u64).to_le_bytes());
    hasher.update(domain);
    for segment in segments {
        hasher.update(&(segment.len() as u64).to_le_bytes());
        // The `1u8` / `0u8` mode byte separates chunked leaf-folding from
        // direct hashing so the two representations can never collide.
        if segment.len() >= PARALLEL_HASH_CHUNK_BYTES * 2 {
            hasher.update(&[1u8]);
            if parallel {
                let leaf_digests: Vec<[u8; 32]> = segment
                    .par_chunks(PARALLEL_HASH_CHUNK_BYTES)
                    .map(|chunk| *wire::crypto::blake3::hash(chunk).as_bytes())
                    .collect();
                for leaf in &leaf_digests {
                    hasher.update(leaf);
                }
            } else {
                for chunk in segment.chunks(PARALLEL_HASH_CHUNK_BYTES) {
                    hasher.update(wire::crypto::blake3::hash(chunk).as_bytes());
                }
            }
        } else {
            hasher.update(&[0u8]);
            hasher.update(segment);
        }
    }
    *hasher.finalize().as_bytes()
}

fn blake3_hash_domain(domain: &[u8], segments: &[&[u8]]) -> [u8; 32] {
    blake3_hash_domain_with_workers(domain, segments, worker_budget::current_workers() > 1)
}

impl CoreArtifactBackend for PackageCoreArtifactBackend {
    fn compiler_binary_identity(&self) -> &str {
        &self.compiler_identity
    }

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

    fn hash_domain(&self, domain: &[u8], segments: &[&[u8]]) -> [u8; 32] {
        blake3_hash_domain(domain, segments)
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
        compiler_identity: format!(
            "{}-{}-{}",
            format_hex_digest(&compiler_identity::compiler_identity()),
            std::env::consts::OS,
            std::env::consts::ARCH
        ),
        toolchain_digest: OnceLock::new(),
        store_root: OnceLock::new(),
    });
    source_compiler::register_core_artifact_backend(instance);
}

#[cfg(test)]
mod tests {
    use super::{PARALLEL_HASH_CHUNK_BYTES, blake3_hash_domain, blake3_hash_domain_with_workers};

    #[test]
    fn blake3_domain_hash_separates_domains_and_segment_boundaries() {
        assert_ne!(
            blake3_hash_domain(b"domain-a", &[b"payload"]),
            blake3_hash_domain(b"domain-b", &[b"payload"]),
        );
        assert_ne!(
            blake3_hash_domain(b"domain", &[b"ab", b"c"]),
            blake3_hash_domain(b"domain", &[b"a", b"bc"]),
        );
    }

    #[test]
    fn blake3_chunked_hash_matches_sequential_and_detects_single_byte_tamper() {
        let mut buf = vec![0x5au8; PARALLEL_HASH_CHUNK_BYTES * 2 + 137];
        buf[0] = 1;
        buf[PARALLEL_HASH_CHUNK_BYTES] = 2;
        buf[PARALLEL_HASH_CHUNK_BYTES * 2 + 136] = 3;

        let seq = blake3_hash_domain_with_workers(b"payload", &[b"key", &buf], false);
        let par = blake3_hash_domain_with_workers(b"payload", &[b"key", &buf], true);
        assert_eq!(seq, par);

        for pos in [0, PARALLEL_HASH_CHUNK_BYTES, buf.len() - 1] {
            let mut tampered = buf.clone();
            tampered[pos] ^= 1;
            let digest = blake3_hash_domain_with_workers(b"payload", &[b"key", &tampered], true);
            assert_ne!(digest, par, "tamper at byte {pos} must change digest");
        }
    }
}
