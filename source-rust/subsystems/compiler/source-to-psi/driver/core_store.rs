// Process-wide backend registration for custody-verified core state, toolchain parse, and interface-summary persistence.

use std::sync::OnceLock;
use worker_budget::prelude::*;

pub trait CoreArtifactBackend: Send + Sync {
    fn toolchain_identity(&self) -> Option<String>;
    fn is_writable(&self) -> bool {
        true
    }
    fn read_entry(&self, sublane: &str, key_hex: &str, maximum_bytes: usize) -> Option<Vec<u8>>;
    fn write_entry(&self, sublane: &str, key_hex: &str, bytes: &[u8]);
    fn read_entries(
        &self,
        sublane: &str,
        key_hexes: &[String],
        maximum_bytes: usize,
    ) -> Vec<Option<Vec<u8>>> {
        key_hexes
            .iter()
            .map(|key_hex| self.read_entry(sublane, key_hex, maximum_bytes))
            .collect()
    }
    fn write_entries(&self, sublane: &str, entries: &[(String, Vec<u8>)]) {
        for (key_hex, bytes) in entries {
            self.write_entry(sublane, key_hex, bytes);
        }
    }
}

// First registration wins for the lifetime of the process; subsequent calls
// are ignored so in-flight cache keys never see a backend swap mid-build.
static BACKEND: OnceLock<&'static dyn CoreArtifactBackend> = OnceLock::new();

pub fn register_core_artifact_backend(backend: &'static dyn CoreArtifactBackend) {
    let _ = BACKEND.set(backend);
}

pub fn backend() -> Option<&'static dyn CoreArtifactBackend> {
    BACKEND.get().copied()
}

/// Identity of this compiler build, including its host target. It is available
/// before storage registration and stays fixed for the life of the process.
pub fn compiler_binary_identity() -> &'static str {
    static ID: OnceLock<String> = OnceLock::new();
    ID.get_or_init(|| {
        format!(
            "{}-{}-{}",
            format_hex_digest(&compiler_identity::compiler_identity()),
            std::env::consts::OS,
            std::env::consts::ARCH
        )
    })
}

const PARALLEL_HASH_CHUNK_BYTES: usize = 1 << 20;

fn digest_with_workers(domain: &[u8], segments: &[&[u8]], parallel: bool) -> [u8; 32] {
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

/// Domain-separated, length-prefixed BLAKE3 commitment for local core-state
/// and toolchain parse store keys and payload integrity checks.
///
/// Segments of at least two chunks (`>= 2 MiB`) hash fixed 1 MiB leaves (in
/// parallel when multiple workers are available) and fold those leaf digests
/// in order, so the output is identical regardless of worker count.
pub fn core_artifact_digest(domain: &[u8], segments: &[&[u8]]) -> [u8; 32] {
    digest_with_workers(domain, segments, worker_budget::current_workers() > 1)
}

pub(crate) fn format_hex_digest(digest: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &byte in digest {
        out.push(HEX[(byte >> 4) as usize] as char);
        out.push(HEX[(byte & 0x0f) as usize] as char);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::{PARALLEL_HASH_CHUNK_BYTES, core_artifact_digest, digest_with_workers};

    #[test]
    fn compiler_key_uses_the_embedded_binary_identity() {
        let fingerprint = compiler_identity::compiler_identity();
        let expected = format!(
            "{}-{}-{}",
            super::format_hex_digest(&fingerprint),
            std::env::consts::OS,
            std::env::consts::ARCH
        );
        assert_eq!(super::compiler_binary_identity(), expected);
    }

    #[test]
    fn blake3_domain_hash_separates_domains_and_segment_boundaries() {
        assert_ne!(
            core_artifact_digest(b"domain-a", &[b"payload"]),
            core_artifact_digest(b"domain-b", &[b"payload"]),
        );
        assert_ne!(
            core_artifact_digest(b"domain", &[b"ab", b"c"]),
            core_artifact_digest(b"domain", &[b"a", b"bc"]),
        );
    }

    #[test]
    fn blake3_chunked_hash_matches_sequential_and_detects_single_byte_tamper() {
        let mut buf = vec![0x5au8; PARALLEL_HASH_CHUNK_BYTES * 2 + 137];
        buf[0] = 1;
        buf[PARALLEL_HASH_CHUNK_BYTES] = 2;
        buf[PARALLEL_HASH_CHUNK_BYTES * 2 + 136] = 3;

        let seq = digest_with_workers(b"payload", &[b"key", &buf], false);
        let par = digest_with_workers(b"payload", &[b"key", &buf], true);
        assert_eq!(seq, par);
        assert_eq!(core_artifact_digest(b"payload", &[b"key", &buf]), seq);

        for pos in [0, PARALLEL_HASH_CHUNK_BYTES, buf.len() - 1] {
            let mut tampered = buf.clone();
            tampered[pos] ^= 1;
            let digest = digest_with_workers(b"payload", &[b"key", &tampered], true);
            assert_ne!(digest, par, "tamper at byte {pos} must change digest");
        }
    }
}
