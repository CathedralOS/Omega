// Process-wide backend registration for custody-verified core state, toolchain parse, and interface-summary persistence.

use std::sync::OnceLock;

pub trait CoreArtifactBackend: Send + Sync {
    fn compiler_binary_identity(&self) -> &str;
    fn toolchain_identity(&self) -> Option<String>;
    fn is_writable(&self) -> bool {
        true
    }
    fn hash_domain(&self, domain: &[u8], segments: &[&[u8]]) -> [u8; 32];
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

pub(crate) fn compiler_binary_identity() -> &'static str {
    backend().map_or("unregistered-compiler", |store| {
        store.compiler_binary_identity()
    })
}

pub(crate) fn toolchain_identity() -> Option<String> {
    match backend() {
        Some(store) => store.toolchain_identity(),
        None => Some("unregistered-toolchain".to_owned()),
    }
}

pub(crate) fn hash_domain(domain: &[u8], segments: &[&[u8]]) -> [u8; 32] {
    if let Some(store) = backend() {
        return store.hash_domain(domain, segments);
    }
    // Deterministic 256-bit mixing fallback for isolated unit tests when no
    // disk backend is registered, keeping cache-key tests hermetic.
    let mut state = [
        0x243f_6a88_85a3_08d3u64,
        0x1319_8a2e_0370_7344u64,
        0xa409_3822_299f_31d0u64,
        0x082e_fa98_ec4e_6c89u64,
    ];
    let mut mix = |bytes: &[u8]| {
        let len = bytes.len() as u64;
        state[0] ^= len.wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let (chunks, remainder) = bytes.as_chunks::<8>();
        for (chunk_index, chunk) in chunks.iter().enumerate() {
            let word = u64::from_le_bytes(*chunk);
            let lane = chunk_index & 3;
            state[lane] = state[lane]
                .wrapping_add(word)
                .wrapping_mul(0xbf58_476d_1ce4_e5b9);
            state[(lane + 1) & 3] ^= state[lane].rotate_left(27);
        }
        if !remainder.is_empty() {
            let mut word = 0u64;
            for (shift, &byte) in remainder.iter().enumerate() {
                word |= u64::from(byte) << (shift * 8);
            }
            let lane = chunks.len() & 3;
            state[lane] = state[lane]
                .wrapping_add(word)
                .wrapping_mul(0xbf58_476d_1ce4_e5b9);
            state[(lane + 1) & 3] ^= state[lane].rotate_left(27);
        }
    };
    mix(domain);
    for segment in segments {
        mix(segment);
    }
    let mut out = [0u8; 32];
    for (index, word) in state.iter().enumerate() {
        out[index * 8..(index + 1) * 8].copy_from_slice(&word.to_le_bytes());
    }
    out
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
