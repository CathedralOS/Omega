// We provide three in-tree hash implementations shared across `source-rust/`
// crates under crate-level `#![deny(unsafe_code)]`:
// - `blake3`: primary 256-bit content-identity hash with single-block/single-chunk
//   fast paths, scoped 8-way AVX2 / 4-way SSE4.1 / 4-way NEON chunk-compression
//   kernels, and a pure-safe scalar fallback.
// - `sha256`: FIPS 180-4 SHA-256 retained for externally mandated commitments
//   (Mach-O ad-hoc `LC_CODE_SIGNATURE` page hashes, Git SHA-256 object
//   identities, and bundled store keys).
// - `sha1_checked`: collision-checked SHA-1 (SHA-1DC) retained strictly for
//   Git SHA-1 object verification so known collision attacks are rejected.

// We do not implement keyed MACs, KDFs, encryption, or constant-time secret
// handling here; these primitives hash public build artifacts, packages, and
// repository objects.

// `blake3` and `sha256` mirror `source/library/core/cryptography/`.
// `sha1_checked` is adapted from Marc Stevens' `sha1collisiondetection` and
// RustCrypto's `sha1-checked`. Known-answer, streaming-split, and collision
// tests live in `tests.rs` beside this file.

pub mod blake3;
#[path = "sha1_checked/sha1_checked.rs"]
pub mod sha1_checked;
pub mod sha256;

#[cfg(test)]
mod tests;
