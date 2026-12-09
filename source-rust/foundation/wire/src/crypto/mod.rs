//! In-tree cryptographic primitives shared across `source-rust/` crates,
//! mirroring `source/library/core/cryptography/` (`blake3`, `sha256`) plus
//! collision-checked SHA-1 for Git object verification.

pub mod blake3;
#[path = "sha1_checked/sha1_checked.rs"]
pub mod sha1_checked;
pub mod sha256;

#[cfg(test)]
mod tests;
