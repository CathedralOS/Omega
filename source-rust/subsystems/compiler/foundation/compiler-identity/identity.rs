// Compiler build fingerprint (`compiler_identity`).
//
// At build time, `build.rs` hashes every active Rust input under `source-rust/`,
// embedded Omega sources under `source/library` and `.cargo`, workspace manifests
// (`Cargo.toml`, `Cargo.lock`, `rust-toolchain.toml`), `rustc -vV`, target/profile
// environment variables, and sorted `CARGO_CFG_*`/`CARGO_FEATURE_*` flags into a
// 32-byte domain-separated digest at `$OUT_DIR/compiler-identity.bin`. We embed
// those bytes directly so runtime cache keys and trust checks read a compile-time
// constant with no filesystem access.

// Package acceptance separately identifies the loaded Omega library, which may
// come from outside the checkout. Integration test `.rs` files under a package's
// `tests/` directory and `_recycling/` directories are excluded so test-only edits
// do not churn the compiler digest.

// The fingerprint walk lives in `build.rs`, Cargo target-directory exclusion in
// `cargo_outputs.rs`, and unmarked-target coverage in `tests/unmarked_target.rs`.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

/// Fingerprint of this compiler's sources, toolchain, target, and build profile.
pub const fn compiler_identity() -> [u8; 32] {
    *include_bytes!(concat!(env!("OUT_DIR"), "/compiler-identity.bin"))
}
