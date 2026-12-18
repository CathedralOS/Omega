// Workspace-relative roots hashed by `build.rs` and tracked for content freshness
// in `.cargo/mbx-content`.

pub(crate) const WATCHED_FILES: [&str; 3] = ["Cargo.toml", "Cargo.lock", "rust-toolchain.toml"];

pub(crate) const WATCHED_DIRECTORIES: [&str; 3] = ["source-rust", "source/library", ".cargo"];
