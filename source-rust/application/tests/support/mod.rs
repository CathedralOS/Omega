// Entry point for the `application` integration-test support module.
// We re-export `repository_root` from the workspace-level `fixture_repository`
// helper so integration tests under `source-rust/application/tests/` resolve
// fixture trees and `source/library/` without duplicating `CARGO_MANIFEST_DIR`
// parent-path traversals.

// Sibling helpers in this directory (`project.rs`, `program.rs`,
// `observations.rs`, `declared_exit.rs`, `components.rs`, `build_manifest.rs`,
// `native_binary.rs`, and `optimization_harness.rs`) are intentionally included
// directly via `#[path = ...]` by individual test binaries rather than
// re-exported here, so each integration test compiles only the staging,
// manifest, and observation helpers it actually uses.

#[path = "../../../../tests/support/fixture_repository.rs"]
mod fixture_repository;

pub use fixture_repository::root as repository_root;
