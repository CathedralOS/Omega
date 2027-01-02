// Library entry points for running ordinary Omega project builds and recording
// Psi run observations from Rust callers.
//
// `build` drives the same project preparation, package resolution and review,
// Build admission, target selection, checking, and staged artifact publication
// as the `omega` CLI (`wiki/spec/build/declarations.md#releases-with-independent-products`).
// `observation` writes the per-run output directory (`stdout`, `stderr`, entry
// RAM snapshots, and `termination.tsv`) used by `omega run --outputs`.
//
// This crate's library surface intentionally stops at project-build orchestration
// and run-observation recording. CLI argument parsing, process exit codes,
// worker-pool startup, and interactive command adapters live in `main.rs` and
// its private `commands` modules.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

#[path = "project_build/project_build.rs"]
pub mod build;

#[path = "execution/compiler_invocation.rs"]
pub mod compiler_invocation;

#[path = "execution/observation.rs"]
pub mod observation;

#[path = "execution/provider_loader.rs"]
pub mod provider_loader;

#[path = "stdlib_bundle.rs"]
pub mod stdlib_bundle;
