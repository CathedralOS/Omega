// We run already-admitted Psi code at compile time for Build and the compilers.
// The crate is split into three pieces: `projection` marshals `BuildTimeValue`
// arguments into interpreter boundary storage and reads typed results back;
// `invocations` binds one admitted call to its work meter and executes it once
// with a receipt; and `scalars` discovers, topologically orders, and evaluates
// the compile-time scalar observations a published program demands.
//
// Scope boundary: this crate never acquires or compiles source, and it cannot
// live inside `build-model` because it depends on `terminal_interpreter`, which
// itself depends on `build-model`. Callers supply admitted artifacts, target
// contexts, and runtime supplies from upstream.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

pub mod invocations;
pub mod projection;
#[path = "scalars/scalars.rs"]
pub mod scalars;
