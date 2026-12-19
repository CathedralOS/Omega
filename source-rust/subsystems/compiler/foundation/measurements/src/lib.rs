// Opt-in compilation phase timings and process-wide activity counters.
//
// We separate two host-side diagnostic measurement mechanisms from compilation
// semantics:
// 1. `CompileTimings` (`compile_timings`): per-invocation phase durations and
//    optional boundary unit counts across the Psi and Omega stage ladder.
//    Collection is disabled by default so unmeasured builds skip `Instant::now()`
//    reads and boundary-count closures; when enabled, the CLI emits the ladder
//    to stderr.
// 2. Activity and work counters (`compile_timings::counters`): relaxed
//    process-wide atomics tracking Build activations and deterministic compiler
//    work budgets for `--timings` and regression tests.

// Trust records and artifact validation belong to realization's trust model, not
// this host measurement crate. Nothing here is semantic authority.

// Phase collection lives in `compile_timings/compile_timings.rs`, atomic counters
// in `compile_timings/counters.rs`, and source/Psi stage labels in
// `compile_timings/source.rs`.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

#[path = "compile_timings/compile_timings.rs"]
pub mod compile_timings;
