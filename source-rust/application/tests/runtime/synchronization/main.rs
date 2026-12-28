// Entry point for the core synchronization integration test binary.
// We wire the synchronization submodules through `support/program.rs` so
// every case stages single-file Omega programs and drives the real `omega` CLI
// across both the Psi interpreter and native builds, checking positive
// silent-return agreement alongside `--check` and `psi inspect` refusals.

// Sibling files in this directory (`atomic_memory_model.rs`,
// `caller_owned_generators.rs`, `clock_sleep_acknowledgement.rs`,
// `os_threads_worker_pool.rs`, `synchronization_execution.rs`, and
// `task_lifecycle_claims.rs`) are registered as separate Cargo test binaries
// rather than submodules here because they stage multi-file projects, custom
// `build.omg` plans, or host-only native executions directly.

#[path = "../../support/build_manifest.rs"]
mod build_manifest;
#[path = "../../support/program.rs"]
mod program;

mod atomic_acquisition;
mod atomic_exchange_outcomes;
mod atomic_guard;
mod controlled_schedule;
mod inspected_synchronization;
mod token_rules;

// Polling without a live token is allowed in a terminates? machine. Giving
// the same retry loop a termination guarantee requires an ordinary ranking.
fn assert_unranked_retry(source: &str) {
    let terminating = source.replace(" terminates?", "");
    assert_ne!(terminating, source);
    let (result, diagnostic) = program::invoke(&terminating, &["--check"]);
    assert!(!result.status.success(), "{diagnostic}");
    assert!(diagnostic.contains("termination proof"), "{diagnostic}");
}
