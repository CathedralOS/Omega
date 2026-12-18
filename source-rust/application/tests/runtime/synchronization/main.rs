// Entry point for the core synchronization integration test binary.
// We wire the five synchronization submodules through `support/program.rs` so
// every case stages single-file Omega programs and drives the real `omega` CLI
// across both the Psi interpreter and native builds, checking positive
// silent-return agreement alongside `--check` and `psi inspect` refusals.

// Sibling files in this directory (`atomic_memory_model.rs`,
// `caller_owned_generators.rs`, `clock_sleep_acknowledgement.rs`,
// `os_threads_worker_pool.rs`, `synchronization_execution.rs`, and
// `task_lifecycle_claims.rs`) are registered as separate Cargo test binaries
// rather than submodules here because they stage multi-file projects, custom
// `build.omg` plans, or host-only native executions directly.

#[path = "../../support/program.rs"]
mod program;

mod atomic_acquisition;
mod atomic_exchange_outcomes;
mod atomic_guard;
mod controlled_schedule;
mod inspected_synchronization;
