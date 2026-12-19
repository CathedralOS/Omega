// This test binary verifies separately compiled (`CompositionMode::Independent`)
// and fused component composition across package boundaries. Each submodule
// stages a supplier package and an application package (mostly from
// `tests/fixtures/synchronization/run/`), then exercises either the full CLI
// (`omega build` / `omega run` + `omega-components.tsv` and native execution)
// or direct `psi_provider_selections::invocation_progress_failure` checks after
// admitting a supplier candidate into a receiver via `support/components.rs`.
//
// We group these submodules under one test crate because they share the same
// staging and artifact-inspection harness (`components` and `project`) and test
// how synchronization progress, aliasing, returned borrows, guards, and scalar
// results compose when supplier and consumer are checked independently.

// Single-package atomic acquisition, exchange outcomes, and local progress
// checks live in `tests/runtime/synchronization/`; here we only cover behaviors
// that cross a provider-selection boundary between packages.

#[path = "../../support/components.rs"]
mod components;
#[path = "../../support/project.rs"]
mod project;

mod deferred_readiness;
mod independent_atomic_store;
mod independent_compared_inputs;
mod independent_component;
mod independent_conditional_store;
mod independent_guard_factory;
mod independent_guard_order;
mod independent_guarded_word;
mod independent_returned_guard;
mod independent_scalar_results;
mod independent_scalar_samples;
mod provider_export;
mod request_reply;
