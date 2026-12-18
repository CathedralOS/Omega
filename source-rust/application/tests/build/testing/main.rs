// Integration test suite for Build-registered test groups (`wiki/spec/build/testing.md`).
//
// Each submodule stages a small Omega project into a temporary directory via `project`,
// invokes the compiled `omega` CLI (`build --tests`, `build --compare-tests`, or
// `run --tests`), and checks both the exit status and the structured per-test report.
// Every machine that satisfies a registered `builder.tests.group::<...>()` requirement is
// lowered and checked as its own root, executed on the Psi interpreter and (when available
// on the host) natively, and compared for termination, stdout, stderr, and declared file
// outputs. A crashing, mismatched, or unrunnable test refuses publication.
//
// Shared fixtures live under `tests/fixtures/build/run/` and `tests/fixtures/providers/run/`.

#[path = "../../support/project.rs"]
mod project;

mod build_test_group_settings;
mod build_test_groups;
mod registered_fixed_array_slice_windows;
mod registered_private_filesystem;
mod registered_streams;
mod registered_test_adapter;
mod registered_test_selection;
