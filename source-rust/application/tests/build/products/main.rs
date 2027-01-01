// Integration test harness for Product-phase Build features: declaration queries,
// Build optimization policy, build output directories and installed files,
// and target provider / native-binding selection. Each submodule stages temporary
// projects via `support/project.rs` and exercises the compiled `omega` CLI or
// the `omega::build` driver API.

// Standalone suites in this directory (`entry_rows_every_target.rs` and
// `release_project_build.rs`) remain separate integration test binaries because
// they test multi-target CLI checking and multi-producer `build_project`
// orchestration independently of the shared harness below.

#[path = "../../support/build_manifest.rs"]
mod build_manifest;
#[path = "../../support/project.rs"]
mod project;
#[path = "../../support/mod.rs"]
mod support;

mod build_product_queries;
mod optimization_policy;
mod wire_compatibility;

#[path = "outputs/build_output_directory.rs"]
mod build_output_directory;
#[path = "outputs/build_required_outputs.rs"]
mod build_required_outputs;
#[path = "outputs/initial_build_directories.rs"]
mod initial_build_directories;
#[path = "outputs/installed_build_files.rs"]
mod installed_build_files;

#[path = "providers/build_applied_provider_choices.rs"]
mod build_applied_provider_choices;
#[path = "providers/build_dependency_provider_layouts.rs"]
mod build_dependency_provider_layouts;
#[path = "providers/build_native_bindings.rs"]
mod build_native_bindings;
#[path = "providers/build_provider_constants_and_operators.rs"]
mod build_provider_constants_and_operators;
#[path = "providers/build_provider_readiness.rs"]
mod build_provider_readiness;
#[path = "providers/build_selected_providers.rs"]
mod build_selected_providers;
