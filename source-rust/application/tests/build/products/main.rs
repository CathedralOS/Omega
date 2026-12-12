#[path = "../../support/project.rs"]
mod project;
#[path = "../../support/mod.rs"]
mod support;

mod build_product_queries;
mod optimization_policy;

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
