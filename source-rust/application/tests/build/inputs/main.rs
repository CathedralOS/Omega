// Integration test harness for Build input admission, dependency registration,
// and file-qualified import resolution. Each submodule stages a small temporary
// Omega project through `support/project.rs` and drives the compiled `omega`
// CLI (`--check`, `build`, `run`) to verify how Build and Product scopes admit
// local files, generated sources, deferred imports, and path dependencies.

// The Git suite runs on Unix and Windows. The prechecked dependency suite
// runs on Linux x86_64. Separate integration binaries keep their platform
// gates and custom allocator out of the portable modules below.

#[path = "../../support/project.rs"]
mod project;
#[path = "../../support/mod.rs"]
mod support;

mod build_deferred_imports;
mod build_dependency_alias;
mod build_dependency_preparation;
mod build_dependency_without_build_file;
mod build_generated_source;
mod build_source_inventory;
mod dependency_refusal_location;
mod direct_file_imports;
