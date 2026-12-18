// We turn checked `build.omg` declarations into an exact immutable package
// closure and independently validated compiler inputs. `declarations` reads
// and edits dependency declarations; `source` binds local, workspace, bundled,
// and Git locations to immutable source custody; `graph` reconciles those
// bindings into one conflict-free closure and canonical review subject;
// `compiler_input` revalidates custody at the compiler handoff;
// `prepare_project` orchestrates local project preparation and lock-baseline
// verification; and `reviewed_host_packages` pins a host-approved lock for
// saved Psi programs.

// `package_manager.rs` re-exports `graph` and `source` through its
// `resolution` module for Build and review callers.

mod compiler_input;
#[path = "graph/graph.rs"]
pub mod graph;
pub mod source;

pub(crate) use compiler_input::PackageCompilationScope;

mod accepted_compilation_identity;
pub mod declarations;
#[path = "prepare_project/prepare_project.rs"]
mod prepare_project;
mod reviewed_host_packages;
mod stage_build_edit;

pub(crate) use accepted_compilation_identity::compiler_input_identity;
pub use prepare_project::{
    AcceptedDeployment, LocalProjectPreparation, PrepareLocalProjectError, PreparedLocalProject,
    begin_local_project_preparation,
};
pub(crate) use prepare_project::{LOCAL_PROJECT_CONTEXT, discover_package_command_source_request};
pub use reviewed_host_packages::ReviewedHostPackages;
pub(crate) use stage_build_edit::stage_build_dependency_edit;
