// Shared vocabulary crossing the Build execution boundary: `BuildDeclaration`
// project roles, `BuildRequest` dependency and modifier intents,
// `DependencyPurpose` alias scopes, and the compiler-installed `BuildPrelude`
// virtual source units.

// Scope boundary: values in this module only describe what a Build declared or
// requested. They carry no filesystem, acquisition, or publication authority;
// graph validation and custody enforcement live in `package/` and
// `build_execution/`.

#![forbid(unsafe_code)]

mod build_declaration;
mod build_request;
mod dependencies;
mod entries;
#[path = "prelude/prelude.rs"]
mod prelude;
#[cfg(test)]
mod tests;

pub use build_declaration::{
    ApplicationDeclaration, BUILD_FILE_NAME, BUILD_MODULE_NAME, BUILD_TYPE_NAME, BuildDeclaration,
    BuildDeclarationKind, EntryPolicy, PackageDeclaration, ProjectName, SharedLibraryDeclaration,
    WorkspaceDeclaration, WorkspaceMemberPath,
};
pub use build_request::{BuildDependencySource, BuildEntryPath, BuildRequest};
pub use dependencies::DependencyPurpose;
pub use entries::CheckedEntrySchema;
pub use prelude::{BuildPrelude, build_prelude};
pub(crate) use prelude::{SharedBuildPrelude, shared_build_prelude};
