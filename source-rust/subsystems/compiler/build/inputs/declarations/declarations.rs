//! Values returned by an executed Build and the toolchain vocabulary it receives.

#![forbid(unsafe_code)]

mod build_declaration;
mod build_request;
mod dependencies;
#[path = "prelude/prelude.rs"]
mod prelude;
#[cfg(test)]
mod tests;

pub use build_declaration::{
    ApplicationDeclaration, BUILD_FILE_NAME, BUILD_MODULE_NAME, BUILD_TYPE_NAME, BuildDeclaration,
    BuildDeclarationKind, PackageDeclaration, ProjectName, SharedLibraryDeclaration,
    WorkspaceDeclaration, WorkspaceMemberPath,
};
pub use build_request::{BuildDependencySource, BuildEntryPath, BuildRequest};
pub use dependencies::DependencyPurpose;
pub use prelude::{BuildPrelude, build_prelude};
pub(crate) use prelude::{SharedBuildPrelude, shared_build_prelude};
