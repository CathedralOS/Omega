// Package identity, project roles, and dependency declarations read from `build.omg`.
//
// We split declaration handling into three submodules: `identity` owns package names,
// snake_case dependency aliases, and source-qualified `PackageKey` identities;
// `dependencies` projects executed dependency rows and plans conservative, digest-bound
// edits; and `editable_build` parses the narrow source-level subset of `build.omg` that
// automated edits are allowed to touch. `purpose_slot` maps `DependencyPurpose::Product`
// to slot 0 and `DependencyPurpose::Build` to slot 1 in the per-occurrence parallel arrays
// shared across package workflows.

// We do not own the project-role vocabulary (`BuildDeclarationKind`, `WorkspaceMemberPath`).
// Those types live in `package_compilation::build_declarations` and are re-exported here
// so package-manager code shares one definition with the compiler.

pub(crate) mod dependencies;
#[path = "editable_build/editable_build.rs"]
mod editable_build;
mod identity;

pub(crate) use identity::AliasName;
pub use identity::{PackageKey, PackageName};

pub use dependencies::DependencyPurpose;
pub(crate) use dependencies::PackageSelection;
pub(crate) use dependencies::edit::{
    plan_dependency_addition_from_source, plan_git_revision_from_source,
};
pub(crate) use dependencies::{
    BuildDependencyEditPlan, BuildFileReplacement, DependencySourceRequest,
};
pub use package_compilation::build_declarations::{BuildDeclarationKind, WorkspaceMemberPath};

pub(crate) fn purpose_slot(purpose: DependencyPurpose) -> usize {
    match purpose {
        DependencyPurpose::Product => 0,
        DependencyPurpose::Build => 1,
    }
}
