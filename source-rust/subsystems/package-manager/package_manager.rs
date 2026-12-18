//! Acquire package sources, resolve dependency graphs, verify lockfiles and
//! reviews, and commit package transactions.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

// Mechanism (Notes Last Updated: 2026-12-17)
//
// This crate is the anchor for Omega's package subsystem, split into five
// orthogonal modules:
//   - `dependencies`: package graph resolution, local project preparation, and
//     compilation scopes (`PackageCompilationScope`).
//   - `lockfile`: canonical lockfile encoding, pinning, and digest verification.
//   - `project`: workspace/project Build execution, dependency graph joining,
//     bundled build-store restoration, and multi-target Product opening.
//   - `review`: package authority/declaration review and `PackageBuildSession`,
//     which invokes `project-build` to gather checked evidence for a reviewable
//     change before acceptance.
//   - `transaction`: staged prepare -> review -> admit/discard command lifecycle
//     (`PackageCommandTransaction`, `PreparedPackageCommand`, `discard_package_review`).
//
// We clamp every caller-supplied resource ceiling via `bounded_limits!` against
// hard defaults and allocate via `reserve!` (`try_reserve_exact`), so untrusted
// manifests or lockfiles return `AllocationFailed` instead of aborting on OOM.

// Scope Boundary
//
// We own package acquisition, lockfile/graph integrity, review staging, and
// transactional state updates. We do not compile Omega source directly or own
// CLI argument parsing — `project-build` executes requested compilations and
// returns checked evidence to the active transaction, and
// `application/src/commands/packages` drives user interaction.

// Lifecycle (transactional package command with review gate):
//
//   1. Prepare a `PackageCommand` into a `PreparedPackageCommand` / transaction,
//      acquiring sources and computing review evidence without mutating lockfiles.
//   2. Present `PackageCommandReview` to the user (or `accept_all` policy).
//   3. Commit on admission, or clean up staged state via `discard_package_review`.

pub mod dependencies;
mod framing;
#[path = "lockfile/lockfile.rs"]
pub mod lockfile;
#[path = "project/project.rs"]
pub mod project;
pub mod review;
#[path = "transaction/transaction.rs"]
pub mod transaction;

pub use dependencies::declarations;
pub use lockfile as lock;
pub use transaction as package_manager;
pub use transaction::{
    PackageCommand, PackageCommandAdmission, PackageCommandError, PackageCommandKind,
    PackageCommandOptions, PackageCommandOutcome, PackageCommandPreparation, PackageCommandReview,
    PackageCommandReviewRequest, PackageCommandStatus, PackageCommandTransaction,
    PreparedPackageCommand, discard_package_review,
};

pub(crate) use lockfile::hex::{Hex, hex_digest};
pub(crate) use review::build_session;
pub use review::build_session::{PackageBuildSession, PackageSourceBindings};
pub(crate) use wire::digest_encoder;

/// Source selection and graph queries used by Build and review.
pub mod resolution {
    pub(crate) use crate::dependencies::PackageCompilationScope;
    pub use crate::dependencies::{graph, source};
}

/// Existing Build and CLI callers import these operations together. Each operation
/// executes in the subsystem that owns the associated state.
pub mod operations {
    pub use crate::dependencies::{
        AcceptedDeployment, LocalProjectPreparation, PrepareLocalProjectError,
        PreparedLocalProject, ReviewedHostPackages, begin_local_project_preparation,
    };
    pub use crate::review::inspect_source::SourceAdapter;
    pub use crate::review::{
        PackageInspectionError, PackageInspectionOptions, PackageInspectionOutcome,
        PackageInspectionSources, PackageInspectionTransaction, PreparedPackageInspection,
        inspect_source,
    };
}

macro_rules! bounded_limits {
    ($visibility:vis fn; $($field:ident),+ $(,)?) => {
        $visibility fn bounded(self) -> Self {
            let ceiling = Self::default();
            Self { $($field: self.$field.min(ceiling.$field),)+ }
        }
    };
}
pub(crate) use bounded_limits;

macro_rules! reserve {
    ($buffer:expr, $count:expr, $error:ty) => {
        $buffer
            .try_reserve_exact($count)
            .map_err(|_| <$error>::AllocationFailed)?
    };
}
pub(crate) use reserve;
