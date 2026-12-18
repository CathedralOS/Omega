// Checked unsafe-authority audit records for fresh package review.
//
// We retain the actual checked native operations and boundary contracts behind
// service names during a package audit, including operations inside private
// machines. `ReviewedUnsafeAuthority` pairs the package's enabled `UnsafeAtom`
// set with every callable's concrete origins (`ReviewedUnsafeUse`) and each
// selected Product dependency edge's admitted ceiling (`ReviewedUnsafeDependency`).
// Incoming call paths and admission edges live in `admission`.
mod admission;
pub use admission::{ReviewedUnsafeAdmission, ReviewedUnsafePath};
use language_core::core_vocabulary::UnsafeAtom;
use review_evidence::record::PackageReviewNominalIdentity;
use semantic_vocabulary::{OperationId, PackageKeyIdentity};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReviewedUnsafeAuthority {
    pub enabled: Vec<UnsafeAtom>, // Unsafe atoms enabled for this package.
    pub uses: Vec<ReviewedUnsafeUse>, // Checked native-op and boundary origins, including private machines.
    pub dependencies: Vec<ReviewedUnsafeDependency>, // Per-edge unsafe ceilings granted to selected dependencies.
}

/// The selected Product edge has its own authority, including when two
/// registrations select the same package with different ceilings.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReviewedUnsafeDependency {
    pub alias: String, // Registration alias distinguishing parallel edges to the same target.
    pub target: PackageKeyIdentity, // Selected dependency package identity.
    pub admits: Vec<UnsafeAtom>, // Unsafe atoms admitted across this specific edge.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReviewedUnsafeUse {
    pub callable: PackageReviewNominalIdentity, // Owning callable (public or private).
    pub origins: Vec<ReviewedUnsafeOrigin>, // Direct native operations or boundary contracts requiring unsafe atoms.
    pub paths: Vec<ReviewedUnsafePath>, // Admission-established call chains reaching this callable.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReviewedUnsafeOrigin {
    NativeOperation {
        id: OperationId,
        name: &'static str,
        atoms: &'static [UnsafeAtom],
    },
    BoundaryContract {
        atoms: Vec<UnsafeAtom>,
    },
}
