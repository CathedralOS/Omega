//! Keep the checked native operations behind the service names in a fresh
//! package audit, including operations in private machines.
mod admission;
pub use admission::{ReviewedUnsafeAdmission, ReviewedUnsafePath};
use language_core::core_vocabulary::UnsafeAtom;
use review_evidence::record::PackageReviewNominalIdentity;
use semantic_vocabulary::{OperationId, PackageKeyIdentity};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReviewedUnsafeAuthority {
    pub enabled: Vec<UnsafeAtom>,
    pub uses: Vec<ReviewedUnsafeUse>,
    pub dependencies: Vec<ReviewedUnsafeDependency>,
}

/// The selected Product edge has its own authority, including when two
/// registrations select the same package with different ceilings.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReviewedUnsafeDependency {
    pub alias: String,
    pub target: PackageKeyIdentity,
    pub admits: Vec<UnsafeAtom>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReviewedUnsafeUse {
    pub callable: PackageReviewNominalIdentity,
    pub origins: Vec<ReviewedUnsafeOrigin>,
    pub paths: Vec<ReviewedUnsafePath>,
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
