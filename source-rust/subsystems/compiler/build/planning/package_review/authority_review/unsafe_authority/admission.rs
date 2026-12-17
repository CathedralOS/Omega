//! Name the actual calls and incoming dependency registration established
//! during Product admission in the matching checked module.
use review_evidence::record::PackageReviewNominalIdentity;
use semantic_vocabulary::PackageKeyIdentity;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReviewedUnsafePath {
    pub admission: ReviewedUnsafeAdmission,
    pub calls: Vec<PackageReviewNominalIdentity>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReviewedUnsafeAdmission {
    Product,
    Dependency {
        requester: Option<PackageKeyIdentity>,
        target: PackageKeyIdentity,
        alias: String,
    },
}
