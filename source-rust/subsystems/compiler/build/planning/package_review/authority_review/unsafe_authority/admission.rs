// We name the admission entry (`Product` or incoming dependency registration)
// and call chain established during Product admission for each reviewed unsafe
// use.
use review_evidence::record::PackageReviewNominalIdentity;
use semantic_vocabulary::PackageKeyIdentity;
use std::sync::Arc;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReviewedUnsafePath {
    pub admission: ReviewedUnsafeAdmission, // Entry point through which this unsafe use was admitted.
    pub calls: Vec<PackageReviewNominalIdentity>, // Ordered call chain from the admitted entry to the unsafe use.
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ReviewedUnsafeAdmission {
    Product,
    Dependency {
        requester: Option<PackageKeyIdentity>, // `None` when requested by unowned user source.
        target: PackageKeyIdentity,            // Dependency package being entered.
        alias: Arc<str>,                       // Registration alias on the incoming edge.
    },
}
