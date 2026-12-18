// Checked-body top-level requirement realization records matched positionally without authored arguments.

use crate::record::PackageReviewNominalIdentity;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewRequirementRealization {
    pub(crate) requirement_identity: PackageReviewNominalIdentity,
    pub(crate) alias: Option<String>,
}

impl PackageReviewRequirementRealization {
    pub fn new(requirement_identity: PackageReviewNominalIdentity, alias: Option<String>) -> Self {
        Self {
            requirement_identity,
            alias,
        }
    }
}
