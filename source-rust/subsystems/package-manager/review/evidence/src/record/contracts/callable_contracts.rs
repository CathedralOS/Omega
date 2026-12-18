// Callable contract clauses, outcome-specific result-arm coordinates, and synchronous invocation aliases.

use crate::record::PackageReviewContractExpression;
use crate::record::PackageReviewContractKind;
use crate::record::PackageReviewNominalIdentity;
use crate::record::PackageReviewPropositionApplication;
use crate::record::PackageReviewPropositionParameterApplication;
use crate::record::PackageReviewServiceIdentity;
use crate::record::accessors::field_projection_accessors;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackageReviewContractFact {
    Expression(PackageReviewContractExpression),
    Membership {
        value: PackageReviewContractExpression,
        domain: PackageReviewNominalIdentity,
        /// Exact canonical application, including index arguments.
        application: String,
    },
    Proposition(PackageReviewPropositionApplication),
    PropositionParameter(PackageReviewPropositionParameterApplication),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewResultCaseIdentity {
    pub result_data: PackageReviewNominalIdentity,
    pub result_case: PackageReviewNominalIdentity, // Must share `result_data.owner`.
}

impl PackageReviewResultCaseIdentity {
    field_projection_accessors!(borrowed result_data: &PackageReviewNominalIdentity);
    field_projection_accessors!(borrowed result_case: &PackageReviewNominalIdentity);
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackageReviewCallableContract {
    pub kind: PackageReviewContractKind,
    pub result_case: Option<PackageReviewResultCaseIdentity>, // `None` for unconditional `requires`/`ensures`; only valid on `Ensures` with a return type.
    pub binding: Option<String>, // Retired on `Requires`; rejected during structural validation if set there.
    pub fact: PackageReviewContractFact,
}

impl PackageReviewCallableContract {
    field_projection_accessors!(copied kind: PackageReviewContractKind);
    field_projection_accessors!(optional result_case: Option<&PackageReviewResultCaseIdentity>);

    pub fn binding(&self) -> Option<&str> {
        self.binding.as_deref()
    }
    field_projection_accessors!(borrowed fact: &PackageReviewContractFact);
}

pub type PackageReviewSynchronousInvocation =
    semantic_vocabulary::SynchronousInvocation<PackageReviewServiceIdentity>;
