// Receipt-free D29 boundary application demands and selected realizations
// (`PackagePolicyBoundaryApplications`). Demands capture symbolic type-binder
// applications produced by generic callables; realizations pair a concrete
// operator coordinate and application key with its selected provider plan and
// realization mechanism.
//
// `PackagePolicyBoundaryRealization` keeps checked bodies and compiler
// intrinsics as disjoint variants so an absent field is never mistaken for
// evidence supplied by another role. Validation against the package's selected
// provider plans lives in `validation`.

mod validation;

use crate::record::accessors::field_projection_accessors;
use crate::record::{
    PackageReviewBoundaryApplication, PackageReviewCompilerIntrinsicExecution,
    PackageReviewNominalIdentity, PackageReviewOperatorCoordinate,
    PackageReviewSymbolicBoundaryApplicationArgument,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePolicyBoundaryApplications {
    pub demands: Vec<PackagePolicyBoundaryApplicationDemand>, // Strictly sorted by canonical `Ord`.
    pub realizations: Vec<PackagePolicyBoundaryApplicationRealization>, // Strictly sorted by `application_key()`.
}

impl PackagePolicyBoundaryApplications {
    field_projection_accessors!(sliced demands: &[PackagePolicyBoundaryApplicationDemand]);
    field_projection_accessors!(sliced realizations: &[PackagePolicyBoundaryApplicationRealization]);
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackagePolicyBoundaryApplicationDemand {
    pub(crate) operator_coordinate: PackageReviewOperatorCoordinate,
    pub(crate) producer_callable: PackageReviewNominalIdentity, // Must be owned by the baseline package.
    pub(crate) arguments: Vec<PackageReviewSymbolicBoundaryApplicationArgument>, // Non-empty, declaration-ordered by `requirement_binder_ordinal`.
}

impl PackagePolicyBoundaryApplicationDemand {
    field_projection_accessors!(borrowed operator_coordinate: &PackageReviewOperatorCoordinate);
    field_projection_accessors!(borrowed producer_callable: &PackageReviewNominalIdentity);
    field_projection_accessors!(sliced arguments: &[PackageReviewSymbolicBoundaryApplicationArgument]);
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePolicyBoundaryApplicationRealization {
    pub operator_coordinate: PackageReviewOperatorCoordinate,
    pub requirement_identity: String, // Must match `operator_coordinate.matches_policy_requirement`.
    pub application: PackageReviewBoundaryApplication, // `Empty` for nongeneric/intrinsic, `Exact` for specialized.
    pub selected_plan_index: u32, // Indexes into `PackagePolicySelectedProviders::plans` in canonical order.
    pub realization: PackagePolicyBoundaryRealization,
}

impl PackagePolicyBoundaryApplicationRealization {
    field_projection_accessors!(borrowed operator_coordinate: &PackageReviewOperatorCoordinate);
    pub fn requirement_identity(&self) -> &str {
        &self.requirement_identity
    }
    field_projection_accessors!(borrowed application: &PackageReviewBoundaryApplication);
    field_projection_accessors!(copied selected_plan_index: u32);
    field_projection_accessors!(borrowed realization: &PackagePolicyBoundaryRealization);
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PackagePolicyBoundaryRealization {
    NongenericCheckedBody {
        declaration: PackageReviewNominalIdentity,
        realization: PackageReviewNominalIdentity,
    },
    SpecializedCheckedBody {
        declaration: PackageReviewNominalIdentity,
        template: PackageReviewNominalIdentity,
    },
    ExactCompilerIntrinsic {
        execution: PackageReviewCompilerIntrinsicExecution,
    },
}
