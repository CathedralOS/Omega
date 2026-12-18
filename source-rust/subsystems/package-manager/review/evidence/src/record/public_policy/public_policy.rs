// Complete public declaration surface (`PackagePolicyPublicApi`) and shared
// generic binder telescope types (`PackagePolicyTypeParameter`,
// `PackagePolicyMachineParameterSignature`). Every declaration family in
// `PackagePolicyPublicApi` is strictly ordered by its canonical nominal or
// operator coordinate and owned by the baseline package.
//
// Individual declaration shapes live in `declarations`, projection accessors in
// `getters`, and canonical structural validation in `validation`.

mod declarations;
mod getters;
pub(in crate::record) mod validation;

use super::{PackageReviewConstShape, PackageReviewPropositionShape};
use crate::record::accessors::field_projection_accessors;
use crate::record::{
    PackagePolicyCrashRoute, PackagePolicyTermination, PackageReviewCallableContract,
    PackageReviewDataProperties, PackageReviewNominalIdentity,
    PackageReviewPropositionParameterSignature, PackageReviewServiceIdentity,
    PackageReviewSignatureParameter, PackageReviewSynchronousInvocation, PackageReviewTypeIdentity,
};
pub(crate) use declarations::PackagePolicyOperatorShape;
pub use declarations::{
    PackagePolicyConformanceShape, PackagePolicyDataShape, PackagePolicyDomainShape,
    PackagePolicyMathematicalDefinition, PackagePolicyTraitRequirement, PackagePolicyTraitShape,
    PackagePolicyTypeAlias,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePolicyPublicApi {
    pub traits: Vec<PackagePolicyTraitShape>, // Strictly sorted by `identity`.
    pub conformances: Vec<PackagePolicyConformanceShape>, // Strictly sorted by `identity`.
    pub domains: Vec<PackagePolicyDomainShape>, // Strictly sorted by `identity`.
    pub propositions: Vec<PackageReviewPropositionShape>, // Strictly sorted by `identity`.
    pub mathematical_definitions: Vec<PackagePolicyMathematicalDefinition>, // Strictly sorted by `identity`.
    pub consts: Vec<PackageReviewConstShape>, // Strictly sorted by `identity`.
    pub operators: Vec<PackagePolicyOperatorShape>, // Strictly sorted by `coordinate`.
    pub data: Vec<PackagePolicyDataShape>,    // Strictly sorted by `identity`.
    pub type_aliases: Vec<PackagePolicyTypeAlias>, // Strictly sorted by `identity`.
}

impl PackagePolicyPublicApi {
    field_projection_accessors!(sliced traits: &[PackagePolicyTraitShape]);
    field_projection_accessors!(sliced conformances: &[PackagePolicyConformanceShape]);
    field_projection_accessors!(sliced domains: &[PackagePolicyDomainShape]);
    field_projection_accessors!(sliced propositions: &[PackageReviewPropositionShape]);
    field_projection_accessors!(sliced consts: &[PackageReviewConstShape]);
    field_projection_accessors!(sliced operators: &[PackagePolicyOperatorShape]);
    field_projection_accessors!(sliced data: &[PackagePolicyDataShape]);
    field_projection_accessors!(sliced type_aliases: &[PackagePolicyTypeAlias]);
}

// Public policy type parameters, machine parameter contracts, and signature telescopes.

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackagePolicyTypeParameter {
    pub kind: PackagePolicyTypeParameterKind,
    pub bounds: PackageReviewDataProperties,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackagePolicyTypeParameterKind {
    Type,
    Implementation, // Positional code selection linked to the owner's conformance bounds.
    Const(PackageReviewTypeIdentity),
    Value(PackageReviewTypeIdentity), // Runtime-capable value binder preserving authored kind rather than strengthening to `const`.
    Machine(PackagePolicyMachineParameterContract),
    Proposition(PackageReviewPropositionParameterSignature),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackagePolicyMachineParameterContract {
    RequirementIdentity,
    Nominal {
        trait_identity: PackageReviewNominalIdentity,
        requirement_identity: PackageReviewNominalIdentity,
        trait_arguments: Vec<PackageReviewTypeIdentity>,
    },
    Structural(PackagePolicyMachineParameterSignature),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackagePolicyMachineParameterSignature {
    pub lifetime_parameter_count: usize,
    pub type_parameters: Vec<PackagePolicyTypeParameter>,
    pub conformance_bounds: Vec<crate::record::PackageReviewConformanceBound>,
    pub parameters: Vec<PackageReviewSignatureParameter>,
    pub return_type: Option<PackageReviewTypeIdentity>,
    pub contracts: Vec<PackageReviewCallableContract>,
    /// None is open; Some(empty) is an explicit empty ceiling.
    pub published_crash: Option<Vec<PackagePolicyCrashRoute>>,
    pub service_reach: Option<Vec<PackageReviewServiceIdentity>>, // `None` is open; `Some([])` is an explicit empty ceiling.
    pub service_reach_is_installation_bound: bool,
    pub synchronous_invocations: Vec<PackageReviewSynchronousInvocation>,
    pub suspends: bool,
    pub blocks: bool,
    pub termination: PackagePolicyTermination,
}

impl PackagePolicyTypeParameter {
    field_projection_accessors!(borrowed kind: &PackagePolicyTypeParameterKind);
    field_projection_accessors!(copied bounds: PackageReviewDataProperties);
}
impl PackagePolicyMachineParameterContract {}
impl PackagePolicyMachineParameterSignature {
    field_projection_accessors!(copied lifetime_parameter_count: usize);
    field_projection_accessors!(sliced type_parameters: &[PackagePolicyTypeParameter]);
    field_projection_accessors!(sliced conformance_bounds: &[crate::record::PackageReviewConformanceBound]);
    field_projection_accessors!(sliced parameters: &[PackageReviewSignatureParameter]);
    crate::record::accessors::package_policy_callable_signature_accessors!(optional_ceilings);
}
