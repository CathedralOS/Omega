// Complete public declaration meaning (`PackagePolicyPublicApi`), independent
// of legacy review bytes.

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
    pub traits: Vec<PackagePolicyTraitShape>,
    pub conformances: Vec<PackagePolicyConformanceShape>,
    pub domains: Vec<PackagePolicyDomainShape>,
    pub propositions: Vec<PackageReviewPropositionShape>,
    pub mathematical_definitions: Vec<PackagePolicyMathematicalDefinition>,
    pub consts: Vec<PackageReviewConstShape>,
    pub operators: Vec<PackagePolicyOperatorShape>,
    pub data: Vec<PackagePolicyDataShape>,
    /// Older baseline formats did not describe aliases, even when a package declared them.
    pub type_aliases: Option<Vec<PackagePolicyTypeAlias>>,
}

impl PackagePolicyPublicApi {
    pub(crate) fn mathematical_definitions_for_version(
        &self,
        version: u16,
    ) -> Result<Option<&[PackagePolicyMathematicalDefinition]>, &'static str> {
        if version >= crate::encoding::BASELINE_WITH_MATHEMATICAL_DEFINITIONS {
            Ok(Some(&self.mathematical_definitions))
        } else if self.mathematical_definitions.is_empty() {
            Ok(None)
        } else {
            Err("this policy version cannot describe mathematical definitions")
        }
    }

    pub(crate) fn type_aliases_for_version(
        &self,
        version: u16,
    ) -> Result<Option<&[PackagePolicyTypeAlias]>, &'static str> {
        use crate::encoding::{
            BASELINE_WITH_TYPE_ALIASES, BASELINE_WITHOUT_STRUCTURAL_PARAMETERS,
            PACKAGE_POLICY_BASELINE_VERSION,
        };
        match (version, self.type_aliases.as_deref()) {
            (BASELINE_WITHOUT_STRUCTURAL_PARAMETERS..BASELINE_WITH_TYPE_ALIASES, None) => Ok(None),
            (BASELINE_WITH_TYPE_ALIASES..=PACKAGE_POLICY_BASELINE_VERSION, Some(aliases)) => {
                Ok(Some(aliases))
            }
            _ => Err("public type alias inventory disagrees with its policy version"),
        }
    }

    field_projection_accessors!(sliced traits: &[PackagePolicyTraitShape]);
    field_projection_accessors!(sliced conformances: &[PackagePolicyConformanceShape]);
    field_projection_accessors!(sliced domains: &[PackagePolicyDomainShape]);
    field_projection_accessors!(sliced propositions: &[PackageReviewPropositionShape]);
    field_projection_accessors!(sliced consts: &[PackageReviewConstShape]);
    field_projection_accessors!(sliced operators: &[PackagePolicyOperatorShape]);
    field_projection_accessors!(sliced data: &[PackagePolicyDataShape]);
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
    pub service_reach: Option<Vec<PackageReviewServiceIdentity>>,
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
