// Complete normalized callable surfaces and explicitly authored assumptions
// (`PackagePolicyCallables` and `PackagePolicyCallable`).
//
// Checked bodies retain their authored `declared_service_reach` ceiling
// (including explicit empty) or `None` for inference, while bodyless supplies
// retain their governing published ceiling without inferring authority from an
// unknown body. `declared_synchronous_invocations` preserves published direct
// synchronous-invocation ceilings using parameter ordinals or package-qualified
// service identities. `reachable_capability_flows` records flow modes across
// the reachable checked machine closure without exposing private helper
// identities.

use crate::record::accessors::field_projection_accessors;
use crate::record::{
    PackagePolicyCapabilityFlow, PackagePolicyCrash, PackagePolicyMutation,
    PackagePolicyTermination, PackagePolicyTypeParameter, PackageReviewCallableContract,
    PackageReviewCallableSupply, PackageReviewCheckedServiceReach, PackageReviewConformanceBound,
    PackageReviewInstallationReach, PackageReviewNominalIdentity, PackageReviewOperatorRealization,
    PackageReviewServiceIdentity, PackageReviewSignatureParameter,
    PackageReviewSynchronousInvocation, PackageReviewTypeIdentity,
};
use semantic_vocabulary::PackageKeyIdentity;
use target::TargetProfile;
mod getters;
pub(in crate::record) mod validation;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePolicyCallables {
    pub package: PackageKeyIdentity,
    pub target: TargetProfile,
    pub callables: Vec<PackagePolicyCallable>,
}

impl PackagePolicyCallables {
    field_projection_accessors!(copied package: semantic_vocabulary::PackageKeyIdentity);
    field_projection_accessors!(copied target: target::TargetProfile);
    field_projection_accessors!(sliced callables: &[PackagePolicyCallable]);
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackagePolicyCallableRole {
    Boundary,
    Public,
    Build,
    PrivateAssumption,
    PrivateExternal,
    PrivateChecked,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePolicyCallable {
    pub target_context: crate::record::PackagePolicyTargetContext,
    pub role: PackagePolicyCallableRole,
    pub identity: PackageReviewNominalIdentity,
    pub supply: PackageReviewCallableSupply,
    pub spelling: Option<language_core::OperatorSpelling>, // Declared token binding, separate from selected operator realizations.
    pub lifetime_parameter_count: usize,
    pub type_parameters: Vec<PackagePolicyTypeParameter>,
    pub conformance_bounds: Vec<PackageReviewConformanceBound>,
    pub parameters: Vec<PackageReviewSignatureParameter>,
    pub native_callback_parameters: Vec<crate::record::PackageReviewNativeCallbackParameter>,
    pub return_type: Option<PackageReviewTypeIdentity>,
    pub conformances: Vec<PackagePolicyCallableConformance>,
    pub operator_realizations: Vec<PackageReviewOperatorRealization>,
    pub requirement_realizations: Vec<crate::record::PackageReviewRequirementRealization>,
    pub contracts: Vec<PackageReviewCallableContract>,
    pub declared_service_reach: Option<Vec<PackageReviewServiceIdentity>>,
    pub service_reach_dependency: PackagePolicyServiceReachDependency,
    pub checked_service_reach: PackageReviewCheckedServiceReach,
    pub unresolved_installation_reaches: Vec<PackageReviewInstallationReach>,
    pub declared_synchronous_invocations: Option<Vec<PackageReviewSynchronousInvocation>>,
    pub realized_synchronous_invocations: Vec<PackageReviewSynchronousInvocation>,
    pub capability_flows: Vec<PackagePolicyCapabilityFlow>,
    pub reachable_capability_flows: Vec<PackagePolicyCapabilityFlow>,
    pub checked_may_suspend: bool,
    pub checked_may_block: bool,
    pub declared_may_suspend: Option<bool>,
    pub declared_may_block: Option<bool>,
    pub declared_termination: Option<PackagePolicyTermination>,
    pub checked_termination: PackagePolicyTermination,
    pub checked_crash: PackagePolicyCrash,
    pub mutation: PackagePolicyMutation,
}

// Callable conformance claims (`PackagePolicyCallableConformance`), keeping
// caller lifetime choices distinct from the requirement's alpha-normalized
// equality partition.

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackagePolicyCallableConformance {
    pub(crate) trait_identity: PackageReviewNominalIdentity,
    pub(crate) requirement_identity: PackageReviewNominalIdentity,
    pub(crate) requirement_lifetime_partition: Vec<u32>,
    pub(crate) trait_lifetime_arguments: Vec<u32>,
    pub(crate) arguments: Vec<PackageReviewTypeIdentity>,
    pub(crate) alias: Option<String>,
}

impl PackagePolicyCallableConformance {
    pub fn new(
        trait_identity: PackageReviewNominalIdentity,
        requirement_identity: PackageReviewNominalIdentity,
        trait_lifetime_arguments: Vec<u32>,
        arguments: Vec<PackageReviewTypeIdentity>,
        alias: Option<String>,
    ) -> Self {
        Self {
            trait_identity,
            requirement_identity,
            requirement_lifetime_partition:
                application_identity::type_identity::normalize_requirement_lifetime_partition(
                    &trait_lifetime_arguments,
                ),
            trait_lifetime_arguments,
            arguments,
            alias,
        }
    }

    field_projection_accessors!(borrowed trait_identity: &PackageReviewNominalIdentity);
    field_projection_accessors!(borrowed requirement_identity: &PackageReviewNominalIdentity);
    field_projection_accessors!(sliced requirement_lifetime_partition: &[u32]);
    field_projection_accessors!(sliced trait_lifetime_arguments: &[u32]);
    field_projection_accessors!(sliced arguments: &[PackageReviewTypeIdentity]);
    pub fn alias(&self) -> Option<&str> {
        self.alias.as_deref()
    }
}

/// The exact requirement invoked through a record in the static telescope.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackagePolicyReachMember {
    pub parameter: u32,
    pub declaring_trait: PackageReviewNominalIdentity,
    pub trait_application: PackageReviewTypeIdentity,
    pub requirement: PackageReviewNominalIdentity,
    pub arguments: Vec<PackageReviewTypeIdentity>,
}

#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct PackagePolicyServiceReachDependency {
    pub concrete: Vec<PackageReviewServiceIdentity>,
    pub parameters: Vec<u32>,
    pub members: Vec<PackagePolicyReachMember>,
}

impl PackagePolicyCallable {
    pub(crate) fn minimum_reach_schema(&self) -> u16 {
        use crate::encoding::{
            BASELINE_WITH_REACH_MEMBERS, BASELINE_WITH_STRUCTURAL_CALLBACK_REACH,
            BASELINE_WITHOUT_STRUCTURAL_PARAMETERS,
        };
        use crate::record::{
            PackagePolicyMachineParameterContract, PackagePolicyTypeParameterKind,
        };
        if self
            .service_reach_dependency
            .parameters
            .iter()
            .any(|&ordinal| {
                matches!(
                    self.type_parameters
                        .get(ordinal as usize)
                        .map(|parameter| &parameter.kind),
                    Some(PackagePolicyTypeParameterKind::Machine(
                        PackagePolicyMachineParameterContract::Structural(_)
                    ))
                )
            })
        {
            BASELINE_WITH_STRUCTURAL_CALLBACK_REACH
        } else if !self.service_reach_dependency.members.is_empty() {
            BASELINE_WITH_REACH_MEMBERS
        } else {
            BASELINE_WITHOUT_STRUCTURAL_PARAMETERS
        }
    }
}

impl PackagePolicyCallables {
    pub(crate) fn minimum_reach_schema(&self) -> u16 {
        self.callables
            .iter()
            .map(PackagePolicyCallable::minimum_reach_schema)
            .max()
            .unwrap_or(crate::encoding::BASELINE_WITHOUT_STRUCTURAL_PARAMETERS)
    }
}

impl PackagePolicyServiceReachDependency {
    field_projection_accessors!(sliced concrete: &[PackageReviewServiceIdentity]);
    field_projection_accessors!(sliced parameters: &[u32]);
}
