// Complete normalized callable surfaces and explicitly authored assumptions
// (`PackagePolicyCallables` and `PackagePolicyCallable`).
//
// Each callable carries the complete published service ceiling. Its origin
// distinguishes an authored empty bound from a checked body that omitted
// the clause. Recovery never substitutes observed behavior for a ceiling.
// `declared_synchronous_invocations` preserves published direct synchronous
// invocation ceilings using parameter ordinals or package-qualified service
// identities. `reachable_capability_flows` records flow modes across the
// reachable checked machine closure without exposing private helper identities.
//
// `PackagePolicyCallableConformance` keeps the caller's actual lifetime
// arguments separate from the requirement's alpha-normalized equality partition
// (`requirement_lifetime_partition`) so two calls with different caller
// lifetimes that induce the same equality pattern share a requirement shape.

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

/// A published service ceiling and whether the source supplied the clause.
/// Both forms carry a complete, canonical row, including the empty set.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PackagePolicyServiceReach {
    Declared(Vec<PackageReviewServiceIdentity>),
    Inferred(Vec<PackageReviewServiceIdentity>),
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
    pub conformance_bounds: Vec<PackageReviewConformanceBound>, // Declaration-ordered by `binder_ordinal`.
    pub parameters: Vec<PackageReviewSignatureParameter>,
    pub native_callback_parameters: Vec<crate::record::PackageReviewNativeCallbackParameter>, // Only allowed when `role == Boundary`.
    pub return_type: Option<PackageReviewTypeIdentity>,
    pub conformances: Vec<PackagePolicyCallableConformance>, // Strictly sorted.
    pub operator_realizations: Vec<PackageReviewOperatorRealization>, // Strictly sorted.
    pub requirement_realizations: Vec<crate::record::PackageReviewRequirementRealization>, // Strictly sorted; non-empty only for `CheckedBody`.
    pub contracts: Vec<PackageReviewCallableContract>,
    pub declared_service_reach: PackagePolicyServiceReach,
    pub service_reach_dependency: PackagePolicyServiceReachDependency,
    pub checked_service_reach: PackageReviewCheckedServiceReach,
    pub unresolved_installation_reaches: Vec<PackageReviewInstallationReach>, // Must be empty for `Public` callables.
    pub declared_synchronous_invocations: Option<Vec<PackageReviewSynchronousInvocation>>,
    pub realized_synchronous_invocations: Vec<PackageReviewSynchronousInvocation>,
    pub capability_flows: Vec<PackagePolicyCapabilityFlow>, // Sorted subset of `reachable_capability_flows`.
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

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackagePolicyCallableConformance {
    pub(crate) trait_identity: PackageReviewNominalIdentity,
    pub(crate) requirement_identity: PackageReviewNominalIdentity, // Must share `trait_identity.owner`.
    pub(crate) requirement_lifetime_partition: Vec<u32>, // Alpha-normalized equality partition of `trait_lifetime_arguments`.
    pub(crate) trait_lifetime_arguments: Vec<u32>, // Caller lifetime ordinals into the enclosing callable's telescope.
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

impl PackagePolicyServiceReachDependency {
    field_projection_accessors!(sliced concrete: &[PackageReviewServiceIdentity]);
    field_projection_accessors!(sliced parameters: &[u32]);
}
