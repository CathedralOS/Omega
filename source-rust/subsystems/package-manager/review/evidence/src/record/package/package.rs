// Package-level review records covering boundary application demands and
// realizations, normalized callable policies, selected provider plans, and
// terminal service permissions. Each submodule owns its canonical structure
// validation so the review layer can check policy integrity without replaying
// compiler state.
//
// `PackageReviewCheckedServiceReach` lives at this level because both callable
// policy and package-level projections inspect whether a callable has a checked
// body and how its realized reach bounds its concrete reach.

mod boundary_policy;
pub(in crate::record) mod callable_policy;

use super::PackageReviewServiceIdentity;
pub(crate) use boundary_policy::PackagePolicyBoundaryApplicationDemand;
pub use boundary_policy::{
    PackagePolicyBoundaryApplicationRealization, PackagePolicyBoundaryApplications,
    PackagePolicyBoundaryRealization,
};
pub use callable_policy::{
    PackagePolicyCallable, PackagePolicyCallableConformance, PackagePolicyCallableRole,
    PackagePolicyCallables, PackagePolicyReachMember, PackagePolicyServiceReachDependency,
};
pub use provider_policy::{
    PackagePolicyBoundaryGrant, PackagePolicyBoundaryGrantKind, PackagePolicyProviderBinding,
    PackagePolicyProviderEvaluatedSyscall, PackagePolicyProviderExport, PackagePolicyProviderPlan,
    PackagePolicyProviderRow, PackagePolicySelectedProviders, PackagePolicyServiceAuthority,
    PackagePolicyServiceMethod, PackagePolicyServiceSignature,
};
pub(crate) use provider_policy::{
    PackagePolicyProviderFamily, PackagePolicyServiceProgressRoute, validate_native_service_method,
};
#[cfg(any(test, feature = "full-policy-recovery"))]
pub(crate) use provider_policy::{
    PackagePolicyProviderFamilyCoordinate, PackagePolicyServiceProgressPremise,
};
pub use providers::{
    PackageReviewBoundaryApplication, PackageReviewCompilerIntrinsicExecution,
    PackageReviewProviderGrantSelectorKind, PackageReviewSelectedInstallationReach,
};
pub(crate) use providers::{
    PackageReviewBoundaryApplicationArgument, PackageReviewProviderFamilyCoverage,
    PackageReviewProviderSelectionAuthority, PackageReviewSymbolicBoundaryApplicationArgument,
};
pub use terminal_permissions::{
    PackagePolicyTerminalPermission, PackagePolicyTerminalPermissions, PackagePolicyTerminalService,
};
mod provider_policy;
mod providers;
mod terminal_permissions;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PackageReviewCheckedServiceReach {
    NoCheckedBody,
    CheckedBody {
        realized: Vec<PackageReviewServiceIdentity>, // Sorted superset of `concrete`; fallback when `declared_service_reach` is `None`.
        concrete: Vec<PackageReviewServiceIdentity>, // Sorted subset of `realized`.
    },
}

impl PackageReviewCheckedServiceReach {
    pub fn realized(&self) -> Option<&[PackageReviewServiceIdentity]> {
        match self {
            Self::NoCheckedBody => None,
            Self::CheckedBody { realized, .. } => Some(realized),
        }
    }

    pub fn concrete(&self) -> Option<&[PackageReviewServiceIdentity]> {
        match self {
            Self::NoCheckedBody => None,
            Self::CheckedBody { concrete, .. } => Some(concrete),
        }
    }
}
