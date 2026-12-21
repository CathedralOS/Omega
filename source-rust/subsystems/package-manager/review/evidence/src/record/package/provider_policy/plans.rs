// Selected provider plan and family containers for a package and target profile.

use crate::record::accessors::field_projection_accessors;
use crate::record::{
    PackagePolicyProviderFamily, PackagePolicyProviderRow, PackagePolicyServiceMethod,
    PackageReviewNominalIdentity, PackageReviewProviderGrantSelectorKind,
};
use semantic_vocabulary::PackageKeyIdentity;
use target::TargetProfile;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePolicySelectedProviders {
    pub package: PackageKeyIdentity,
    pub target: TargetProfile,
    pub plans: Vec<PackagePolicyProviderPlan>, // Strictly sorted by `PackagePolicyProviderPlan::compare_canonical`.
    pub families: Vec<PackagePolicyProviderFamily>, // Strictly sorted by `(family_identity, provider_type_declaration, target, authority, coverage)`.
    pub boundary_grants: Vec<PackagePolicyBoundaryGrant>,
    pub exports: Vec<PackagePolicyProviderExport>,
}

impl PackagePolicySelectedProviders {
    field_projection_accessors!(copied package: PackageKeyIdentity, target: TargetProfile);
    field_projection_accessors!(sliced plans: &[PackagePolicyProviderPlan]);
    field_projection_accessors!(sliced families: &[PackagePolicyProviderFamily]);
    field_projection_accessors!(sliced boundary_grants: &[PackagePolicyBoundaryGrant]);
    field_projection_accessors!(sliced exports: &[PackagePolicyProviderExport]);
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePolicyProviderPlan {
    pub plan_name: String,
    pub realizing_package: Option<PackageKeyIdentity>, // `None` for toolchain-settled plans.
    pub schema_declaration: PackageReviewNominalIdentity,
    pub schema_application: Option<crate::record::PackageReviewTypeIdentity>,
    pub provider_type: String,
    pub provider_type_declaration: Option<PackageReviewNominalIdentity>,
    pub provider_application: Option<crate::record::PackageReviewTypeIdentity>, // Requires `provider_type_declaration.is_some()`.
    pub target: String, // Must match `PackagePolicySelectedProviders::target.target_name()`.
    pub methods: Vec<PackagePolicyServiceMethod>, // Non-empty; 1:1 with `rows` by requirement identity.
    pub rows: Vec<PackagePolicyProviderRow>,      // Strictly sorted by `requirement`.
    pub grants: Vec<PackageReviewProviderGrantSelectorKind>, // Strictly sorted.
}

impl PackagePolicyProviderPlan {
    pub fn plan_name(&self) -> &str {
        &self.plan_name
    }

    field_projection_accessors!(borrowed schema_declaration: &PackageReviewNominalIdentity);

    pub fn provider_type(&self) -> &str {
        &self.provider_type
    }

    pub fn provider_type_declaration(&self) -> Option<&PackageReviewNominalIdentity> {
        self.provider_type_declaration.as_ref()
    }

    pub fn provider_application(&self) -> Option<&crate::record::PackageReviewTypeIdentity> {
        self.provider_application.as_ref()
    }

    pub fn target(&self) -> &str {
        &self.target
    }

    field_projection_accessors!(sliced methods: &[PackagePolicyServiceMethod]);
    field_projection_accessors!(sliced rows: &[PackagePolicyProviderRow]);
    field_projection_accessors!(sliced grants: &[PackageReviewProviderGrantSelectorKind]);
}

/// A checked supplier available to a loader, independent of static slot selection.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePolicyProviderExport {
    pub service: crate::record::PackageReviewServiceIdentity,
    pub provider: PackageReviewNominalIdentity,
    /// Closed requirement identity and the checked implementing callable.
    pub members: Vec<(String, PackageReviewNominalIdentity)>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum PackagePolicyBoundaryGrantKind {
    Provider,
    BoundaryRequirement,
    AcceptedMachine,
}

/// An executed Build acceptance, independent of target plan publication.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackagePolicyBoundaryGrant {
    pub issuer: PackageReviewNominalIdentity,
    pub kind: PackagePolicyBoundaryGrantKind,
    pub subject: PackageReviewNominalIdentity,
    pub application: Option<String>,
}
