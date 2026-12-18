// Inert representation policy records for one reviewed package and target.
//
// We group four canonically ordered tables under `PackagePolicyRepresentation`:
// local opaque `declarations`, public `producer_availability` conformances,
// closed `selected_availability` bindings chosen for this package, and per-call
// `demands` pairing an opaque type with its `PackagePolicyCallingPlan`. Offline
// consistency checks live in `validation`.

mod validation;

use crate::record::accessors::field_projection_accessors;
use crate::record::{
    PackagePolicyCallingPlan, PackagePolicyClosedConformanceApplication,
    PackagePolicyConformanceShape, PackageReviewNominalIdentity, PackageReviewNominalOwner,
    PackageReviewOpaqueRepresentationApplicationOrigin,
    PackageReviewOpaqueRepresentationCopyDisposition,
    PackageReviewOpaqueRepresentationLifecycleDisposition, PackageReviewRepresentationTarget,
};
use semantic_vocabulary::PackageKeyIdentity;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePolicyRepresentation {
    pub package: PackageKeyIdentity,
    pub target: PackageReviewRepresentationTarget,
    pub declarations: Vec<PackageReviewNominalIdentity>, // Sorted; every entry must be owned by `package`.
    pub producer_availability: Vec<PackagePolicyRepresentationAvailability>, // Sorted by `conformance.identity`.
    pub selected_availability: Vec<PackagePolicyRepresentationSelection>,    // Sorted by `opaque`.
    pub demands: Vec<PackagePolicyRepresentationDemand>, // Sorted by `compare_application` (calling app, then `opaque`).
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PackagePolicyRepresentationAvailability {
    pub opaque: PackageReviewNominalIdentity,
    pub conformance: PackagePolicyConformanceShape,
    pub carrier: PackageReviewNominalIdentity,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackagePolicyRepresentationSelection {
    pub opaque: PackageReviewNominalIdentity,
    pub carrier: PackageReviewNominalIdentity,
    pub selection_owner: PackageReviewNominalOwner,
    pub application: PackagePolicyClosedConformanceApplication,
    pub origin: PackageReviewOpaqueRepresentationApplicationOrigin,
    pub lifecycle: PackageReviewOpaqueRepresentationLifecycleDisposition,
    pub copy_disposition: PackageReviewOpaqueRepresentationCopyDisposition,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub struct PackagePolicyRepresentationDemand {
    pub opaque: PackageReviewNominalIdentity,
    pub calling: PackagePolicyCallingPlan,
}

impl PackagePolicyRepresentation {
    field_projection_accessors!(copied package: semantic_vocabulary::PackageKeyIdentity);
    field_projection_accessors!(copied target: PackageReviewRepresentationTarget);
    field_projection_accessors!(sliced declarations: &[PackageReviewNominalIdentity]);
    field_projection_accessors!(sliced producer_availability: &[PackagePolicyRepresentationAvailability]);
    field_projection_accessors!(sliced selected_availability: &[PackagePolicyRepresentationSelection]);
    field_projection_accessors!(sliced demands: &[PackagePolicyRepresentationDemand]);
}

impl PackagePolicyRepresentationAvailability {
    field_projection_accessors!(borrowed opaque: &PackageReviewNominalIdentity);
    field_projection_accessors!(borrowed conformance: &PackagePolicyConformanceShape);
    field_projection_accessors!(borrowed carrier: &PackageReviewNominalIdentity);
}

impl PackagePolicyRepresentationSelection {
    crate::record::accessors::opaque_representation_selection_accessors!();
}

impl PackagePolicyRepresentationDemand {
    pub fn compare_application(&self, other: &Self) -> std::cmp::Ordering {
        self.compare_calling_application(other)
            .then_with(|| self.opaque.cmp(&other.opaque))
    }

    fn compare_calling_application(&self, other: &Self) -> std::cmp::Ordering {
        (
            &self.calling.abi,
            &self.calling.boundary_trait,
            &self.calling.boundary_arguments,
            self.calling.boundary_lifetime_parameter_count,
            &self.calling.boundary_lifetime_arguments,
            self.calling.application_lifetime_parameter_count,
            &self.calling.requirement,
        )
            .cmp(&(
                &other.calling.abi,
                &other.calling.boundary_trait,
                &other.calling.boundary_arguments,
                other.calling.boundary_lifetime_parameter_count,
                &other.calling.boundary_lifetime_arguments,
                other.calling.application_lifetime_parameter_count,
                &other.calling.requirement,
            ))
    }

    field_projection_accessors!(borrowed opaque: &PackageReviewNominalIdentity);
    field_projection_accessors!(borrowed calling: &PackagePolicyCallingPlan);
}
