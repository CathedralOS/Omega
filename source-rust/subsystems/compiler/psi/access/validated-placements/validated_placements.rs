//! Admit complete access decisions against explicit layout and resource inputs.
//! Geometry, provenance and commitment checks retain private issuance. Runtime
//! operation authorization belongs to the interpreter's `storage_access` module; raw policy is vocabulary.
#![forbid(unsafe_code)]
use crate::plan_policy::normalized_identities::{
    authoritative_access_interpretation, non_authoritative_access_compatibility_fingerprint,
};
pub(crate) use ::wire::digest_encoder;
use access_vocabulary::*;
use layout_plans::LayoutPlanReport;

mod access_fields;
mod plan;
mod plan_policy;
mod resources;
pub use access_fields::{
    AccessFieldEntry, AccessFieldKey, AccessFields, AccessFieldsId, EffectFootprint,
    FieldAccessDescriptor, FieldRegion, LogicalFieldExtent, LogicalFieldFragment,
    RelativeEffectFootprint, ValidatedAccessFields,
};
pub use plan::{
    AccessPlan, PlacementId, PlacementSnapshot, ValidatedPlacement, normalize_access_plan,
};
pub use plan_policy::access_fields_validation::validate_access_fields;
pub use resources::resource_compatibility::{
    AccessResourceCompatibility, BaseCongruence, EffectiveFieldSupply, EffectiveSupplyKind,
    InitializationResourceCompatibility, require_stable_region_supply, validate_access_resources,
    validate_initialization_resources,
};
pub use resources::resource_profile::{ResourceProfileId, ValidatedResourceProfile};
pub use resources::resource_profile_validation::validate_resource_profile;
pub use resources::run_relocation::validate_run_relocation_resources;
#[cfg(any(test, feature = "test-support"))]
pub mod test_support;
#[cfg(test)]
mod tests;

/// Join an independently validated layout with complete physical operation
/// decisions. Semantic policy normalization does not call this to invent
/// layout, supply, issuance or permission.
pub fn validate_placement(
    layout: LayoutPlanReport,
    access: AccessFields,
    reach: BoundaryReach,
) -> Result<ValidatedPlacement, AccessPlanDiagnostic> {
    let access = validate_access_fields(access, &layout)?;
    let identity = non_authoritative_access_compatibility_fingerprint(access.identity(), &reach);
    let mut validated = ValidatedPlacement {
        identity,
        content_interpretation:
            access_vocabulary::extent_contracts::ExtentContentInterpretation::from_sha256_commitment(
                access_vocabulary::extent_contracts::ExtentContentInterpretationId::from_normalized_identity(
                    identity.compatibility_fingerprint(),
                )
                .map_err(|diagnostic| AccessPlanDiagnostic(diagnostic.to_string()))?,
                [0; 32],
            ),
        layout,
        access,
        reach,
    };
    validated.content_interpretation = authoritative_access_interpretation(&validated);
    Ok(validated)
}
