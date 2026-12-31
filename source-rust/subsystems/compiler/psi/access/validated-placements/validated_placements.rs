#![deny(clippy::wildcard_enum_match_arm)]
// Placement admission and resource-compatibility validation for Terminal Psi access plans.
//
// `validate_placement` joins an independently validated `LayoutPlanReport` with complete
// per-field `AccessFields` decisions and a `BoundaryReach` to mint a sealed
// `ValidatedPlacement`. It validates field geometry and permissions through
// `validate_access_fields`, computes a non-authoritative 64-bit compatibility fingerprint
// (`PlacementId`), and seals the result with a SHA-256 `ExtentContentInterpretation`
// commitment. Sibling submodules normalize backing `ResourceProfile`s, check placement-to-
// resource supply and base-address congruence, and validate multi-cell run relocations.
//
// Scope: this crate validates and seals placement and resource-supply facts. It does not
// authorize live runtime operations (that belongs to the interpreter's `storage_access`
// module) and does not invent layout, supply, or permissions from raw policy vocabulary.
// This crate forbids `unsafe` code.
#![forbid(unsafe_code)]
use crate::plan_policy::normalized_identities::{
    authoritative_access_interpretation, non_authoritative_access_compatibility_fingerprint,
};
pub(crate) use ::wire::digest_encoder;
use access_vocabulary::*;
use layout_plans::LayoutPlanReport;

mod access_fields;
mod device_access;
mod executable_installation;
mod plan;
mod plan_policy;
mod resources;
pub use access_fields::{
    AccessFieldEntry, AccessFieldKey, AccessFields, AccessFieldsId, EffectFootprint,
    FieldAccessDescriptor, FieldRegion, LogicalFieldExtent, LogicalFieldFragment,
    RelativeEffectFootprint, ValidatedAccessFields,
};
pub use device_access::{
    ConfinementReceipt, ExternalLoanCompletion, ExternalLoanDirection, ExternalLoanGrant,
    OrderingEvent, OrderingRole, RestoredCpuCustody, complete_external_loan,
    validate_acquisition_consumes_completion, validate_external_loan_transfer,
    validate_publication_before_notification,
};
pub use executable_installation::{
    AdmittedExecutableQualification, CodePlacement, CodePlacementPhase, InstallationAudience,
    InstallationProviderReport, RetirementCompletionFacts, WriteXorExecuteMode,
    admit_executable_artifact, executable_placement_id,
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
                .map_err(|diagnostic| AccessPlanDiagnostic(diagnostic.0))?,
                // Seeded with a zero commitment; overwritten immediately below once `validated`
                // is assembled so `authoritative_access_interpretation` can hash the full struct.
                [0; 32],
            ),
        layout,
        access,
        reach,
    };
    validated.content_interpretation = authoritative_access_interpretation(&validated);
    Ok(validated)
}
