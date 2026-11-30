//! Canonical static observation profile (`TerminalTraceV1`) for validated Psi modules.
//!
//! A profile binds the module's identity, mandatory entry signature, crash edges,
//! declared boundary crash routes, trapping operations, ordinary external events,
//! and terminal-external transfers in one closed wire format. Consumers decode a
//! supplied profile, independently reconstruct the module's profile, and compare
//! every row group and canonical byte representation.

mod classification;
mod derive;
mod model;
pub(crate) mod wire;

#[cfg(test)]
mod tests;

pub use derive::{derive_observation_profile, derive_observation_profile_for_validated_module};
pub use model::{
    OBSERVATION_PROFILE_DOMAIN, OBSERVATION_PROFILE_SCHEMA_VERSION, ObservationBoundaryCrashSite,
    ObservationComparisonRule, ObservationCrashSite, ObservationEdgeSite,
    ObservationExternalEventKind, ObservationExternalEventSite, ObservationInputSchema,
    ObservationOperationCrashSite, ObservationOperationSite, ObservationProfile,
    ObservationProfileError, ObservationProfileMismatch, ObservationResultSchema,
    ObservationRootRow, ObservationScalarSchema, ObservationStructuralSchema,
    ObservationTerminalExternalSite, ObservationTrapDenotation,
};
pub use wire::{
    decode_observation_profile, encode_observation_profile, verify_observation_profile,
    verify_observation_profile_for_validated_module,
};
