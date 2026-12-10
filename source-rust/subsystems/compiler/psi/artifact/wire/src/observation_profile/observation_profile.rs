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
pub use wire::{decode_observation_profile, encode_observation_profile};

use terminal_psi::{SemanticFingerprint, TerminalModule, TerminalPsiIdentity};

/// Independently decode a supplied observation profile, reconstruct the canonical profile
/// from a validated Psi module, and reject any changed association or non-canonical encoding.
pub fn verify_observation_profile(
    module: &TerminalModule,
    supplied: &[u8],
    expected_commitment: Option<SemanticFingerprint>,
) -> Result<ObservationProfile, ObservationProfileError> {
    let decoded = decode_observation_profile(supplied)?;
    check_expected_commitment(&decoded, expected_commitment)?;
    let derived = derive_observation_profile(module)?;
    compare_profiles(&decoded, &derived, supplied)?;
    Ok(decoded)
}

/// Same verification as [`verify_observation_profile`] for a module whose canonical
/// encoding and structural foundation have already been validated.
pub fn verify_observation_profile_for_validated_module(
    module: &TerminalModule,
    identity: TerminalPsiIdentity,
    supplied: &[u8],
    expected_commitment: Option<SemanticFingerprint>,
) -> Result<ObservationProfile, ObservationProfileError> {
    let decoded = decode_observation_profile(supplied)?;
    check_expected_commitment(&decoded, expected_commitment)?;
    let derived = derive_observation_profile_for_validated_module(module, identity)?;
    compare_profiles(&decoded, &derived, supplied)?;
    Ok(decoded)
}

fn check_expected_commitment(
    decoded: &ObservationProfile,
    expected_commitment: Option<SemanticFingerprint>,
) -> Result<(), ObservationProfileError> {
    if let Some(expected) = expected_commitment
        && decoded.identity.program_fingerprint != expected
    {
        return Err(ObservationProfileError::ExpectedCommitmentMismatch {
            expected,
            actual: decoded.identity.program_fingerprint,
        });
    }
    Ok(())
}

fn compare_profiles(
    decoded: &ObservationProfile,
    derived: &ObservationProfile,
    supplied: &[u8],
) -> Result<(), ObservationProfileError> {
    if decoded.identity.vocabulary_marker != derived.identity.vocabulary_marker {
        return Err(ObservationProfileError::ProfileMismatch(
            ObservationProfileMismatch::Vocabulary,
        ));
    }
    if decoded.identity.program_fingerprint != derived.identity.program_fingerprint {
        return Err(ObservationProfileError::ProfileMismatch(
            ObservationProfileMismatch::ModuleCommitment,
        ));
    }
    if decoded.root != derived.root {
        return Err(ObservationProfileError::ProfileMismatch(
            ObservationProfileMismatch::RootRow,
        ));
    }
    if decoded.crash_sites != derived.crash_sites {
        return Err(ObservationProfileError::ProfileMismatch(
            ObservationProfileMismatch::CrashSites,
        ));
    }
    if decoded.boundary_crash_sites != derived.boundary_crash_sites {
        return Err(ObservationProfileError::ProfileMismatch(
            ObservationProfileMismatch::BoundaryCrashSites,
        ));
    }
    if decoded.operation_crash_sites != derived.operation_crash_sites {
        return Err(ObservationProfileError::ProfileMismatch(
            ObservationProfileMismatch::OperationCrashSites,
        ));
    }
    if decoded.external_event_sites != derived.external_event_sites {
        return Err(ObservationProfileError::ProfileMismatch(
            ObservationProfileMismatch::ExternalEventSites,
        ));
    }
    if decoded.terminal_external_sites != derived.terminal_external_sites {
        return Err(ObservationProfileError::ProfileMismatch(
            ObservationProfileMismatch::TerminalExternalSites,
        ));
    }
    // `decode_observation_profile(supplied)` already verified that `decoded`
    // re-encodes byte-for-byte to `supplied`, and every field of `decoded`
    // matches `derived` above, so canonical encoding is already guaranteed.
    let _ = supplied;
    Ok(())
}
