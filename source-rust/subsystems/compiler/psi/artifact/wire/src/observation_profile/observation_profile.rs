// Static observation profile (`TerminalTraceV1`) for validated Psi modules.
//
// We bind a module's identity, mandatory single entry signature (group 2),
// explicit `Crash` terminator edges (group 3), declared `BoundaryCall` crash
// routes (group 4), trapping integer and non-finite float operations (group 5),
// ordinary external events (`BoundaryCall` and `PortWrite`, group 6), and
// non-crashing terminal-external transfers (`ProcessExit`, group 7) into one
// closed, canonical wire stream (`omega.terminal.observation-profile.v2`).
// When verifying a supplied profile, we decode it first (which enforces strict
// per-group ordering, closed tags, and byte-for-byte canonical re-encoding),
// check any caller-pinned commitment, independently derive the profile from
// the module, and compare every header field and row group for exact equality.

// Scope boundary: this profile covers only portable, executable modules with
// closed value comparison schemas. We intentionally refuse modules that carry
// an invocation scope, governed access plans, `PrivilegeExit` terminators,
// projected or additional structural input qualifications, callable or
// address-width scalar carriers, or unsupported hardware/atomic operations
// rather than silently treating them as internal.

// Provenance: wire layout and rejection rules are governed by
// `wiki/spec/terminal-psi/observations.md`. Round-trip, byte-tampering, and
// mismatch-detection tests live in `tests.rs`.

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
