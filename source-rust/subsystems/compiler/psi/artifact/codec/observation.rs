//! Bridge from an immutable [`ClosedTerminalModule`] to the canonical `TerminalTraceV1`
//! observation profile codec owned by `terminal_wire`.

use crate::ClosedTerminalModule;
use terminal_wire::{
    ObservationProfile, ObservationProfileError, SemanticFingerprint,
    derive_observation_profile_for_validated_module, encode_observation_profile,
    verify_observation_profile_for_validated_module,
};

impl ClosedTerminalModule {
    /// Derive the typed `TerminalTraceV1` observation profile from the same immutable
    /// module that owns the semantic fingerprint. This operation does not authorize execution.
    pub fn derive_observation_profile(
        &self,
    ) -> Result<ObservationProfile, ObservationProfileError> {
        let mut reopened = None;
        let closed = self.validated_for_observation(&mut reopened)?;
        derive_observation_profile_for_validated_module(closed.module(), closed.identity())
    }

    /// Derive and encode the canonical `omega.terminal.observation-profile.v2` bytes from
    /// this closed module. This operation does not authorize execution.
    pub fn observation_profile(&self) -> Result<Vec<u8>, String> {
        let profile = self
            .derive_observation_profile()
            .map_err(|error| error.to_string())?;
        encode_observation_profile(&profile).map_err(|error| error.to_string())
    }

    /// Decode a supplied profile into typed rows, independently reconstruct the canonical
    /// profile from this closed module, and reject any changed association or trailing bytes.
    pub fn verify_observation_profile(&self, supplied: &[u8]) -> Result<(), String> {
        self.verify_observation_profile_with_commitment(supplied, None)
            .map(|_| ())
            .map_err(|error| error.to_string())
    }

    /// Decode a supplied profile, check an optional authenticated expected commitment,
    /// independently reconstruct the module's canonical profile, and return the verified rows.
    pub fn verify_observation_profile_with_commitment(
        &self,
        supplied: &[u8],
        expected_commitment: Option<SemanticFingerprint>,
    ) -> Result<ObservationProfile, ObservationProfileError> {
        let mut reopened = None;
        let closed = self.validated_for_observation(&mut reopened)?;
        verify_observation_profile_for_validated_module(
            closed.module(),
            closed.identity(),
            supplied,
            expected_commitment,
        )
    }

    fn validated_for_observation<'a>(
        &'a self,
        reopened: &'a mut Option<Self>,
    ) -> Result<&'a Self, ObservationProfileError> {
        // Local construction checks the encoding. Decoding the bytes additionally
        // checks the structural foundation that identifies each observable site.
        if self.load_account().is_some() {
            Ok(self)
        } else {
            Ok(reopened.insert(Self::from_semantic_bytes(self.semantic_bytes())?))
        }
    }
}
