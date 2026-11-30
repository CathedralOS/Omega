use super::initialization::InitializationRejection;
use super::{ProviderStorageBinding, RuntimeProviderStorage};
use crate::boundary::errors::{TerminalInterpretError, malformed};
use access_admission::AccessResourceCompatibility;
use access_admission::ValidatedPlacement;
use access_admission::ValidatedResourceProfile;

impl RuntimeProviderStorage {
    pub(crate) fn prepare_view(
        &self,
        binding: ProviderStorageBinding,
        supplied: &ValidatedResourceProfile,
        placement: &ValidatedPlacement,
    ) -> Result<Result<AccessResourceCompatibility, InitializationRejection>, TerminalInterpretError>
    {
        if !self.binding_is_live(binding) {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "borrowed placement lost its live original backing",
            ));
        }
        let (allocation, profile, base) = self.live_provider_allocation(&binding)?;
        let required = placement.layout().size.ok_or(malformed())?;
        if required > binding.length {
            return Ok(Err(InitializationRejection::RangeTooSmall {
                required,
                available: binding.length,
            }));
        }
        let admitted =
            super::restrict_allocation_profile_for_access(allocation, profile, &binding)?;
        let mut actual = None;
        for profile in [supplied, &admitted] {
            let Ok(compatibility) = access_admission::validate_access_resources(placement, profile)
            else {
                return Ok(Err(InitializationRejection::IncompatibleSupply));
            };
            let congruence = compatibility.base_congruence();
            if !congruence.admits(base) {
                return Ok(Err(InitializationRejection::Misaligned {
                    modulus: congruence.modulus(),
                    residue: congruence.residue(),
                }));
            }
            actual = Some(compatibility);
        }
        Ok(Ok(actual.ok_or(malformed())?))
    }
}
