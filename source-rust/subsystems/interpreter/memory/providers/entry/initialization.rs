// Validates placement size, base congruence, and resource-profile compatibility before staging an initial provider image or encoding a rejection reason.

use super::{ProviderStorageBinding, ProviderStorageSlot, RuntimeProviderStorage};
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{
    StructuralRuntimePlace, StructuralScalarRuntimeField, TerminalScalarValue,
};
use crate::storage::byte_sequences::storage::ByteSequenceStorage;
use crate::storage::primitive_storage::PrimitiveStorageEndpoint;
use crate::storage::record::storage::ConstructorStorage;
use access_admission::InitializationResourceCompatibility;
use access_admission::ValidatedPlacement;
use access_admission::ValidatedResourceProfile;
use access_admission::validate_initialization_resources;
use semantic_vocabulary::IntegerValue;
use terminal_psi::{StructuralCaseDeclaration, StructuralFieldDeclaration, StructuralPathSegment};

#[derive(Debug)]
pub(crate) enum InitializationRejection {
    RangeTooSmall { required: u64, available: u64 },
    Misaligned { modulus: u64, residue: u64 },
    IncompatibleSupply,
}

pub(crate) struct PreparedProviderImage {
    pub(crate) binding: ProviderStorageBinding,
    pub(crate) image: ByteSequenceStorage,
    pub(crate) compatibility: InitializationResourceCompatibility,
}

impl RuntimeProviderStorage {
    pub(crate) fn prepare_initial_image(
        &mut self,
        binding: ProviderStorageBinding,
        supplied: ValidatedResourceProfile,
        placement: &ValidatedPlacement,
        image: ByteSequenceStorage,
    ) -> Result<Result<PreparedProviderImage, InitializationRejection>, TerminalInterpretError>
    {
        let required = placement.layout().size.ok_or(malformed())?;
        if u64::try_from(image.bytes().len()).ok() != Some(required) {
            return Err(malformed());
        }
        let ProviderStorageSlot::Live {
            allocation,
            profile,
            ..
        } = self.allocations.get_mut(binding.allocation)
        else {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "initialization allocation retired before staging",
            ));
        };
        let end = binding
            .offset
            .checked_add(binding.length)
            .ok_or(malformed())?;
        let bytes = allocation
            .bytes
            .read()
            .map_err(TerminalInterpretError::ResidentStorage)?;
        if end > allocation.extent.length()
            || usize::try_from(end)
                .ok()
                .is_none_or(|end| end > bytes.len())
        {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "initialization window exceeds its original allocation",
            ));
        }
        if required > binding.length {
            return Ok(Err(InitializationRejection::RangeTooSmall {
                required,
                available: binding.length,
            }));
        }
        let base = allocation
            .extent
            .base()
            .checked_add(binding.offset)
            .ok_or(malformed())?;
        let check_profile = |candidate: &ValidatedResourceProfile| {
            let Ok(compatibility) = validate_initialization_resources(placement, candidate) else {
                return Err(InitializationRejection::IncompatibleSupply);
            };
            let congruence = compatibility.placement().base_congruence();
            if !congruence.admits(base) {
                return Err(InitializationRejection::Misaligned {
                    modulus: congruence.modulus(),
                    residue: congruence.residue(),
                });
            }
            Ok(compatibility)
        };
        // Validate against both the caller-supplied profile and the allocation's
        // admitted profile restricted to this mutable loan so neither can widen
        // capabilities beyond what the host actually granted.
        if let Err(rejection) = check_profile(&supplied) {
            return Ok(Err(rejection));
        }
        let Ok(loan) = allocation.extent.loan_mut(binding.offset, binding.length) else {
            return Ok(Err(InitializationRejection::IncompatibleSupply));
        };
        let Ok(admitted) = profile.restrict_to_loan(&loan) else {
            return Ok(Err(InitializationRejection::IncompatibleSupply));
        };
        let compatibility = match check_profile(&admitted) {
            Ok(compatibility) => compatibility,
            Err(rejection) => return Ok(Err(rejection)),
        };
        Ok(Ok(PreparedProviderImage {
            binding,
            image,
            compatibility,
        }))
    }
}

pub(crate) fn stage_rejection_failure(
    storage: &mut ConstructorStorage,
    rejection: InitializationRejection,
    failures: &[StructuralCaseDeclaration; 3],
    reason_field: &StructuralFieldDeclaration,
    opaque_identity: u64,
    result_case: semantic_vocabulary::StructuralCaseId,
) -> Result<(), TerminalInterpretError> {
    let (failure, coordinates) = match rejection {
        InitializationRejection::RangeTooSmall {
            required,
            available,
        } => (&failures[0], vec![required, available]),
        InitializationRejection::Misaligned { modulus, residue } => {
            (&failures[1], vec![modulus, residue])
        }
        InitializationRejection::IncompatibleSupply => (&failures[2], Vec::new()),
    };
    let reason = StructuralRuntimePlace {
        opaque_identity,
        path: vec![
            StructuralPathSegment::Case(result_case),
            StructuralPathSegment::Field(reason_field.identity),
        ],
    };
    storage.stage_case(
        reason.clone(),
        reason_field.field_type.as_structural().ok_or(malformed())?,
        failure.id,
    )?;
    for (field, coordinate) in failure.fields.iter().zip(coordinates) {
        storage.stage_scalar_endpoint(
            &PrimitiveStorageEndpoint::ScalarField(StructuralScalarRuntimeField::case_payload(
                reason.clone(),
                field.id,
            )),
            TerminalScalarValue::Integer {
                scalar_type: field
                    .field_type
                    .scalar_type()
                    .and_then(|scalar| scalar.as_integer())
                    .ok_or(malformed())?,
                value: IntegerValue::Unsigned(u128::from(coordinate)),
            },
        )?;
    }
    Ok(())
}
