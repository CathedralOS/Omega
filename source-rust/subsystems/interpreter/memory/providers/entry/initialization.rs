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
use semantic_vocabulary::{IntegerSign, IntegerValue};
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
    if failure.fields.len() != coordinates.len() {
        return Err(malformed());
    }
    for (field, coordinate) in failure.fields.iter().zip(coordinates) {
        let scalar_type = field
            .field_type
            .scalar_type()
            .and_then(|scalar| scalar.as_integer())
            .ok_or(malformed())?;
        if scalar_type.sign() != IntegerSign::Unsigned
            || scalar_type
                .bits()
                .is_some_and(|bits| bits == 0 || (bits < 64 && coordinate >= (1_u64 << bits)))
        {
            return Err(malformed());
        }
        storage.stage_scalar_endpoint(
            &PrimitiveStorageEndpoint::ScalarField(StructuralScalarRuntimeField::case_payload(
                reason.clone(),
                field.id,
            )),
            TerminalScalarValue::Integer {
                scalar_type,
                value: IntegerValue::Unsigned(u128::from(coordinate)),
            },
        )?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{InitializationRejection, stage_rejection_failure};
    use crate::storage::record::storage::ConstructorStorage;
    use language_core::BindingRelevance;
    use semantic_vocabulary::{
        IntegerSign, IntegerType, ScalarType, StructuralCaseId, StructuralFieldId, StructuralTypeId,
    };
    use terminal_psi::{
        StructuralCaseDeclaration, StructuralFieldDeclaration, StructuralFieldType,
        TerminalIdentityIndex,
    };

    fn scalar_field(id: u64, scalar: IntegerType) -> StructuralFieldDeclaration {
        StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            id: StructuralFieldId::new(id).unwrap(),
            identity: TerminalIdentityIndex(id as u32),
            inline_carrier: None,
            relevance: BindingRelevance::Relevant,
            storage: None,
            field_type: StructuralFieldType::Scalar(ScalarType::Integer(scalar)),
        }
    }

    fn case(id: u64, fields: Vec<StructuralFieldDeclaration>) -> StructuralCaseDeclaration {
        StructuralCaseDeclaration {
            declaration_identity: Default::default(),
            id: StructuralCaseId::new(id).unwrap(),
            identity: TerminalIdentityIndex(id as u32),
            fields,
        }
    }

    #[test]
    fn stage_rejection_failure_validates_payload_arity_sign_and_width() {
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let u8_ty = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let i64_ty = IntegerType::new(IntegerSign::Signed, 64).unwrap();
        let reason_field = StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            id: StructuralFieldId::new(1).unwrap(),
            identity: TerminalIdentityIndex(1),
            inline_carrier: None,
            relevance: BindingRelevance::Relevant,
            storage: None,
            field_type: StructuralFieldType::Structural(StructuralTypeId::new(10).unwrap()),
        };
        let result_case = StructuralCaseId::new(1).unwrap();

        let valid_failures = [
            case(1, vec![scalar_field(1, u64_ty), scalar_field(2, u64_ty)]),
            case(2, vec![scalar_field(3, u64_ty), scalar_field(4, u64_ty)]),
            case(3, Vec::new()),
        ];
        let mut storage = ConstructorStorage::new(None);
        assert!(
            stage_rejection_failure(
                &mut storage,
                InitializationRejection::RangeTooSmall {
                    required: 64,
                    available: 32,
                },
                &valid_failures,
                &reason_field,
                1,
                result_case,
            )
            .is_ok()
        );

        let short_failures = [
            case(1, vec![scalar_field(1, u64_ty)]),
            case(2, vec![scalar_field(3, u64_ty), scalar_field(4, u64_ty)]),
            case(3, Vec::new()),
        ];
        let mut storage = ConstructorStorage::new(None);
        assert!(
            stage_rejection_failure(
                &mut storage,
                InitializationRejection::RangeTooSmall {
                    required: 64,
                    available: 32,
                },
                &short_failures,
                &reason_field,
                1,
                result_case,
            )
            .is_err()
        );

        let signed_failures = [
            case(1, vec![scalar_field(1, i64_ty), scalar_field(2, u64_ty)]),
            case(2, vec![scalar_field(3, u64_ty), scalar_field(4, u64_ty)]),
            case(3, Vec::new()),
        ];
        let mut storage = ConstructorStorage::new(None);
        assert!(
            stage_rejection_failure(
                &mut storage,
                InitializationRejection::RangeTooSmall {
                    required: 64,
                    available: 32,
                },
                &signed_failures,
                &reason_field,
                1,
                result_case,
            )
            .is_err()
        );

        let narrow_failures = [
            case(1, vec![scalar_field(1, u8_ty), scalar_field(2, u8_ty)]),
            case(2, vec![scalar_field(3, u64_ty), scalar_field(4, u64_ty)]),
            case(3, Vec::new()),
        ];
        let mut storage = ConstructorStorage::new(None);
        assert!(
            stage_rejection_failure(
                &mut storage,
                InitializationRejection::RangeTooSmall {
                    required: 300,
                    available: 32,
                },
                &narrow_failures,
                &reason_field,
                1,
                result_case,
            )
            .is_err()
        );
    }
}
