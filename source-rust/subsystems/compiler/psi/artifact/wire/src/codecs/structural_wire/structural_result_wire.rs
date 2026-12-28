// Encodes and decodes structural operation results and qualification changes, and validates
// machine reference-result sources against formal ingresses and package-hidden referents.

use terminal_psi::{
    ResultQualificationEstablishment, StructuralOperationResult, StructuralQualificationChange,
};
use terminal_semantics::StructuralDeclarations;

use super::CodecError;

use super::wire::{Reader, Writer};
use super::wire_fields::{
    ClaimBinding, Field, Id, Ids, List, Multiplicity, PathQualification, U32, wire_record,
};

pub(crate) fn validate_reference_sources(
    analyses: &terminal_semantics::ModuleAnalyses<'_>,
    machine: &terminal_psi::TerminalMachine,
) -> Result<(), CodecError> {
    let module = analyses.module();
    let Some(result) = machine.result.structural() else {
        return Ok(());
    };
    if result.reference_sources.is_empty() {
        return Ok(());
    }
    validate_reference_source_order(result)?;
    let mut needs_package_replay = false;
    for reference in &result.reference_sources {
        let reference_type =
            crate::sections::semantic_module::module_foundation_validation::validate_structural_path_in(
                analyses,
                result.structural_type,
                &reference.path,
            )?;
        let Some(terminal_psi::StructuralTypeShape::Reference { referent, access }) = analyses
            .types()
            .find_declaration(reference_type)
            .map(|row| &row.shape)
        else {
            return crate::codec_error::malformed(
                "reference result source must identify a reference leaf",
            );
        };
        for source in &reference.sources {
            let root = match source {
                terminal_psi::StructuralReferenceOrigin::Parameter(source)
                | terminal_psi::StructuralReferenceOrigin::UpgradedParameter(source) => {
                    machine
                        .signature_structural_parameter(source.place)
                        .ok_or(CodecError::MalformedStructuralFoundation(
                            "reference result source must identify a formal ingress",
                        ))?
                        .structural_type
                }
                terminal_psi::StructuralReferenceOrigin::Invocation { carrier_type, .. } => {
                    *carrier_type
                }
            };
            if *access != source.access() {
                return crate::codec_error::malformed(
                    "reference result source has mismatched referent or access",
                );
            }
            let endpoint =
                crate::sections::semantic_module::module_foundation_validation::validate_reference_origin_family_in(
                    analyses, root, source.path(),
                )?;
            if source.extent() == semantic_vocabulary::ReferenceOriginExtent::Projected
                && *referent != endpoint
            {
                if terminal_semantics::packages::hidden_reference_referent(
                    module,
                    result.structural_type,
                    &reference.path,
                ) != Some(*referent)
                {
                    return crate::codec_error::malformed(
                        "reference result source has mismatched referent or access",
                    );
                }
                needs_package_replay = true;
            }
        }
    }
    // A complete package can hide the concrete input's type. Recompute
    // the returned sources from the body before accepting such a header.
    if needs_package_replay {
        let actual = (|| {
            let graph = analyses
                .descriptor_closure(
                    terminal_semantics::descriptor_results::DescriptorSlotKind::BorrowedStorage,
                    [machine.id],
                )
                .ok()?;
            let mut loans = terminal_semantics::descriptor_results::DescriptorAnalysis::with_borrowed_storage_slots(
                &module.types.structural_types, &graph,
            );
            let contents = loans.result_contents(module, machine.id)?;
            terminal_semantics::reference_result_contents(
                &module.types.structural_types,
                &machine.structural_parameters,
                result,
                &contents,
            )
            .ok()
        })();
        if actual.as_deref() != Some(result.reference_sources.as_slice()) {
            return crate::codec_error::malformed(
                "reference result source has mismatched referent or access",
            );
        }
    }
    Ok(())
}

use psi_callable_encoding::results::validate_reference_source_order;

wire_record! {
    OperationResult: StructuralOperationResult {
        place: Id,
        structural_type: Id,
        multiplicity: Multiplicity,
        qualifications: Ids,
        projected_qualifications: List<PathQualification, 12>,
        additional_input_qualifications: List<PathQualification, 12>,
        qualification_establishments: List<Establishment, 16>,
        claims: List<ClaimBinding, 12>,
    }
    Establishment: ResultQualificationEstablishment { domain: Id, route: RouteIndex }
    QualificationChange: StructuralQualificationChange {
        machine: Id,
        edge: Id,
        argument_ordinal: U32,
        source: Id,
        destination: Id,
        establishments: List<Establishment, 16>,
    }
}

// @Volatile: Qualification route indices are widened to `u64` on the wire for format stability
// even though the in-memory index is `u32`, so we range-check on decode.
struct RouteIndex;
impl Field<u32> for RouteIndex {
    fn write(writer: &mut Writer, value: &u32) -> Result<(), CodecError> {
        writer.u64(u64::from(*value));
        Ok(())
    }
    fn read(reader: &mut Reader<'_>) -> Result<u32, CodecError> {
        u32::try_from(reader.u64()?)
            .map_err(|_| CodecError::MalformedStructuralFoundation("route index out of range"))
    }
}

#[inline]
pub(crate) fn encode_operation_result(
    writer: &mut Writer,
    result: &StructuralOperationResult,
) -> Result<(), CodecError> {
    if result.qualifications.is_empty()
        && result.projected_qualifications.is_empty()
        && result.additional_input_qualifications.is_empty()
        && result.qualification_establishments.is_empty()
        && result.claims.is_empty()
    {
        let mut buffer = [0u8; 37];
        buffer[0..8].copy_from_slice(&result.place.get().to_le_bytes());
        buffer[8..16].copy_from_slice(&result.structural_type.get().to_le_bytes());
        buffer[16] = match result.multiplicity {
            terminal_psi::StructuralMultiplicity::Unrestricted => 1,
            terminal_psi::StructuralMultiplicity::Affine => 2,
            terminal_psi::StructuralMultiplicity::Linear => 3,
        };
        writer.bytes(&buffer);
        return Ok(());
    }
    OperationResult::write(writer, result)
}

#[inline]
pub(crate) fn decode_operation_result(
    reader: &mut Reader<'_>,
) -> Result<StructuralOperationResult, CodecError> {
    if let Some(chunk) = reader.peek_chunk::<37>()
        && chunk[17..37] == [0u8; 20]
    {
        let raw_place = u64::from_le_bytes([
            chunk[0], chunk[1], chunk[2], chunk[3], chunk[4], chunk[5], chunk[6], chunk[7],
        ]);
        let raw_type = u64::from_le_bytes([
            chunk[8], chunk[9], chunk[10], chunk[11], chunk[12], chunk[13], chunk[14], chunk[15],
        ]);
        let multiplicity = match chunk[16] {
            1 => Some(terminal_psi::StructuralMultiplicity::Unrestricted),
            2 => Some(terminal_psi::StructuralMultiplicity::Affine),
            3 => Some(terminal_psi::StructuralMultiplicity::Linear),
            _ => None,
        };
        if let (Some(place), Some(structural_type), Some(multiplicity)) = (
            semantic_vocabulary::PlaceId::new(raw_place),
            semantic_vocabulary::StructuralTypeId::new(raw_type),
            multiplicity,
        ) {
            reader.skip(37);
            return Ok(StructuralOperationResult {
                place,
                structural_type,
                multiplicity,
                qualifications: terminal_psi::ThinList::new(),
                projected_qualifications: terminal_psi::ThinList::new(),
                additional_input_qualifications: terminal_psi::ThinList::new(),
                qualification_establishments: terminal_psi::ThinList::new(),
                claims: terminal_psi::ThinList::new(),
            });
        }
    }
    let place = Id::read(reader)?;
    let structural_type = Id::read(reader)?;
    let multiplicity = Multiplicity::read(reader)?;
    if reader.consume_zeros::<20>() {
        return Ok(StructuralOperationResult {
            place,
            structural_type,
            multiplicity,
            qualifications: terminal_psi::ThinList::new(),
            projected_qualifications: terminal_psi::ThinList::new(),
            additional_input_qualifications: terminal_psi::ThinList::new(),
            qualification_establishments: terminal_psi::ThinList::new(),
            claims: terminal_psi::ThinList::new(),
        });
    }
    let qualifications = Ids::read(reader)?;
    if reader.consume_zeros::<16>() {
        return Ok(StructuralOperationResult {
            place,
            structural_type,
            multiplicity,
            qualifications,
            projected_qualifications: terminal_psi::ThinList::new(),
            additional_input_qualifications: terminal_psi::ThinList::new(),
            qualification_establishments: terminal_psi::ThinList::new(),
            claims: terminal_psi::ThinList::new(),
        });
    }
    let projected_qualifications = List::<PathQualification, 12>::read(reader)?;
    if reader.consume_zeros::<12>() {
        return Ok(StructuralOperationResult {
            place,
            structural_type,
            multiplicity,
            qualifications,
            projected_qualifications,
            additional_input_qualifications: terminal_psi::ThinList::new(),
            qualification_establishments: terminal_psi::ThinList::new(),
            claims: terminal_psi::ThinList::new(),
        });
    }
    let additional_input_qualifications = List::<PathQualification, 12>::read(reader)?;
    if reader.consume_zeros::<8>() {
        return Ok(StructuralOperationResult {
            place,
            structural_type,
            multiplicity,
            qualifications,
            projected_qualifications,
            additional_input_qualifications,
            qualification_establishments: terminal_psi::ThinList::new(),
            claims: terminal_psi::ThinList::new(),
        });
    }
    let qualification_establishments = List::<Establishment, 16>::read(reader)?;
    let claims = if reader.consume_zeros::<4>() {
        terminal_psi::ThinList::new()
    } else {
        List::<ClaimBinding, 12>::read(reader)?
    };
    Ok(StructuralOperationResult {
        place,
        structural_type,
        multiplicity,
        qualifications,
        projected_qualifications,
        additional_input_qualifications,
        qualification_establishments,
        claims,
    })
}

#[cfg(test)]
pub(crate) use psi_declaration_encoding::results::decode_multiplicity;
