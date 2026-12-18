// Encodes and decodes structural operation results and qualification changes, and validates
// machine reference-result sources against formal ingresses and package-hidden referents.

use terminal_psi::{
    ResultQualificationEstablishment, StructuralOperationResult, StructuralQualificationChange,
};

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
            crate::sections::semantic_module::module_foundation_validation::validate_structural_path(
                module,
                result.structural_type,
                &reference.path,
            )?;
        let Some(terminal_psi::StructuralTypeShape::Reference { referent, access }) =
            module.structural_type(reference_type).map(|row| &row.shape)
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
                crate::sections::semantic_module::module_foundation_validation::validate_reference_origin_family(
                    module, root, source.path(),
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
        if actual.as_ref() != Some(&result.reference_sources) {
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
        projected_qualifications: List<PathQualification>,
        additional_input_qualifications: List<PathQualification>,
        qualification_establishments: List<Establishment>,
        claims: List<ClaimBinding>,
    }
    Establishment: ResultQualificationEstablishment { domain: Id, route: RouteIndex }
    QualificationChange: StructuralQualificationChange {
        machine: Id,
        edge: Id,
        argument_ordinal: U32,
        source: Id,
        destination: Id,
        establishments: List<Establishment>,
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

pub(crate) fn encode_operation_result(
    writer: &mut Writer,
    result: &StructuralOperationResult,
) -> Result<(), CodecError> {
    OperationResult::write(writer, result)
}

pub(crate) fn decode_operation_result(
    reader: &mut Reader<'_>,
) -> Result<StructuralOperationResult, CodecError> {
    OperationResult::read(reader)
}

#[cfg(test)]
pub(crate) use psi_declaration_encoding::results::decode_multiplicity;
