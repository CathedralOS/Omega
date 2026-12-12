use super::{
    Error, MachineId, ObjectBoundarySettlement, ObjectEmissionInput, ObjectFunction,
    SemanticCodeAttribution, SemanticCodeSite, StructuralSourceLocation, attribution,
    boundary_settlements, byte_input, byte_output, fragment, placed_text_offset, process_exit,
    semantic_code_site, source,
};
use calling_conventions::{IndirectPointerLocation, ValueLocation, ValuePlacement};
pub(in crate::function_fragments) fn validate_function(
    source: &ObjectEmissionInput,
    function: &ObjectFunction,
    rows: &[SemanticCodeAttribution],
) -> Result<(), Error> {
    let plan = super::super::internal_calls::publication(source, function.machine)?;
    let invalid = || Error::Mismatch("structural object differs from current ABI or call evidence");
    let (records, homes, unused, unused_homes) = if function.mixed_structural_scalar_abi.is_some() {
        (
            &function.scalar_structural_parameters,
            &function.scalar_structural_parameter_homes,
            &function.unit_parameters,
            &function.unit_parameter_homes,
        )
    } else {
        (
            &function.unit_parameters,
            &function.unit_parameter_homes,
            &function.scalar_structural_parameters,
            &function.scalar_structural_parameter_homes,
        )
    };
    if !unused.is_empty()
        || !unused_homes.is_empty()
        || records != &plan.parameters
        || homes != &plan.homes
    {
        return Err(invalid());
    }
    for home in homes {
        validate_incoming_location(home.access, &home.source, home.location)?;
        if !home.indirect {
            return Err(invalid());
        }
    }
    let calls = super::super::internal_calls::place_calls(source, function.machine, rows)?;
    if function.internal_unit_calls != calls {
        return Err(invalid());
    }
    Ok(())
}

fn validate_incoming_location(
    access: terminal_psi::StructuralAccess,
    placement: &ValuePlacement,
    location: StructuralSourceLocation,
) -> Result<(), Error> {
    let invalid =
        || Error::Mismatch("structural incoming location differs from declared access or ABI");
    if access == terminal_psi::StructuralAccess::Owned {
        let [
            ValueLocation::Indirect {
                pointer,
                copy_stack_byte_offset: Some(_),
                byte_size,
                alignment,
            },
        ] = placement.locations.as_slice()
        else {
            return Err(invalid());
        };
        if !placement.shape.class.is_integer()
            || *byte_size != placement.shape.byte_size
            || *alignment != placement.shape.alignment
        {
            return Err(invalid());
        }
        return match (pointer, location) {
            (
                IndirectPointerLocation::Register(expected),
                StructuralSourceLocation::IncomingIndirectPointer { register },
            ) if *expected == register => Ok(()),
            (
                IndirectPointerLocation::Stack {
                    stack_byte_offset,
                    alignment,
                },
                StructuralSourceLocation::IncomingIndirectStackPointer {
                    stack_byte_offset: actual,
                    alignment: actual_alignment,
                },
            ) if *stack_byte_offset == actual && *alignment == actual_alignment => Ok(()),
            _ => Err(invalid()),
        };
    }
    let (location, opaque) = match location {
        StructuralSourceLocation::IncomingBorrowedPointer { location } => (location, false),
        StructuralSourceLocation::IncomingOpaquePointer { location } => (location, true),
        _ => return Err(invalid()),
    };
    let scalar_descriptor =
        placement.shape.class == calling_conventions::ValueClass::BorrowedScalarReference;
    let correct_shape = if opaque {
        placement.shape == calling_conventions::ValueShape::integer(8, 8)
    } else {
        placement.shape.class == calling_conventions::ValueClass::BorrowedReference
            || (scalar_descriptor
                && placement.shape == calling_conventions::ValueShape::borrowed_scalar_reference())
    };
    if !correct_shape {
        return Err(invalid());
    }
    match (placement.locations.as_slice(), location) {
        (
            [
                ValueLocation::Register {
                    register,
                    value_byte_offset: 0,
                    byte_size: 8,
                },
            ],
            IndirectPointerLocation::Register(actual),
        ) if !scalar_descriptor && *register == actual => Ok(()),
        (
            [
                ValueLocation::Stack {
                    stack_byte_offset,
                    value_byte_offset: 0,
                    byte_size: 8,
                    alignment: 8,
                },
            ],
            IndirectPointerLocation::Stack {
                stack_byte_offset: actual,
                alignment: 8,
            },
        ) if !scalar_descriptor && *stack_byte_offset == actual => Ok(()),
        (
            [
                ValueLocation::Indirect {
                    pointer,
                    copy_stack_byte_offset: None,
                    byte_size,
                    alignment,
                },
            ],
            actual,
        ) if !opaque
            && *pointer == actual
            && *byte_size == placement.shape.byte_size
            && *alignment == placement.shape.alignment
            && match pointer {
                IndirectPointerLocation::Register(_) => true,
                IndirectPointerLocation::Stack {
                    stack_byte_offset,
                    alignment: 8,
                } => stack_byte_offset.is_multiple_of(8),
                _ => false,
            } =>
        {
            Ok(())
        }
        _ => Err(invalid()),
    }
}

pub(in crate::function_fragments) fn validate_settlements(
    source: &ObjectEmissionInput,
    rows: &[ObjectBoundarySettlement],
) -> Result<(), Error> {
    let mut cursor = 0;
    for placed in &source.text_section().functions {
        let settlements = boundary_settlements(source, placed.machine)?;
        if settlements.is_empty() {
            continue;
        }
        let fragment = fragment(source, placed.machine)?;
        let mut publication_fn = None;
        for located in settlements {
            let actual = rows
                .get(cursor)
                .ok_or(Error::Mismatch("missing structural settlement"))?;
            cursor += 1;
            let selected_instructions::SelectedBoundarySettlementPayload::ClaimCompletion(expected) =
                &located.settlement
            else {
                match located.settlement {
                    selected_instructions::SelectedBoundarySettlementPayload::HostedReadByte { .. } => byte_input::validate(source, placed.machine, located, actual)?,
                    selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 { .. } => process_exit::validate(source, placed.machine, located, actual)?,
                    _ => byte_output::validate(source, placed.machine, located, actual)?,
                }
                continue;
            };
            let row = &actual.settlement;
            validate_settlement_position(fragment, located, row.code_offset)?;
            let publication = match publication_fn {
                Some(publication) => publication,
                None => {
                    let publication = source::publication_function(source, placed.machine)?;
                    publication_fn = Some(publication);
                    publication
                }
            };
            if actual.machine != placed.machine
                || actual.text_offset != placed_text_offset(placed.section_offset, row.code_offset)?
                || row.invocation_site != expected.operation.into()
                || row.boundary != expected.boundary
                || row.execution
                    != machine_code::BoundaryExecutionRecord::AdmittedProvider(
                        expected.provider_execution.into(),
                    )
                || row.realization
                    != target_vocabulary::BoundaryRealization::ClaimCompletionOnly(
                        expected.realization,
                    )
                || row.arguments != expected.arguments
                || row.completion_claim_sources != expected.completion_claim_sources
                || row.completion_receipts != expected.completion_receipts
                || !row.scalar_arguments.is_empty()
                || !row.runtime_scalar_arguments.is_empty()
                || !row.byte_sequence_arguments.is_empty()
                || !row.native_result.is_unit()
                || row.operation_ordinal
                    != attribution::ordinal(
                        publication,
                        SemanticCodeSite::Operation(expected.operation),
                    )?
                || row.byte_count != 0
                || row.completion_provider_custody.len() != expected.completion_receipts.len()
            {
                return Err(Error::Mismatch("structural settlement custody"));
            }
            for (custody, receipt) in row
                .completion_provider_custody
                .iter()
                .zip(&expected.completion_receipts)
            {
                let expected_source = expected
                    .completion_claim_sources
                    .iter()
                    .find(|source| source.claim() == receipt.claim)
                    .ok_or(Error::Mismatch("missing completion source"))?;
                if custody.source != *expected_source
                    || custody.receipt != *receipt
                    || custody.provider_execution != expected.provider_execution.into()
                {
                    return Err(Error::Mismatch("completion provider custody"));
                }
            }
            crate::object_artifact::replay::boundary::completion_receipts::validate_completion_custody(row, source.emission_facts().semantic.admission.entry_facts().identities())
                .map_err(|_| Error::Mismatch("completion receipts"))?;
        }
    }
    if cursor != rows.len() {
        return Err(Error::Mismatch("foreign structural settlement"));
    }
    Ok(())
}

pub(in crate::function_fragments) fn validate_settlement_attributions(
    source: &ObjectEmissionInput,
    machine: MachineId,
    rows: &[SemanticCodeAttribution],
) -> Result<Vec<SemanticCodeAttribution>, Error> {
    let settlements = boundary_settlements(source, machine)?;
    if settlements.is_empty() {
        return Ok(rows.to_vec());
    }
    let fragment = fragment(source, machine)?;
    let publication = source::publication_function(source, machine)?;
    let invalid = || Error::Mismatch("settlement attribution differs from admitted operation");
    let mut sites = Vec::with_capacity(settlements.len());
    let mut claim_completion_sites = Vec::new();
    for located in settlements {
        let site = semantic_code_site(located.settlement.invocation_site());
        if sites.contains(&site) {
            return Err(invalid());
        }
        sites.push(site);
        if matches!(
            located.settlement,
            selected_instructions::SelectedBoundarySettlementPayload::ClaimCompletion(_)
        ) {
            claim_completion_sites.push(site);
        }
        let mut matching = rows.iter().filter(|row| row.site == site);
        let row = matching.next().ok_or_else(invalid)?;
        let expected_byte_count = if matches!(
            located.settlement,
            selected_instructions::SelectedBoundarySettlementPayload::HostedWriteByteI32 { .. }
                | selected_instructions::SelectedBoundarySettlementPayload::HostedReadByte { .. }
                | selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 { .. }
        ) {
            fragment
                .instruction_span(located.anchor)
                .ok_or_else(invalid)?
                .bytes
                .len()
        } else {
            0
        };
        if matching.next().is_some()
            || row.byte_count != expected_byte_count
            || row.operation_ordinal != attribution::ordinal(publication, site)?
        {
            return Err(invalid());
        }
        validate_settlement_position(fragment, located, row.code_offset)?;
    }
    if claim_completion_sites.is_empty() {
        return Ok(rows.to_vec());
    }
    Ok(rows
        .iter()
        .filter(|row| !claim_completion_sites.contains(&row.site))
        .copied()
        .collect())
}

fn validate_settlement_position(
    fragment: &machine_code::FunctionFragment,
    located: &machine_code::boundary_settlements::PhysicalBoundarySettlement,
    proposed_offset: usize,
) -> Result<(), Error> {
    if super::settlement_offset(fragment, located)? != proposed_offset {
        return Err(Error::Mismatch(
            "settlement position has no exact physical anchor",
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests;
