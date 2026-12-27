// Independently validate projected structural function parameters, incoming
// ABI pointer locations, boundary settlements, and settlement attribution rows
// against `ObjectEmissionInput`.

use super::{
    Error, MachineId, ObjectBoundarySettlement, ObjectEmissionInput, ObjectFunction,
    SemanticCodeAttribution, SemanticCodeSite, StructuralSourceLocation, attribution, byte_output,
    fragment, placed_text_offset, process_exit, semantic_code_site, source,
};
use calling_conventions::{IndirectPointerLocation, ValueLocation, ValuePlacement};
pub(in crate::function_fragments) fn validate_function(
    rosters: &source::FunctionRosters<'_>,
    function: &ObjectFunction,
    rows: &[SemanticCodeAttribution],
    audit_abi: bool,
) -> Result<(), Error> {
    let plan = super::super::internal_calls::publication(rosters, function.machine)?;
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
    if audit_abi {
        for home in homes {
            validate_incoming_location(home.access, &home.source, home.location)?;
            if !home.indirect {
                return Err(invalid());
            }
        }
    }
    let fragment = fragment(rosters, function.machine)?;
    let calls = super::super::internal_calls::place_calls(plan, fragment, rows)?;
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
        StructuralSourceLocation::Stack { .. }
        | StructuralSourceLocation::IncomingIndirectPointer { .. }
        | StructuralSourceLocation::IncomingIndirectStackPointer { .. } => return Err(invalid()),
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
    rosters: &source::FunctionRosters<'_>,
    rows: &[ObjectBoundarySettlement],
) -> Result<(), Error> {
    let mut cursor = 0;
    let mut frames = None;
    for placed in &source.text_section().functions {
        let settlements = rosters.boundary_settlements(placed.machine)?;
        if settlements.is_empty() {
            continue;
        }
        let fragment = fragment(rosters, placed.machine)?;
        let mut publication_fn = None;
        for located in settlements {
            let actual = rows
                .get(cursor)
                .ok_or(Error::Mismatch("missing structural settlement"))?;
            cursor += 1;
            let expected = match &located.settlement {
                selected_instructions::SelectedBoundarySettlementPayload::ClaimCompletion(
                    expected,
                ) => expected,
                selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                    ..
                } => {
                    process_exit::validate(source, fragment, placed.machine, located, actual)?;
                    continue;
                }
                selected_instructions::SelectedBoundarySettlementPayload::HostedWriteByteI32 {
                    ..
                } => {
                    let frame = frames
                        .get_or_insert_with(|| source::frame_index(source))
                        .unique(
                            placed.machine,
                            "shared frame has no unique function geometry",
                        )?;
                    byte_output::validate(
                        source,
                        fragment,
                        placed.machine,
                        frame,
                        located,
                        actual,
                    )?;
                    continue;
                }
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
            for (receipt_index, (custody, receipt)) in row
                .completion_provider_custody
                .iter()
                .zip(expected.completion_receipts.iter())
                .enumerate()
            {
                let expected_source = expected
                    .completion_claim_sources
                    .get(receipt_index)
                    .filter(|source| source.claim() == receipt.claim)
                    .or_else(|| {
                        expected
                            .completion_claim_sources
                            .iter()
                            .find(|source| source.claim() == receipt.claim)
                    })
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

fn semantic_code_site_key(site: SemanticCodeSite) -> (u8, u64) {
    match site {
        SemanticCodeSite::Operation(operation) => (0, operation.get()),
        SemanticCodeSite::Edge(edge) => (1, edge.get()),
    }
}

enum SiteRowIndex {
    SmallLinear,  // Avoids sorting when <= 1 query or <= 8 attribution rows.
    DirectSorted, // Zero-allocation binary search when `rows` is already sorted by site key.
    SortedIndex(Vec<((u8, u64), usize)>), // Sorted `(site_key, row_index)` indirection table for larger unsorted slices.
}

impl SiteRowIndex {
    fn build(rows: &[SemanticCodeAttribution], query_count: usize) -> Self {
        if query_count <= 1 || rows.len() <= 8 {
            Self::SmallLinear
        } else if rows.is_sorted_by_key(|row| semantic_code_site_key(row.site)) {
            Self::DirectSorted
        } else {
            let mut order: Vec<((u8, u64), usize)> = rows
                .iter()
                .enumerate()
                .map(|(row_index, row)| (semantic_code_site_key(row.site), row_index))
                .collect();
            order.sort_unstable_by_key(|&(key, _)| key);
            Self::SortedIndex(order)
        }
    }

    fn unique_row_index(
        &self,
        rows: &[SemanticCodeAttribution],
        site: SemanticCodeSite,
    ) -> Option<usize> {
        match self {
            Self::SmallLinear => {
                let mut matching = rows
                    .iter()
                    .enumerate()
                    .filter_map(|(row_index, row)| (row.site == site).then_some(row_index));
                match (matching.next(), matching.next()) {
                    (Some(row_index), None) => Some(row_index),
                    _ => None,
                }
            }
            Self::DirectSorted => {
                let target_key = semantic_code_site_key(site);
                let start_index =
                    rows.partition_point(|row| semantic_code_site_key(row.site) < target_key);
                let found = rows.get(start_index)?;
                if found.site != site {
                    return None;
                }
                if rows
                    .get(start_index + 1)
                    .is_some_and(|next| next.site == site)
                {
                    return None;
                }
                Some(start_index)
            }
            Self::SortedIndex(order) => {
                let target_key = semantic_code_site_key(site);
                let start_index = order.partition_point(|&(candidate, _)| candidate < target_key);
                let &(found_key, row_index) = order.get(start_index)?;
                if found_key != target_key {
                    return None;
                }
                if order
                    .get(start_index + 1)
                    .is_some_and(|&(next_key, _)| next_key == target_key)
                {
                    return None;
                }
                Some(row_index)
            }
        }
    }
}

pub(in crate::function_fragments) fn validate_settlement_attributions(
    source: &ObjectEmissionInput,
    rosters: &source::FunctionRosters<'_>,
    machine: MachineId,
    rows: &[SemanticCodeAttribution],
) -> Result<Vec<SemanticCodeAttribution>, Error> {
    let settlements = rosters.boundary_settlements(machine)?;
    if settlements.is_empty() {
        return Ok(rows.to_vec());
    }
    let fragment = fragment(rosters, machine)?;
    let publication = source::publication_function(source, machine)?;
    let invalid = || Error::Mismatch("settlement attribution differs from admitted operation");
    let site_index = SiteRowIndex::build(rows, settlements.len());
    let mut matched_settlement_row = vec![false; rows.len()];
    let mut claim_completion_row = vec![false; rows.len()];
    let mut has_claim_completion = false;
    for located in settlements {
        let site = semantic_code_site(located.settlement.invocation_site());
        let row_index = site_index
            .unique_row_index(rows, site)
            .ok_or_else(invalid)?;
        if matched_settlement_row[row_index] {
            return Err(invalid());
        }
        matched_settlement_row[row_index] = true;
        if matches!(
            located.settlement,
            selected_instructions::SelectedBoundarySettlementPayload::ClaimCompletion(_)
        ) {
            claim_completion_row[row_index] = true;
            has_claim_completion = true;
        }
        let row = &rows[row_index];
        let expected_byte_count = if matches!(
            located.settlement,
            selected_instructions::SelectedBoundarySettlementPayload::HostedWriteByteI32 { .. }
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
        if row.byte_count != expected_byte_count
            || row.operation_ordinal != attribution::ordinal(publication, site)?
        {
            return Err(invalid());
        }
        validate_settlement_position(fragment, located, row.code_offset)?;
    }
    // `ClaimCompletion` settlements inject zero-byte attribution anchors that
    // `attribution::produce_current` does not emit; strip them out so the
    // caller can pass the remaining ordinary rows straight to
    // `attribution::validate_current`.
    if !has_claim_completion {
        return Ok(rows.to_vec());
    }
    Ok(rows
        .iter()
        .enumerate()
        .filter_map(|(row_index, row)| (!claim_completion_row[row_index]).then_some(*row))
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

#[cfg(test)]
mod site_row_index_tests {
    use super::*;
    use semantic_vocabulary::{EdgeId, OperationId};

    #[test]
    fn site_row_index_matches_unique_and_rejects_missing_or_duplicate_sites() {
        let mut rows: Vec<SemanticCodeAttribution> = (1..=10)
            .rev()
            .map(|id| SemanticCodeAttribution {
                site: SemanticCodeSite::Operation(OperationId::new(id).unwrap()),
                operation_ordinal: id as usize,
                code_offset: (id as usize) * 4,
                byte_count: 4,
            })
            .collect();
        let edge_site = SemanticCodeSite::Edge(EdgeId::new(3).unwrap());
        rows.push(SemanticCodeAttribution {
            site: edge_site,
            operation_ordinal: 11,
            code_offset: 44,
            byte_count: 1,
        });
        let index = SiteRowIndex::build(&rows, 4);
        assert!(matches!(index, SiteRowIndex::SortedIndex(_)));
        for id in 1..=10 {
            let site = SemanticCodeSite::Operation(OperationId::new(id).unwrap());
            let row_index = index.unique_row_index(&rows, site).unwrap();
            assert_eq!(rows[row_index].site, site);
        }
        assert_eq!(index.unique_row_index(&rows, edge_site), Some(10));
        assert_eq!(
            index.unique_row_index(
                &rows,
                SemanticCodeSite::Operation(OperationId::new(99).unwrap())
            ),
            None
        );

        // Already-sorted rows use the zero-alloc DirectSorted fast path.
        let mut sorted_rows = rows.clone();
        sorted_rows.sort_unstable_by_key(|row| semantic_code_site_key(row.site));
        let direct_index = SiteRowIndex::build(&sorted_rows, 4);
        assert!(matches!(direct_index, SiteRowIndex::DirectSorted));
        for (expected_index, row) in sorted_rows.iter().enumerate() {
            assert_eq!(
                direct_index.unique_row_index(&sorted_rows, row.site),
                Some(expected_index)
            );
        }
        assert_eq!(
            direct_index.unique_row_index(
                &sorted_rows,
                SemanticCodeSite::Operation(OperationId::new(99).unwrap())
            ),
            None
        );

        // Duplicate site must return None in both SortedIndex and DirectSorted modes.
        rows.push(rows[2]);
        let dup_index = SiteRowIndex::build(&rows, 4);
        assert_eq!(dup_index.unique_row_index(&rows, rows[2].site), None);

        let mut dup_sorted = sorted_rows.clone();
        dup_sorted.insert(3, sorted_rows[3]);
        let dup_direct = SiteRowIndex::build(&dup_sorted, 4);
        assert!(matches!(dup_direct, SiteRowIndex::DirectSorted));
        assert_eq!(
            dup_direct.unique_row_index(&dup_sorted, sorted_rows[3].site),
            None
        );
    }
}
