// Project per-function structural parameter/call records and boundary
// settlements (`ClaimCompletion`, `HostedWriteByteI32`, `HostedExitProcessI32`)
// from `ObjectEmissionInput` into `ObjectFunction` and
// `ObjectBoundarySettlement`.
//
// `populate` routes structural parameter descriptors and homes into either
// `scalar_structural_parameters` (for mixed structural/scalar ABIs) or
// `unit_parameters`, then appends placed `internal_unit_calls`.
//
// `settlement_attributions` emits zero-byte `SemanticCodeAttribution` anchors
// only for `ClaimCompletion` settlements, because hosted byte-output and
// process-exit settlements already own non-zero instruction spans attributed
// by `attribution::produce_current`. `settlements` emits all
// `ObjectBoundarySettlement` rows in placed-function order, delegating
// `HostedWriteByteI32` to `byte_output.rs` and `HostedExitProcessI32` to
// `process_exit.rs`. Independent verification lives in `validation.rs`.

mod byte_output;
mod process_exit;
mod validation;

use super::{Error, attribution, host, source};
use crate::object_input::ObjectEmissionInput;
use crate::{ObjectBoundarySettlement, ObjectFunction};
use machine_code::{
    SemanticCodeAttribution, SemanticCodeSite, StructuralSourceLocation, semantic_code_site,
};
use semantic_vocabulary::MachineId;
pub(super) use validation::{
    validate_function, validate_settlement_attributions, validate_settlements,
};

fn fragment<'input>(
    rosters: &source::FunctionRosters<'input>,
    machine: MachineId,
) -> Result<&'input machine_code::FunctionFragment, Error> {
    rosters
        .fragment(machine)
        .ok_or(Error::Mismatch("missing ordinary function fragment"))
}

fn settlement_offset(
    fragment: &machine_code::FunctionFragment,
    row: &machine_code::boundary_settlements::PhysicalBoundarySettlement,
) -> Result<usize, Error> {
    let mut blocks = fragment
        .blocks
        .iter()
        .filter(|block| block.block == row.block);
    let block = blocks
        .next()
        .ok_or(Error::Mismatch("settlement has no physical block"))?;
    if blocks.next().is_some() {
        return Err(Error::Mismatch("settlement has duplicate physical blocks"));
    }
    let mut spans = block
        .instructions
        .iter()
        .filter(|span| span.instruction == row.anchor);
    let span = spans
        .next()
        .ok_or(Error::Mismatch("settlement has no physical anchor"))?;
    if spans.next().is_some() {
        return Err(Error::Mismatch("settlement has duplicate physical anchors"));
    }
    host(span.offset)
}

pub(crate) fn placed_text_offset(section_offset: u64, code_offset: usize) -> Result<usize, Error> {
    host(section_offset)?
        .checked_add(code_offset)
        .ok_or(Error::Overflow)
}

pub(super) fn populate(
    rosters: &source::FunctionRosters<'_>,
    function: &mut ObjectFunction,
    rows: &[SemanticCodeAttribution],
) -> Result<(), Error> {
    let plan = super::internal_calls::publication(rosters, function.machine)?;
    let (parameters, homes) = if function.mixed_structural_scalar_abi.is_some() {
        (
            &mut function.scalar_structural_parameters,
            &mut function.scalar_structural_parameter_homes,
        )
    } else {
        (
            &mut function.unit_parameters,
            &mut function.unit_parameter_homes,
        )
    };
    parameters.extend_from_slice(&plan.parameters);
    homes.extend_from_slice(&plan.homes);
    let fragment = fragment(rosters, function.machine)?;
    function
        .internal_unit_calls
        .extend(super::internal_calls::place_calls(plan, fragment, rows)?);
    Ok(())
}
pub(super) fn settlement_attributions(
    source: &ObjectEmissionInput,
    rosters: &source::FunctionRosters<'_>,
    machine: MachineId,
) -> Result<Vec<SemanticCodeAttribution>, Error> {
    let settlements = rosters.boundary_settlements(machine)?;
    if settlements.is_empty() {
        return Ok(Vec::new());
    }
    let mut cached_fragment = None;
    let mut cached_function = None;
    let mut rows = Vec::new();
    for row in settlements {
        if !matches!(
            row.settlement,
            selected_instructions::SelectedBoundarySettlementPayload::ClaimCompletion(_)
        ) {
            continue;
        }
        let fragment = match cached_fragment {
            Some(fragment) => fragment,
            None => {
                let loaded = fragment(rosters, machine)?;
                cached_fragment = Some(loaded);
                loaded
            }
        };
        let function = match cached_function {
            Some(function) => function,
            None => {
                let loaded = source::publication_function(source, machine)?;
                cached_function = Some(loaded);
                loaded
            }
        };
        let site = semantic_code_site(row.settlement.invocation_site());
        rows.push(SemanticCodeAttribution {
            site,
            operation_ordinal: attribution::ordinal(function, site)?,
            code_offset: settlement_offset(fragment, row)?,
            byte_count: 0,
        });
    }
    Ok(rows)
}
pub(super) fn settlements(
    source: &ObjectEmissionInput,
    rosters: &source::FunctionRosters<'_>,
) -> Result<Vec<ObjectBoundarySettlement>, Error> {
    let mut result = Vec::new();
    let mut frames = None;
    for placed in &source.text_section().functions {
        let settlements = rosters.boundary_settlements(placed.machine)?;
        if settlements.is_empty() {
            continue;
        }
        let mut cached_fragment = None;
        let mut cached_function = None;
        for located in settlements {
            let row = match &located.settlement {
                selected_instructions::SelectedBoundarySettlementPayload::ClaimCompletion(row) => {
                    row
                }
                selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                    ..
                } => {
                    result.push(process_exit::settlement(
                        source,
                        fragment(rosters, placed.machine)?,
                        placed.machine,
                        located,
                    )?);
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
                    result.push(byte_output::settlement(
                        source,
                        fragment(rosters, placed.machine)?,
                        placed.machine,
                        frame,
                        located,
                    )?);
                    continue;
                }
            };
            let fragment = match cached_fragment {
                Some(fragment) => fragment,
                None => {
                    let loaded = fragment(rosters, placed.machine)?;
                    cached_fragment = Some(loaded);
                    loaded
                }
            };
            let function = match cached_function {
                Some(function) => function,
                None => {
                    let loaded = source::publication_function(source, placed.machine)?;
                    cached_function = Some(loaded);
                    loaded
                }
            };
            let offset = settlement_offset(fragment, located)?;
            let execution = machine_code::BoundaryExecutionRecord::AdmittedProvider(
                row.provider_execution.into(),
            );
            result.push(ObjectBoundarySettlement {
                machine: placed.machine,
                text_offset: placed_text_offset(placed.section_offset, offset)?,
                settlement: machine_code::BoundarySettlementRecord {
                    invocation_site: row.operation.into(),
                    boundary: row.boundary,
                    execution,
                    realization: target_vocabulary::BoundaryRealization::ClaimCompletionOnly(
                        row.realization,
                    ),
                    scalar_arguments: std::sync::Arc::from([]),
                    runtime_scalar_arguments: std::sync::Arc::from([]),
                    arguments: std::sync::Arc::clone(&row.arguments),
                    byte_sequence_arguments: std::sync::Arc::from([]),
                    completion_claim_sources: std::sync::Arc::clone(&row.completion_claim_sources),
                    completion_receipts: std::sync::Arc::clone(&row.completion_receipts),
                    completion_provider_custody: machine_code::derive_completion_provider_custody(
                        execution,
                        &row.completion_claim_sources,
                        &row.completion_receipts,
                    )
                    .ok_or(Error::Mismatch("completion custody"))?
                    .into(),
                    native_result: machine_code::BoundaryResultRecord::Unit,
                    operation_ordinal: attribution::ordinal(
                        function,
                        SemanticCodeSite::Operation(row.operation),
                    )?,
                    code_offset: offset,
                    byte_count: 0,
                },
            });
        }
    }
    Ok(result)
}

/// Project per-function `ClaimCompletion` zero-byte attributions directly from
/// a live `FunctionFragment` before it is dropped during streaming Stage 08.
pub(super) fn streamed_settlement_attributions(
    fragment: &machine_code::FunctionFragment,
    publication: &target_vocabulary::NativeFunctionPublication,
    settlements: &machine_code::boundary_settlements::PhysicalBoundarySettlementFunction,
) -> Result<Vec<SemanticCodeAttribution>, Error> {
    let rows_src = settlements
        .rows
        .as_deref()
        .map_err(|reason| Error::Mismatch(reason))?;
    if rows_src.is_empty() {
        return Ok(Vec::new());
    }
    let mut rows = Vec::new();
    for row in rows_src {
        if !matches!(
            row.settlement,
            selected_instructions::SelectedBoundarySettlementPayload::ClaimCompletion(_)
        ) {
            continue;
        }
        let site = semantic_code_site(row.settlement.invocation_site());
        rows.push(SemanticCodeAttribution {
            site,
            operation_ordinal: attribution::ordinal(publication, site)?,
            code_offset: settlement_offset(fragment, row)?,
            byte_count: 0,
        });
    }
    Ok(rows)
}

/// Project per-function `BoundarySettlementRecord`s directly from a live
/// `FunctionFragment` before it is dropped during streaming Stage 08.
pub(super) fn streamed_function_settlements(
    target: target::NativeTarget,
    fragment: &machine_code::FunctionFragment,
    frame: &machine_code::FunctionTargetFrameLayout,
    publication: &target_vocabulary::NativeFunctionPublication,
    settlements: &machine_code::boundary_settlements::PhysicalBoundarySettlementFunction,
) -> Result<Vec<machine_code::BoundarySettlementRecord>, Error> {
    let rows_src = settlements
        .rows
        .as_deref()
        .map_err(|reason| Error::Mismatch(reason))?;
    if rows_src.is_empty() {
        return Ok(Vec::new());
    }
    let mut result = Vec::with_capacity(rows_src.len());
    for located in rows_src {
        let row = match &located.settlement {
            selected_instructions::SelectedBoundarySettlementPayload::ClaimCompletion(row) => row,
            selected_instructions::SelectedBoundarySettlementPayload::HostedExitProcessI32 {
                ..
            } => {
                result.push(process_exit::settlement_record(
                    target,
                    fragment,
                    publication,
                    located,
                )?);
                continue;
            }
            selected_instructions::SelectedBoundarySettlementPayload::HostedWriteByteI32 {
                ..
            } => {
                result.push(byte_output::settlement_record(
                    target,
                    fragment,
                    frame,
                    publication,
                    located,
                )?);
                continue;
            }
        };
        let offset = settlement_offset(fragment, located)?;
        let execution =
            machine_code::BoundaryExecutionRecord::AdmittedProvider(row.provider_execution.into());
        result.push(machine_code::BoundarySettlementRecord {
            invocation_site: row.operation.into(),
            boundary: row.boundary,
            execution,
            realization: target_vocabulary::BoundaryRealization::ClaimCompletionOnly(
                row.realization,
            ),
            scalar_arguments: std::sync::Arc::from([]),
            runtime_scalar_arguments: std::sync::Arc::from([]),
            arguments: std::sync::Arc::clone(&row.arguments),
            byte_sequence_arguments: std::sync::Arc::from([]),
            completion_claim_sources: std::sync::Arc::clone(&row.completion_claim_sources),
            completion_receipts: std::sync::Arc::clone(&row.completion_receipts),
            completion_provider_custody: machine_code::derive_completion_provider_custody(
                execution,
                &row.completion_claim_sources,
                &row.completion_receipts,
            )
            .ok_or(Error::Mismatch("completion custody"))?
            .into(),
            native_result: machine_code::BoundaryResultRecord::Unit,
            operation_ordinal: attribution::ordinal(
                publication,
                SemanticCodeSite::Operation(row.operation),
            )?,
            code_offset: offset,
            byte_count: 0,
        });
    }
    Ok(result)
}
