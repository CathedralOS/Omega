// Project boundary settlements while each function fragment is live.
// Claim completions have zero-byte attributions. Hosted byte output and
// process exit have emitted instruction spans checked by validation.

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
