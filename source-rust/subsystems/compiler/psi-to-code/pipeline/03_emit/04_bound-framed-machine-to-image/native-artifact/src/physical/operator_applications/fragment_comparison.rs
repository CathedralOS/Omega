// Support module for `operator_applications`: derives the contiguous physical byte hull for fragment-published IEEE floating-point comparisons while rejecting absorbed foreign semantic sites.

use super::{
    OperatorPhysicalSpan, OptimizedOperatorOccurrence, PhysicalRelocationDisposition, derive_span,
    ranges_overlap,
};
use image_emission::ObjectCodeAttribution;
use machine_code::SemanticCodeSite;
use semantic_vocabulary::{MachineId, OperationId};

pub(super) fn derive(
    occurrence: &OptimizedOperatorOccurrence,
    object: &image_emission::ObjectArtifact,
    image: &[u8],
) -> Result<Option<OperatorPhysicalSpan>, &'static str> {
    let mut functions = object
        .functions()
        .iter()
        .filter(|function| function.machine == occurrence.machine());
    let function = functions
        .next()
        .ok_or("D29 comparison names an absent object function")?;
    if functions.next().is_some() {
        return Err("D29 comparison names duplicate object functions");
    }
    let (offset, length) = comparison_interval(
        occurrence.machine(),
        occurrence.operation(),
        occurrence.operation_ordinal(),
        function.text_offset,
        function.byte_count,
        object.semantic_code_attribution(),
    )?;
    let start = function
        .text_offset
        .checked_add(offset)
        .ok_or("D29 comparison text offset overflow")?;
    let end = start
        .checked_add(length)
        .ok_or("D29 comparison text end overflow")?;
    if object.has_text_relocation_in_range(start, end) {
        return Err("D29 comparison direct bytes contain a relocation");
    }
    derive_span(
        function,
        offset,
        length,
        object,
        image,
        PhysicalRelocationDisposition::DirectInstructionBytes,
        &[],
    )
    .map(Some)
}

// An IEEE float comparison can split across multiple attribution rows separated
// by private spill/reload gaps. We take the enclosing hull `[first, end)` and
// verify that no foreign semantic site (including a zero-width marker strictly
// inside `(start, limit)`) overlaps it; `prefix_max_end` and `suffix_min_start`
// let us skip rescanning prefix or suffix slices when they cannot reach the hull.
fn comparison_interval(
    machine: MachineId,
    operation: OperationId,
    ordinal: usize,
    function_offset: usize,
    function_length: usize,
    rows: &[ObjectCodeAttribution],
) -> Result<(usize, usize), &'static str> {
    let site = SemanticCodeSite::Operation(operation);
    let mut first = None;
    let mut end = 0usize;
    let mut first_match_index = 0usize;
    let mut last_match_index = 0usize;
    let mut prefix_max_end = 0usize;
    let mut prefix_overflow = false;
    let mut suffix_min_start = usize::MAX;
    let mut suffix_overflow = false;
    for (index, row) in rows.iter().enumerate() {
        if row.machine == machine && row.attribution.site == site {
            let attribution = &row.attribution;
            let row_end = attribution
                .code_offset
                .checked_add(attribution.byte_count)
                .ok_or("D29 comparison interval overflow")?;
            if attribution.operation_ordinal != ordinal
                || attribution.byte_count == 0
                || row_end > function_length
                || function_offset.checked_add(attribution.code_offset) != Some(row.text_offset)
                || first.is_some() && attribution.code_offset < end
            {
                return Err("D29 comparison changed its exact interval coordinates");
            }
            if first.is_none() {
                first = Some(attribution.code_offset);
                first_match_index = index;
            }
            last_match_index = index;
            end = row_end;
            suffix_min_start = usize::MAX;
            suffix_overflow = false;
        } else if first.is_none() {
            match row.text_offset.checked_add(row.attribution.byte_count) {
                Some(row_end) => {
                    if row_end > prefix_max_end {
                        prefix_max_end = row_end;
                    }
                }
                None => prefix_overflow = true,
            }
        } else {
            if row.text_offset < suffix_min_start {
                suffix_min_start = row.text_offset;
            }
            if row
                .text_offset
                .checked_add(row.attribution.byte_count)
                .is_none()
            {
                suffix_overflow = true;
            }
        }
    }
    let first = first.ok_or("D29 comparison lacks semantic code attribution")?;
    let start = function_offset
        .checked_add(first)
        .ok_or("D29 comparison start overflow")?;
    let limit = function_offset
        .checked_add(end)
        .ok_or("D29 comparison end overflow")?;
    let check_range = |slice: &[ObjectCodeAttribution]| -> Result<(), &'static str> {
        for row in slice {
            if row.machine == machine && row.attribution.site == site {
                continue;
            }
            let row_end = row
                .text_offset
                .checked_add(row.attribution.byte_count)
                .ok_or("D29 neighboring attribution overflow")?;
            if ranges_overlap(start, limit, row.text_offset, row_end)
                || row.attribution.byte_count == 0
                    && start < row.text_offset
                    && row.text_offset < limit
            {
                return Err("D29 comparison interval absorbs another semantic site");
            }
        }
        Ok(())
    };
    if prefix_overflow || prefix_max_end > start {
        check_range(&rows[..first_match_index])?;
    }
    if last_match_index > first_match_index + 1 {
        check_range(&rows[first_match_index + 1..last_match_index])?;
    }
    if suffix_overflow || suffix_min_start < limit {
        check_range(&rows[last_match_index + 1..])?;
    }
    Ok((first, end - first))
}

#[cfg(test)]
mod tests;
