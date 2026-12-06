use super::{
    OperatorPhysicalSpan, OptimizedOperatorOccurrence, PhysicalRelocationDisposition, SectionKind,
    derive_span, ranges_overlap,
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
    if object.relocations().records().any(|(_, relocation)| {
        relocation.section == SectionKind::Text
            && ranges_overlap(
                start,
                end,
                relocation.offset,
                relocation.offset.saturating_add(relocation.byte_width),
            )
    }) {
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
    for row in rows
        .iter()
        .filter(|row| row.machine == machine && row.attribution.site == site)
    {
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
        first.get_or_insert(attribution.code_offset);
        end = row_end;
    }
    let first = first.ok_or("D29 comparison lacks semantic code attribution")?;
    let start = function_offset
        .checked_add(first)
        .ok_or("D29 comparison start overflow")?;
    let limit = function_offset
        .checked_add(end)
        .ok_or("D29 comparison end overflow")?;
    for row in rows {
        if row.machine == machine && row.attribution.site == site {
            continue;
        }
        let row_end = row
            .text_offset
            .checked_add(row.attribution.byte_count)
            .ok_or("D29 neighboring attribution overflow")?;
        if ranges_overlap(start, limit, row.text_offset, row_end)
            || row.attribution.byte_count == 0 && start < row.text_offset && row.text_offset < limit
        {
            return Err("D29 comparison interval absorbs another semantic site");
        }
    }
    Ok((first, end - first))
}

#[cfg(test)]
mod tests;
