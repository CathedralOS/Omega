// We lay out and validate the BSS backing for hosted owned-stack and receiver entry shims.
// Starting right after the body's existing BSS bytes, we pack regions in order:
//   1. 16-byte aligned 16-byte saved continuation slot (`omega_hosted_saved_continuation`)
//   2. `stack_byte_count` bytes of owned stack, ending at `omega_hosted_stack_top` (0-byte symbol)
//   3. For each private RAM extent: aligned to `extent.alignment` (must be power of two),
//      `contents_bytes` followed immediately by `observation_header_bytes`.
//
// `provision` clones the `ObjectPlan`, inserts those BSS symbols, and extends (or creates) the
// single BSS section with the maximum required alignment. `validate_partitions` then re-checks
// the final emitted image's BSS size and 16-byte virtual-address alignment against the stack
// demand ceiling.

use diagnostics::Diagnostic;

use physical_recipes::hosted_program::HostedStackLayout;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct HostedEntryPartitions {
    pub(crate) saved_continuation_offset: u64, // BSS-relative; 16-byte aligned, >= original BSS.
    pub(crate) stack_offset: u64,              // Immediately follows the 16-byte continuation slot.
    pub(crate) stack_byte_count: u64,
    pub(crate) allocation_offset: u64, // Stack top (`stack_offset + stack_byte_count`); private RAM starts here.
    pub(crate) end_offset: u64,        // Total required BSS size after all private RAM extents.
}

#[derive(Debug, PartialEq, Eq)]
struct PrivateRamPlacement {
    offset: u64,
    header_offset: u64,
    end: u64,
}

fn invalid(target: target::NativeTarget) -> Diagnostic {
    Diagnostic::error(format!(
        "hosted entry lost exact stack or auxiliary backing for {target:?}"
    ))
    .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
}

fn place_with(
    target: target::NativeTarget,
    layout: &HostedStackLayout,
    existing_bss: u64,
    mut record: impl FnMut(usize, PrivateRamPlacement) -> Result<(), Diagnostic>,
) -> Result<(HostedEntryPartitions, u64), Diagnostic> {
    let invalid = || invalid(target);
    let saved_continuation_offset = existing_bss
        .checked_next_multiple_of(16)
        .ok_or_else(invalid)?;
    let stack_offset = saved_continuation_offset
        .checked_add(16)
        .ok_or_else(invalid)?;
    let allocation_offset = stack_offset
        .checked_add(layout.stack_byte_count)
        .ok_or_else(invalid)?;
    let mut end_offset = allocation_offset;
    let mut max_alignment = 16u64;
    for (index, extent) in layout.private_ram.iter().enumerate() {
        if !extent.alignment.is_power_of_two() {
            return Err(invalid());
        }
        max_alignment = max_alignment.max(extent.alignment);
        let offset = end_offset
            .checked_next_multiple_of(extent.alignment)
            .ok_or_else(invalid)?;
        let header_offset = offset
            .checked_add(extent.contents_bytes)
            .ok_or_else(invalid)?;
        end_offset = header_offset
            .checked_add(extent.observation_header_bytes)
            .ok_or_else(invalid)?;
        record(
            index,
            PrivateRamPlacement {
                offset,
                header_offset,
                end: end_offset,
            },
        )?;
    }
    Ok((
        HostedEntryPartitions {
            saved_continuation_offset,
            stack_offset,
            stack_byte_count: layout.stack_byte_count,
            allocation_offset,
            end_offset,
        },
        max_alignment,
    ))
}

#[cfg(test)]
fn place(
    target: target::NativeTarget,
    layout: &HostedStackLayout,
    existing_bss: u64,
) -> Result<(HostedEntryPartitions, Vec<PrivateRamPlacement>), Diagnostic> {
    let mut placements = Vec::with_capacity(layout.private_ram.len());
    let (partitions, _) = place_with(target, layout, existing_bss, |_, placement| {
        placements.push(placement);
        Ok(())
    })?;
    Ok((partitions, placements))
}

pub(super) fn partitions(
    target: target::NativeTarget,
    layout: &HostedStackLayout,
    existing_bss: u64,
) -> Result<HostedEntryPartitions, Diagnostic> {
    place_with(target, layout, existing_bss, |_, _| Ok(())).map(|(partitions, _)| partitions)
}

pub(crate) struct HostedEntryStorage {
    pub(crate) scratch: native_object::ObjectSymbolHandle, // 16-byte saved continuation slot.
    pub(crate) stack_top: native_object::ObjectSymbolHandle, // Zero-sized symbol at the top of the owned stack.
    pub(crate) private_ram: Vec<native_object::ObjectSymbolHandle>,
    pub(crate) observation_headers: Vec<native_object::ObjectSymbolHandle>,
}

pub(crate) fn provision(
    artifact: &crate::ObjectArtifact,
    layout: &HostedStackLayout,
) -> Result<
    (
        native_object::ObjectPlan,
        HostedEntryPartitions,
        HostedEntryStorage,
    ),
    Diagnostic,
> {
    use native_object::{SectionKind, SectionPlan, SymbolKind, SymbolPlan, SymbolSection};
    let invalid = || invalid(artifact.target);
    let mut object = (*artifact.object).clone();
    let existing = artifact.original_bss()?;
    let existing_bss = existing.map_or(0, |(_, size, _)| size as u64);
    let symbol_at = |object: &mut native_object::ObjectPlan,
                     name: String,
                     offset: u64,
                     size: u64|
     -> Result<_, Diagnostic> {
        Ok(object.layout.symbols.insert(SymbolPlan {
            name: name.into(),
            section: SymbolSection::Section(SectionKind::Bss),
            offset: usize::try_from(offset).map_err(|_| invalid())?,
            size: usize::try_from(size).map_err(|_| invalid())?,
            kind: SymbolKind::Object,
        }))
    };
    let saved_continuation_offset = existing_bss
        .checked_next_multiple_of(16)
        .ok_or_else(invalid)?;
    let stack_offset = saved_continuation_offset
        .checked_add(16)
        .ok_or_else(invalid)?;
    let allocation_offset = stack_offset
        .checked_add(layout.stack_byte_count)
        .ok_or_else(invalid)?;
    let scratch = symbol_at(
        &mut object,
        "omega_hosted_saved_continuation".into(),
        saved_continuation_offset,
        16,
    )?;
    let stack_top = symbol_at(
        &mut object,
        "omega_hosted_stack_top".into(),
        allocation_offset,
        0,
    )?;
    let mut private_ram = Vec::with_capacity(layout.private_ram.len());
    let mut observation_headers = Vec::with_capacity(layout.private_ram.len());
    let (partitions, max_alignment) =
        place_with(artifact.target, layout, existing_bss, |index, placement| {
            private_ram.push(symbol_at(
                &mut object,
                format!("omega_hosted_private_entry_ram_{index}"),
                placement.offset,
                placement.header_offset - placement.offset,
            )?);
            observation_headers.push(symbol_at(
                &mut object,
                format!("omega_hosted_private_ram_observation_header_{index}"),
                placement.header_offset,
                placement.end - placement.header_offset,
            )?);
            Ok(())
        })?;
    let end = usize::try_from(partitions.end_offset).map_err(|_| invalid())?;
    let alignment = usize::try_from(max_alignment).map_err(|_| invalid())?;
    if let Some((handle, _, previous_alignment)) = existing {
        let section = object.layout.sections.get_mut(handle);
        section.size = end;
        section.alignment = alignment.max(previous_alignment);
    } else {
        object.layout.sections.insert(SectionPlan {
            kind: SectionKind::Bss,
            size: end,
            alignment,
        });
    }
    Ok((
        object,
        partitions,
        HostedEntryStorage {
            scratch,
            stack_top,
            private_ram,
            observation_headers,
        },
    ))
}

pub(crate) fn validate_partitions(
    target: target::NativeTarget,
    demand: &crate::StackDemand,
    partitions: HostedEntryPartitions,
    original_bss_bytes: u64,
    output: &image::EmittedImageOutput,
) -> Result<(), Diagnostic> {
    let invalid = || invalid(target);
    let continuation_end = partitions
        .saved_continuation_offset
        .checked_add(16)
        .ok_or_else(invalid)?;
    let stack_end = partitions
        .stack_offset
        .checked_add(partitions.stack_byte_count)
        .ok_or_else(invalid)?;
    if partitions.saved_continuation_offset < original_bss_bytes
        || continuation_end > partitions.stack_offset
        || partitions.stack_byte_count
            < demand.ceiling_bytes().ok_or_else(|| {
                Diagnostic::error(
                    "fixed hosted stack cannot replay an unknown foreign-stack demand",
                )
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
            })?
        || stack_end != partitions.allocation_offset
        || partitions.allocation_offset > partitions.end_offset
        || partitions.end_offset != output.bss_bytes as u64
    {
        return Err(invalid());
    }
    let bss = output.final_image_layout.bss_address;
    for offset in [
        partitions.saved_continuation_offset,
        partitions.stack_offset,
        partitions.allocation_offset,
    ] {
        if !bss
            .checked_add(offset)
            .ok_or_else(invalid)?
            .is_multiple_of(16)
        {
            return Err(invalid());
        }
    }
    bss.checked_add(partitions.end_offset).ok_or_else(invalid)?;
    Ok(())
}

#[cfg(test)]
mod tests;
