// Attach and validate entry-state effects and register footprints on placed
// compiler-function executable regions for composed private entries and
// physical entry shims.

use crate::entries::hosted_unit_entry::{EntryShim, EntrySurface};
use crate::{ObjectArtifact, layout_error};
use diagnostics::Diagnostic;
use image::{EmittedImageOutput, FinalExecutableRegionOrigin, FinalImage};

// Locate the compiler-owned executable region index at `offset` (and optional
// exact `size`), using binary search + tie-scan when regions are sorted by offset.
fn find_compiler_region_index<T>(
    regions: &[T],
    sorted_by_offset: bool,
    offset: usize,
    size: Option<usize>,
    region_fields: fn(&T) -> (FinalExecutableRegionOrigin, usize, usize),
) -> Option<usize> {
    let matches = |region: &T| {
        let (origin, section_offset, byte_count) = region_fields(region);
        origin == FinalExecutableRegionOrigin::CompilerFunction
            && section_offset == offset
            && size.is_none_or(|expected| byte_count == expected)
    };
    if sorted_by_offset {
        let start = regions.partition_point(|region| region_fields(region).1 < offset);
        for (relative_index, region) in regions[start..].iter().enumerate() {
            if region_fields(region).1 != offset {
                break;
            }
            if matches(region) {
                return Some(start + relative_index);
            }
        }
        return None;
    }
    regions.iter().position(matches)
}

fn final_region_fields(
    region: &image::FinalExecutableRegion,
) -> (FinalExecutableRegionOrigin, usize, usize) {
    (region.origin, region.section_offset, region.byte_count)
}

fn placed_region_fields(
    region: &image::PlacedExecutableRegion,
) -> (FinalExecutableRegionOrigin, usize, usize) {
    (region.origin, region.section_offset, region.byte_count)
}

fn checked_text_span<'a>(
    final_text_bytes: &'a [u8],
    offset: usize,
    byte_count: usize,
    overflow_message: &str,
    stale_message: &str,
) -> Result<&'a [u8], Diagnostic> {
    let end = offset
        .checked_add(byte_count)
        .ok_or_else(|| layout_error(overflow_message))?;
    final_text_bytes
        .get(offset..end)
        .ok_or_else(|| layout_error(stale_message))
}

pub(crate) fn attach(
    artifact: &ObjectArtifact,
    image: &mut FinalImage,
    shim: Option<&EntryShim>,
) -> Result<(), Diagnostic> {
    let regions_sorted = image
        .executable_regions
        .windows(2)
        .all(|pair| pair[0].section_offset <= pair[1].section_offset);
    for private in artifact.private_functions() {
        let (handle, symbol) =
            native_object::object_function_symbol(artifact.object(), private.identity).ok_or_else(
                || layout_error("entry state evidence lost its exact private identity"),
            )?;
        if handle != private.function.symbol
            || symbol.offset != private.function.text_offset
            || symbol.size != private.function.byte_count
        {
            return Err(layout_error(
                "entry state evidence changed its exact private span",
            ));
        }
        let region_index = find_compiler_region_index(
            &image.executable_regions,
            regions_sorted,
            symbol.offset,
            Some(symbol.size),
            final_region_fields,
        )
        .ok_or_else(|| layout_error("entry state evidence lost its exact private region"))?;
        let region = &mut image.executable_regions[region_index];
        region.entry_effects = Some(private.entry_effects.clone());
        if let Some(bridge) = &private.entry_bridge {
            region.footprint = Some(bridge.adapter_effects().footprint().clone());
        }
    }
    if let Some(shim) = shim
        && shim.surface == EntrySurface::Physical
    {
        let (_, offset) = shim.symbol_offset();
        let (generated, effects) =
            crate::entries::physical_entry::generated_state_effects(artifact)
                .ok_or_else(|| layout_error("physical entry has no generated state evidence"))?;
        let region_index = find_compiler_region_index(
            &image.executable_regions,
            regions_sorted,
            offset,
            None,
            final_region_fields,
        )
        .ok_or_else(|| layout_error("physical entry has no exact state-evidence region"))?;
        let region = &mut image.executable_regions[region_index];
        region.footprint = Some(generated.effects.footprint().clone());
        region.entry_effects = Some(effects.clone());
    }
    Ok(())
}

pub(crate) fn validate(
    artifact: &ObjectArtifact,
    output: &EmittedImageOutput,
    shim: Option<&EntryShim>,
) -> Result<(), Diagnostic> {
    let regions = &output.executable_regions.regions;
    let regions_sorted = regions
        .windows(2)
        .all(|pair| pair[0].section_offset <= pair[1].section_offset);
    for private in artifact.private_functions() {
        let region_index = find_compiler_region_index(
            regions,
            regions_sorted,
            private.function.text_offset,
            Some(private.function.byte_count),
            placed_region_fields,
        )
        .ok_or_else(|| layout_error("final private entry state has no exact placed region"))?;
        let region = &regions[region_index];
        if region.entry_effects.as_ref() != Some(&private.entry_effects) {
            return Err(layout_error(
                "final private entry state differs from its checked body and plan",
            ));
        }
        if let Some(bridge) = &private.entry_bridge {
            let body = private.body.entry_function();
            let binding = private
                .symbol_bindings
                .iter_from(body.symbol.arena_index() as usize)
                .next()
                .filter(|(_, binding)| binding.local == body.symbol)
                .or_else(|| {
                    private
                        .symbol_bindings
                        .iter()
                        .find(|(_, binding)| binding.local == body.symbol)
                })
                .ok_or_else(|| layout_error("entry body call lost its retained body symbol"))?
                .1;
            let symbols = &artifact.object().layout.symbols;
            if !symbols.is_valid(binding.linked) {
                return Err(layout_error("entry body call has a stale body symbol"));
            }
            let symbol = symbols.get(binding.linked);
            if symbol.section
                != native_object::SymbolSection::Section(native_object::SectionKind::Text)
                || symbol.kind != native_object::SymbolKind::Function
                || Some(symbol.offset) != private.text_offset.checked_add(body.text_offset)
                || symbol.size != body.byte_count
            {
                return Err(layout_error(
                    "entry body call changed its exact retained body placement",
                ));
            }
            validate_body_call_target(
                bridge.request().target.architecture,
                &output.final_text_bytes,
                region.section_offset,
                bridge.call_relocation().offset,
                symbol.offset,
            )?;
            let bytes = checked_text_span(
                &output.final_text_bytes,
                region.section_offset,
                region.byte_count,
                "final entry state byte span overflows",
                "final entry state byte span is stale",
            )?;
            crate::published_entry_bytes::verify_entry_bridge_bytes(bridge, bytes)
                .map_err(|reason| layout_error(reason.to_string()))?;
            if region.footprint.as_ref() != Some(bridge.adapter_effects().footprint()) {
                return Err(layout_error(
                    "final entry effects differ from its physical plan",
                ));
            }
        }
    }
    if let Some(shim) = shim
        && shim.surface == EntrySurface::Physical
    {
        let (_, offset) = shim.symbol_offset();
        let (expected, effects) = crate::entries::physical_entry::generated_state_effects(artifact)
            .ok_or_else(|| layout_error("physical entry lost its checked state evidence"))?;
        let region_index =
            find_compiler_region_index(regions, regions_sorted, offset, None, placed_region_fields)
                .ok_or_else(|| layout_error("physical entry state has no exact placed region"))?;
        let region = &regions[region_index];
        let bytes = checked_text_span(
            &output.final_text_bytes,
            offset,
            region.byte_count,
            "physical state span overflows",
            "physical state span is stale",
        )?;
        crate::published_entry_bytes::verify_stack_switch_bytes(expected, bytes)?;
        if region.entry_effects.as_ref() != Some(effects)
            || region.footprint.as_ref() != Some(expected.effects.footprint())
        {
            return Err(layout_error(
                "physical entry instruction/state evidence fails exact target replay",
            ));
        }
    }
    Ok(())
}

pub(crate) fn validate_body_call_target(
    architecture: target::Architecture,
    final_text: &[u8],
    entry_offset: usize,
    call_field_offset: usize,
    body_offset: usize,
) -> Result<(), Diagnostic> {
    let field = entry_offset
        .checked_add(call_field_offset)
        .ok_or_else(|| layout_error("entry body call field overflows"))?;
    let target =
        u64::try_from(body_offset).map_err(|_| layout_error("entry body target exceeds u64"))?;
    let kind = match architecture {
        target::Architecture::X86_64 => native_object::RelocationKind::X86_64Relative32,
        target::Architecture::Aarch64 => native_object::RelocationKind::Aarch64Branch26,
        target::Architecture::Riscv64
        | target::Architecture::Alpha
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64 => {
            return Err(layout_error(
                "target does not support native relative call entry relocations",
            ));
        }
    };
    image::validate_relative_relocation_target(kind, final_text, field, 0, target)
}
