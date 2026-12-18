// Attach and validate entry-state effects and register footprints on placed
// compiler-function executable regions for composed private entries and
// physical entry shims.

use crate::ObjectArtifact;
use crate::entries::hosted_unit_entry::{EntryShim, EntrySurface};
use diagnostics::Diagnostic;
use image::{EmittedImageOutput, FinalExecutableRegionOrigin, FinalImage};

// Locate the compiler-owned executable region at `offset` (and optional exact
// `size`), using binary search + tie-scan when regions are sorted by offset.
fn find_compiler_region_mut(
    regions: &mut [image::FinalExecutableRegion],
    sorted_by_offset: bool,
    offset: usize,
    size: Option<usize>,
) -> Option<&mut image::FinalExecutableRegion> {
    if sorted_by_offset {
        let start = regions.partition_point(|region| region.section_offset < offset);
        for region in &mut regions[start..] {
            if region.section_offset != offset {
                break;
            }
            if region.origin == FinalExecutableRegionOrigin::CompilerFunction
                && size.is_none_or(|expected| region.byte_count == expected)
            {
                return Some(region);
            }
        }
        return None;
    }
    regions.iter_mut().find(|region| {
        region.origin == FinalExecutableRegionOrigin::CompilerFunction
            && region.section_offset == offset
            && size.is_none_or(|expected| region.byte_count == expected)
    })
}

fn find_compiler_region(
    regions: &[image::PlacedExecutableRegion],
    sorted_by_offset: bool,
    offset: usize,
    size: Option<usize>,
) -> Option<&image::PlacedExecutableRegion> {
    if sorted_by_offset {
        let start = regions.partition_point(|region| region.section_offset < offset);
        for region in &regions[start..] {
            if region.section_offset != offset {
                break;
            }
            if region.origin == FinalExecutableRegionOrigin::CompilerFunction
                && size.is_none_or(|expected| region.byte_count == expected)
            {
                return Some(region);
            }
        }
        return None;
    }
    regions.iter().find(|region| {
        region.origin == FinalExecutableRegionOrigin::CompilerFunction
            && region.section_offset == offset
            && size.is_none_or(|expected| region.byte_count == expected)
    })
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
        let (handle, symbol) = native_object::object_function_symbol(
            artifact.object(),
            private.identity,
        )
        .ok_or_else(|| {
            Diagnostic::error("entry state evidence lost its exact private identity")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
        })?;
        if handle != private.function.symbol
            || symbol.offset != private.function.text_offset
            || symbol.size != private.function.byte_count
        {
            return Err(
                Diagnostic::error("entry state evidence changed its exact private span")
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    ),
            );
        }
        let offset = symbol.offset;
        let size = symbol.size;
        let region = find_compiler_region_mut(
            &mut image.executable_regions,
            regions_sorted,
            offset,
            Some(size),
        )
        .ok_or_else(|| {
            Diagnostic::error("entry state evidence lost its exact private region")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
        })?;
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
            crate::entries::physical_entry::generated_state_effects(artifact).ok_or_else(|| {
                Diagnostic::error("physical entry has no generated state evidence")
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    )
            })?;
        let region =
            find_compiler_region_mut(&mut image.executable_regions, regions_sorted, offset, None)
                .ok_or_else(|| {
                Diagnostic::error("physical entry has no exact state-evidence region")
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    )
            })?;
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
        let region = find_compiler_region(
            regions,
            regions_sorted,
            private.function.text_offset,
            Some(private.function.byte_count),
        )
        .ok_or_else(|| {
            Diagnostic::error("final private entry state has no exact placed region")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
        })?;
        if region.entry_effects.as_ref() != Some(&private.entry_effects) {
            return Err(Diagnostic::error(
                "final private entry state differs from its checked body and plan",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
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
                .ok_or_else(|| {
                    Diagnostic::error("entry body call lost its retained body symbol")
                        .with_refusal_kind(
                            diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                        )
                })?
                .1;
            let symbols = &artifact.object().layout.symbols;
            if !symbols.is_valid(binding.linked) {
                return Err(Diagnostic::error("entry body call has a stale body symbol")
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    ));
            }
            let symbol = symbols.get(binding.linked);
            if symbol.section
                != native_object::SymbolSection::Section(native_object::SectionKind::Text)
                || symbol.kind != native_object::SymbolKind::Function
                || Some(symbol.offset) != private.text_offset.checked_add(body.text_offset)
                || symbol.size != body.byte_count
            {
                return Err(Diagnostic::error(
                    "entry body call changed its exact retained body placement",
                )
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
            }
            validate_body_call_target(
                bridge.request().target.architecture,
                &output.final_text_bytes,
                region.section_offset,
                bridge.call_relocation().offset,
                symbol.offset,
            )?;
            let end = region
                .section_offset
                .checked_add(region.byte_count)
                .ok_or_else(|| {
                    Diagnostic::error("final entry state byte span overflows").with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    )
                })?;
            let bytes = output
                .final_text_bytes
                .get(region.section_offset..end)
                .ok_or_else(|| {
                    Diagnostic::error("final entry state byte span is stale").with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    )
                })?;
            crate::published_entry_bytes::verify_entry_bridge_bytes(bridge, bytes).map_err(
                |reason| {
                    Diagnostic::error(reason.to_string()).with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    )
                },
            )?;
            if region.footprint.as_ref() != Some(bridge.adapter_effects().footprint()) {
                return Err(
                    Diagnostic::error("final entry effects differ from its physical plan")
                        .with_refusal_kind(
                            diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                        ),
                );
            }
        }
    }
    if let Some(shim) = shim
        && shim.surface == EntrySurface::Physical
    {
        let (_, offset) = shim.symbol_offset();
        let (expected, effects) = crate::entries::physical_entry::generated_state_effects(artifact)
            .ok_or_else(|| {
                Diagnostic::error("physical entry lost its checked state evidence")
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    )
            })?;
        let region =
            find_compiler_region(regions, regions_sorted, offset, None).ok_or_else(|| {
                Diagnostic::error("physical entry state has no exact placed region")
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    )
            })?;
        let end = offset.checked_add(region.byte_count).ok_or_else(|| {
            Diagnostic::error("physical state span overflows")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
        })?;
        let bytes = output.final_text_bytes.get(offset..end).ok_or_else(|| {
            Diagnostic::error("physical state span is stale")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
        })?;
        crate::published_entry_bytes::verify_stack_switch_bytes(expected, bytes)?;
        if region.entry_effects.as_ref() != Some(effects)
            || region.footprint.as_ref() != Some(expected.effects.footprint())
        {
            return Err(Diagnostic::error(
                "physical entry instruction/state evidence fails exact target replay",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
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
    let field = entry_offset.checked_add(call_field_offset).ok_or_else(|| {
        Diagnostic::error("entry body call field overflows")
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
    })?;
    let target = u64::try_from(body_offset).map_err(|_| {
        Diagnostic::error("entry body target exceeds u64")
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
    })?;
    let kind = match architecture {
        target::Architecture::X86_64 => native_object::RelocationKind::X86_64Relative32,
        target::Architecture::Aarch64 => native_object::RelocationKind::Aarch64Branch26,
        target::Architecture::Riscv64
        | target::Architecture::Alpha
        | target::Architecture::Wasm32
        | target::Architecture::Wasm64 => {
            return Err(Diagnostic::error(
                "target does not support native relative call entry relocations",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
        }
    };
    image::validate_relative_relocation_target(kind, final_text, field, 0, target)
}
