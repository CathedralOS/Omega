// Support module for `final_image_validation`: verifies serialized native code
// layout descriptors in `.data`, their `.text` address references, and exposes
// linked-address inspection (`inspect_native_code_layouts`).

use crate::layout_error;
use crate::object::private_object_composition::ObjectNamespace;
use diagnostics::Diagnostic;
use image::EmittedImageOutput;
use selected_instructions::SelectedImageAddressReference;

pub(super) fn validate_targets(
    namespace: &ObjectNamespace<'_>,
    output: &EmittedImageOutput,
) -> Result<(), Diagnostic> {
    let Some(pool) = &namespace.artifact.native_code_layout_pool else {
        return Ok(());
    };
    let data_address = |offset: usize| -> Result<u64, Diagnostic> {
        let placed_offset = u64::try_from(namespace.data_offset(offset)?)
            .map_err(|_| layout_error("native metadata data offset overflows"))?;
        output
            .final_image_layout
            .data_address
            .checked_add(placed_offset)
            .ok_or_else(|| layout_error("native metadata data address overflows"))
    };
    let text_placement = u64::try_from(namespace.text_offset)
        .map_err(|_| layout_error("native metadata text offset overflows"))?;
    let base_text_address = output
        .final_image_layout
        .text_address
        .checked_add(text_placement)
        .ok_or_else(|| layout_error("native metadata text address overflows"))?;
    let text_address = |offset: u64| -> Result<u64, Diagnostic> {
        base_text_address
            .checked_add(offset)
            .ok_or_else(|| layout_error("native metadata text address overflows"))
    };
    let word = |offset: usize| -> Result<u64, Diagnostic> {
        let data_offset = namespace.data_offset(offset)?;
        super::read_data_u64_le(
            output,
            data_offset,
            "native metadata word end overflows",
            "native metadata word is truncated",
        )
    };
    let checked_offset = |base: usize, delta: usize| -> Result<usize, Diagnostic> {
        base.checked_add(delta)
            .ok_or_else(|| layout_error("native metadata data offset overflows"))
    };
    // Each serialized descriptor in `.data` is a 24-byte header
    // `[entry_addr: u64, regions_ptr: u64, region_count: u64]` immediately
    // followed by `region_count` 16-byte `[base_addr: u64, length: u64]` rows.
    for descriptor in &pool.layouts {
        let regions_offset = checked_offset(descriptor.data_offset, 24)?;
        let region_count = u64::try_from(descriptor.layout.regions.len())
            .map_err(|_| layout_error("native metadata region count overflows"))?;
        if word(descriptor.data_offset)? != text_address(descriptor.layout.entry_section_offset)?
            || word(checked_offset(descriptor.data_offset, 8)?)? != data_address(regions_offset)?
            || word(checked_offset(descriptor.data_offset, 16)?)? != region_count
        {
            return Err(layout_error(
                "final native descriptor differs from its exact selected entry or finite region sequence",
            ));
        }
        for (ordinal, region) in descriptor.layout.regions.iter().enumerate() {
            let row_delta = ordinal
                .checked_mul(16)
                .ok_or_else(|| layout_error("native metadata region offset overflows"))?;
            let offset = checked_offset(regions_offset, row_delta)?;
            if word(offset)? != text_address(region.section_offset)?
                || word(checked_offset(offset, 8)?)? != region.length
            {
                return Err(layout_error(
                    "final native region differs from finalized instruction attribution",
                ));
            }
        }
    }
    let layouts_sorted = pool.addresses.len() > 1
        && pool
            .layouts
            .windows(2)
            .all(|pair| pair[0].layout.machine < pair[1].layout.machine);
    for address in &pool.addresses {
        let SelectedImageAddressReference::NativeCodeLayout { machine } = address.reference else {
            return Err(layout_error(
                "native metadata address has another image object kind",
            ));
        };
        // Probe the dense 1-based slot `(machine - 1)` first; fall back to
        // binary search (if sorted) or linear scan for sparse/reordered pools.
        let descriptor = usize::try_from(machine.get().saturating_sub(1))
            .ok()
            .and_then(|slot| pool.layouts.get(slot))
            .filter(|row| row.layout.machine == machine)
            .or_else(|| {
                if layouts_sorted {
                    pool.layouts
                        .binary_search_by_key(&machine, |row| row.layout.machine)
                        .ok()
                        .map(|index| &pool.layouts[index])
                } else {
                    pool.layouts
                        .iter()
                        .find(|row| row.layout.machine == machine)
                }
            })
            .ok_or_else(|| layout_error("final native descriptor is absent"))?;
        let target = super::decode_image_address_target(
            output,
            address.fields,
            namespace.text_offset,
            "native metadata relocation field overflows",
        )?;
        if target != data_address(descriptor.data_offset)? {
            return Err(layout_error(
                "final native query address does not resolve to its exact descriptor",
            ));
        }
    }
    Ok(())
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LinkedNativeCodeLayout {
    pub private_function: Option<function_identity::MachineFunctionIdentity>, // `None` for the root namespace; `Some` for a composed private callback body.
    pub data_section_offset: usize, // Byte offset of the 24-byte descriptor header in the linked `.data` section.
    pub terminal_psi: terminal_psi::TerminalPsiIdentity,
    pub machine: semantic_vocabulary::MachineId,
    pub entry: u64, // Linked virtual address of the machine's entry instruction.
    pub regions: Vec<LinkedNativeCodeRegion>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LinkedNativeCodeRegion {
    pub base: u64,   // Linked virtual address of the region's first byte in `.text`.
    pub length: u64, // Exact byte length attributed to this region.
}

pub fn inspect_native_code_layouts(
    artifact: &crate::ObjectArtifact,
    image: &crate::ExecutableImage,
) -> Result<Vec<LinkedNativeCodeLayout>, Diagnostic> {
    if artifact.psi() != image.psi() || artifact.target() != image.target() {
        return Err(layout_error(
            "native layout inspection requires the image's exact object and target",
        ));
    }
    let output = image.output();
    let mut descriptions = Vec::new();
    for namespace in crate::object::private_object_composition::namespaces(artifact) {
        validate_targets(&namespace, output)?;
        let Some(pool) = &namespace.artifact.native_code_layout_pool else {
            continue;
        };
        if pool.layouts.is_empty() {
            continue;
        }
        let base_text_address = u64::try_from(namespace.text_offset)
            .ok()
            .and_then(|placement| {
                output
                    .final_image_layout
                    .text_address
                    .checked_add(placement)
            })
            .ok_or_else(|| layout_error("native layout inspection address overflows"))?;
        let address = |offset: u64| {
            base_text_address
                .checked_add(offset)
                .ok_or_else(|| layout_error("native layout inspection address overflows"))
        };
        descriptions.reserve(pool.layouts.len());
        // Each serialized descriptor in `.data` is a 24-byte header
        // `[entry_addr: u64, regions_ptr: u64, region_count: u64]` immediately
        // followed by `region_count` 16-byte `[base_addr: u64, length: u64]` rows.
        for descriptor in &pool.layouts {
            let regions = descriptor
                .layout
                .regions
                .iter()
                .map(|region| {
                    Ok(LinkedNativeCodeRegion {
                        base: address(region.section_offset)?,
                        length: region.length,
                    })
                })
                .collect::<Result<Vec<_>, Diagnostic>>()?;
            descriptions.push(LinkedNativeCodeLayout {
                private_function: namespace.private_function,
                data_section_offset: namespace.data_offset(descriptor.data_offset)?,
                terminal_psi: namespace.artifact.psi(),
                machine: descriptor.layout.machine,
                entry: address(descriptor.layout.entry_section_offset)?,
                regions,
            });
        }
    }
    Ok(descriptions)
}
