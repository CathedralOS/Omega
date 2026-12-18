// Support module for `object`: prepares a single-export `ComponentFunctionImage`
// from an `ObjectArtifact` and callable entry transport, appending any entry
// bridge and binding its `__omega_slot_<hex>` export symbol.

use crate::entries::callable_entry_transport::native_entry_request;
use diagnostics::Diagnostic;
use image::{
    FinalImage, FinalImageInput, FinalImageRelocation, FinalImageSection, FinalImageSymbol,
};
use native_object::SymbolKind;
use published_object::NativeEntryBridge;

pub struct ComponentFunctionImage {
    pub(crate) body: crate::ObjectArtifact,
    pub(crate) entry_bridge: Option<NativeEntryBridge>, // `None` when the body's own ABI already satisfies the component slot.
    pub(crate) image: FinalImage,
    pub(crate) export_symbol: image::FinalImageSymbolHandle, // Points to the entry bridge when present, otherwise `body`'s entry symbol.
    pub(crate) slot_commitment: [u8; 32], // Non-zero 32-byte slot digest used to derive `__omega_slot_<hex>`.
}

impl ComponentFunctionImage {
    pub const fn image(&self) -> &FinalImage {
        &self.image
    }
    pub const fn slot_commitment(&self) -> &[u8; 32] {
        &self.slot_commitment
    }
}

pub fn prepare_component_function_image(
    body: crate::ObjectArtifact,
    transport: published_object::CallableEntryTransport,
    slot_commitment: [u8; 32],
) -> Result<ComponentFunctionImage, Diagnostic> {
    let invalid = |reason: &str| {
        Diagnostic::error(format!("component function image: {reason}"))
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
    };
    if slot_commitment == [0; 32]
        || body.hosted_receiver_binding().is_some()
        || body.physical_entry_binding().is_some()
        || !body.private_functions().is_empty()
    {
        return Err(invalid(
            "export lacks an exact slot or carries another entry's installation",
        ));
    }
    crate::entries::callable_entry_transport::validate_callable_transport(&body, &transport)
        .map_err(|error| invalid(&error.to_string()))?;
    let (context, entry_bridge) = transport.into_parts();
    let entry_effects = context.effects;
    let mut image = image::build_final_image(FinalImageInput {
        target: body.target(),
        import_program: &body.imports,
        object: body.object(),
        relocations: body.relocations(),
        text_bytes: body.text_bytes(),
        data_bytes: body.data_bytes(),
    });
    let body_symbol = image.symbol_table.entry_symbol;
    let export_symbol = match &entry_bridge {
        None => body_symbol,
        Some(bridge) => {
            if bridge.request().target != body.target() {
                return Err(invalid("entry bridge and body targets differ"));
            }
            let ordinals = bridge
                .request()
                .parameters
                .iter()
                .map(|(_, parameter)| parameter.inbound_ordinal)
                .collect::<Vec<_>>();
            let expected = native_entry_request(&body, &bridge.request().inbound, &ordinals)
                .map_err(|error| invalid(&error.to_string()))?;
            if expected != *bridge.request() {
                return Err(invalid(
                    "entry bridge belongs to a different ordinary body ABI",
                ));
            }
            crate::published_entry_bytes::verify_entry_bridge_bytes(bridge, bridge.bytes())
                .map_err(|error| invalid(&error.to_string()))?;
            // Align the appended entry bridge to 16 bytes so target function
            // entry alignment holds regardless of the body's trailing `.text` length.
            let offset = image
                .memory
                .text
                .len()
                .checked_add(15)
                .ok_or_else(|| invalid("entry bridge offset overflows"))?
                & !15;
            image.memory.text.resize(offset, 0);
            image.memory.text.extend_from_slice(bridge.bytes());
            let symbol = image.symbol_table.symbols.insert(FinalImageSymbol {
                name: component_export_symbol(&slot_commitment),
                section: FinalImageSection::Text,
                offset,
                size: bridge.bytes().len(),
                kind: SymbolKind::Function,
            });
            image
                .relocation_table
                .relocations
                .insert(FinalImageRelocation {
                    section: FinalImageSection::Text,
                    offset: offset
                        .checked_add(bridge.call_relocation().offset)
                        .ok_or_else(|| invalid("entry bridge call offset overflows"))?,
                    byte_width: 4,
                    symbol_handle: body_symbol,
                    addend: 0,
                    kind: bridge.call_relocation().kind,
                });
            symbol
        }
    };
    let export = image.symbol_table.symbols.get(export_symbol);
    let offset = export.offset;
    let size = export.size;
    if let Some(region_index) = find_executable_region(&image.executable_regions, offset, size) {
        image.executable_regions[region_index].entry_effects = Some(entry_effects);
    } else if let Some(bridge) = &entry_bridge {
        image.executable_regions.push(image::FinalExecutableRegion {
            origin: image::FinalExecutableRegionOrigin::CompilerFunction,
            section_offset: offset,
            byte_count: size,
            symbol: export.name.clone(),
            footprint: Some(bridge.adapter_effects().footprint().clone()),
            entry_effects: Some(entry_effects),
        });
    } else {
        return Err(invalid("identity entry has no exact body region"));
    }
    Ok(ComponentFunctionImage {
        body,
        entry_bridge,
        image,
        export_symbol,
        slot_commitment,
    })
}

pub(crate) fn find_executable_region(
    regions: &[image::FinalExecutableRegion],
    offset: usize,
    size: usize,
) -> Option<usize> {
    if regions.is_sorted_by_key(|region| region.section_offset) {
        let start = regions.partition_point(|region| region.section_offset < offset);
        for (delta, region) in regions[start..].iter().enumerate() {
            if region.section_offset != offset {
                break;
            }
            if region.byte_count == size {
                return Some(start + delta);
            }
        }
        return None;
    }
    regions
        .iter()
        .position(|region| region.section_offset == offset && region.byte_count == size)
}

pub fn component_export_symbol(commitment: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut symbol = String::with_capacity("__omega_slot_".len() + commitment.len() * 2);
    symbol.push_str("__omega_slot_");
    for &byte in commitment {
        symbol.push(HEX[(byte >> 4) as usize] as char);
        symbol.push(HEX[(byte & 0x0f) as usize] as char);
    }
    symbol
}

#[cfg(test)]
mod region_lookup_tests {
    use super::*;

    fn make_region(offset: usize, size: usize) -> image::FinalExecutableRegion {
        image::FinalExecutableRegion {
            origin: image::FinalExecutableRegionOrigin::CompilerFunction,
            section_offset: offset,
            byte_count: size,
            symbol: String::new(),
            footprint: None,
            entry_effects: None,
        }
    }

    #[test]
    fn find_executable_region_handles_sorted_duplicate_offsets_and_unsorted_slices() {
        let sorted = vec![
            make_region(0, 16),
            make_region(32, 8),
            make_region(32, 24),
            make_region(64, 12),
        ];
        assert_eq!(find_executable_region(&sorted, 0, 16), Some(0));
        assert_eq!(find_executable_region(&sorted, 32, 8), Some(1));
        assert_eq!(find_executable_region(&sorted, 32, 24), Some(2));
        assert_eq!(find_executable_region(&sorted, 32, 16), None);
        assert_eq!(find_executable_region(&sorted, 64, 12), Some(3));
        assert_eq!(find_executable_region(&sorted, 128, 12), None);

        let unsorted = vec![make_region(64, 12), make_region(0, 16), make_region(32, 24)];
        assert_eq!(find_executable_region(&unsorted, 32, 24), Some(2));
        assert_eq!(find_executable_region(&unsorted, 0, 16), Some(1));
        assert_eq!(find_executable_region(&unsorted, 99, 4), None);
    }
}
