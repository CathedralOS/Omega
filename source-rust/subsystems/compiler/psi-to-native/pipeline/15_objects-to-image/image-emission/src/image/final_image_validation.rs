use diagnostics::Diagnostic;
use image::{
    EmittedImageOutput, FinalExecutableRegionOrigin, validate_final_text_relocation_envelope,
};

use crate::ObjectArtifact;
use crate::entries::hosted_unit_entry::validate_unit_shim;
use crate::entries::hosted_unit_entry::{EntrySurface, PreparedParts};
use crate::function_fragments::code_descriptors::validate_image_data_relocations;
use crate::object::private_object_composition::ObjectNamespace;
use crate::object::private_object_composition::namespaces;
use crate::object::private_object_composition::remap;

mod code_descriptors {
    use diagnostics::Diagnostic;
    use image::EmittedImageOutput;
    use machine_code::ImageAddressFields;

    use crate::function_fragments::code_descriptors::{address_source, target_entries};
    use crate::object::private_object_composition::ObjectNamespace;

    pub(super) fn validate_targets(
        namespace: &ObjectNamespace<'_>,
        output: &EmittedImageOutput,
    ) -> Result<(), Diagnostic> {
        let artifact = namespace.artifact;
        let Some(pool) = &artifact.code_descriptor_pool else {
            return Ok(());
        };
        for address in &pool.addresses {
            let descriptor = pool
                .descriptors
                .iter()
                .find(|descriptor| Some(descriptor.source) == address_source(address))
                .ok_or_else(|| {
                    Diagnostic::error("final selected machine address has no retained storage")
                })?;
            let expected_target = section_address(
                output.final_image_layout.data_address,
                namespace.data_offset(descriptor.data_offset)?,
            )?;
            let field_offset = |offset| {
                usize::try_from(offset)
                    .ok()
                    .and_then(|offset| offset.checked_add(namespace.text_offset))
                    .ok_or_else(|| {
                        Diagnostic::error("implementation address field offset overflows")
                    })
            };
            let actual_target = match address.fields {
                ImageAddressFields::X86_64Relative32 { patch_offset } => {
                    super::decode_x86_relative_target(output, field_offset(patch_offset)?)?
                }
                ImageAddressFields::Aarch64PageAddress {
                    page_patch_offset,
                    page_offset_patch_offset,
                } => super::decode_aarch64_page_target(
                    output,
                    field_offset(page_patch_offset)?,
                    field_offset(page_offset_patch_offset)?,
                )?,
            };
            if actual_target != expected_target {
                return Err(Diagnostic::error(
                    "final selected machine address does not resolve to its exact storage",
                ));
            }
        }
        for descriptor in &pool.descriptors {
            let entries = target_entries(
                pool.catalogs.dynamic_dispatch(),
                pool.catalogs.callables(),
                descriptor.source,
            )
            .map_err(|reason| {
                Diagnostic::error(format!(
                    "final selected machine storage is invalid: {reason:?}"
                ))
            })?;
            for (slot, machine) in entries.enumerate() {
                let expected_target = if let Some(machine) = machine {
                    let function = artifact.function_on_machine(machine).ok_or_else(|| {
                        Diagnostic::error("final selected machine cell has no function")
                    })?;
                    section_address(
                        output.final_image_layout.text_address,
                        namespace.text_offset(function.text_offset)?,
                    )?
                } else {
                    0
                };
                let row_offset = slot
                    .checked_mul(8)
                    .and_then(|offset| descriptor.data_offset.checked_add(offset))
                    .and_then(|offset| offset.checked_add(namespace.data_offset))
                    .ok_or_else(|| {
                        Diagnostic::error("final selected machine cell offset overflows")
                    })?;
                let row_end = row_offset.checked_add(8).ok_or_else(|| {
                    Diagnostic::error("final selected machine cell end overflows")
                })?;
                let actual_target = output
                    .final_data_bytes
                    .get(row_offset..row_end)
                    .and_then(|bytes| <[u8; 8]>::try_from(bytes).ok())
                    .map(u64::from_le_bytes)
                    .ok_or_else(|| Diagnostic::error("final selected machine cell is truncated"))?;
                if actual_target != expected_target {
                    return Err(Diagnostic::error(
                        "final selected machine cell does not resolve to its exact function or trap",
                    ));
                }
            }
        }
        Ok(())
    }

    fn section_address(section_address: u64, offset: usize) -> Result<u64, Diagnostic> {
        u64::try_from(offset)
            .ok()
            .and_then(|offset| section_address.checked_add(offset))
            .ok_or_else(|| Diagnostic::error("final selected machine target address overflows"))
    }
}

pub(crate) mod native_code_layouts {
    use crate::object::private_object_composition::ObjectNamespace;
    use diagnostics::Diagnostic;
    use image::EmittedImageOutput;
    use machine_code::ImageAddressFields;
    use selected_instructions::SelectedImageAddressReference;

    pub(super) fn validate_targets(
        namespace: &ObjectNamespace<'_>,
        output: &EmittedImageOutput,
    ) -> Result<(), Diagnostic> {
        let Some(pool) = &namespace.artifact.native_code_layout_pool else {
            return Ok(());
        };
        let data_address = |offset: usize| -> Result<u64, Diagnostic> {
            output
                .final_image_layout
                .data_address
                .checked_add(
                    u64::try_from(namespace.data_offset(offset)?)
                        .map_err(|_| Diagnostic::error("native metadata data offset overflows"))?,
                )
                .ok_or_else(|| Diagnostic::error("native metadata data address overflows"))
        };
        let text_address = |offset: u64| -> Result<u64, Diagnostic> {
            output
                .final_image_layout
                .text_address
                .checked_add(
                    u64::try_from(namespace.text_offset)
                        .map_err(|_| Diagnostic::error("native metadata text offset overflows"))?,
                )
                .and_then(|base| base.checked_add(offset))
                .ok_or_else(|| Diagnostic::error("native metadata text address overflows"))
        };
        let word = |offset: usize| -> Result<u64, Diagnostic> {
            let offset = namespace.data_offset(offset)?;
            let end = offset
                .checked_add(8)
                .ok_or_else(|| Diagnostic::error("native metadata word end overflows"))?;
            output
                .final_data_bytes
                .get(offset..end)
                .and_then(|bytes| <[u8; 8]>::try_from(bytes).ok())
                .map(u64::from_le_bytes)
                .ok_or_else(|| Diagnostic::error("native metadata word is truncated"))
        };
        for descriptor in &pool.layouts {
            if word(descriptor.data_offset)?
                != text_address(descriptor.layout.entry_section_offset)?
                || word(descriptor.data_offset + 8)? != data_address(descriptor.data_offset + 24)?
                || word(descriptor.data_offset + 16)?
                    != u64::try_from(descriptor.layout.regions.len())
                        .map_err(|_| Diagnostic::error("native metadata region count overflows"))?
            {
                return Err(Diagnostic::error(
                    "final native descriptor differs from its exact selected entry or finite region sequence",
                ));
            }
            for (ordinal, region) in descriptor.layout.regions.iter().enumerate() {
                let offset = descriptor.data_offset + 24 + ordinal * 16;
                if word(offset)? != text_address(region.section_offset)?
                    || word(offset + 8)? != region.length
                {
                    return Err(Diagnostic::error(
                        "final native region differs from finalized instruction attribution",
                    ));
                }
            }
        }
        for address in &pool.addresses {
            let SelectedImageAddressReference::NativeCodeLayout { machine } = address.reference
            else {
                return Err(Diagnostic::error(
                    "native metadata address has another image object kind",
                ));
            };
            let descriptor = pool
                .layouts
                .iter()
                .find(|row| row.layout.machine == machine)
                .ok_or_else(|| Diagnostic::error("final native descriptor is absent"))?;
            let field =
                |offset: u64| -> Result<usize, Diagnostic> {
                    namespace.text_offset(usize::try_from(offset).map_err(|_| {
                        Diagnostic::error("native metadata relocation field overflows")
                    })?)
                };
            let target = match address.fields {
                ImageAddressFields::X86_64Relative32 { patch_offset } => {
                    super::decode_x86_relative_target(output, field(patch_offset)?)?
                }
                ImageAddressFields::Aarch64PageAddress {
                    page_patch_offset,
                    page_offset_patch_offset,
                } => super::decode_aarch64_page_target(
                    output,
                    field(page_patch_offset)?,
                    field(page_offset_patch_offset)?,
                )?,
            };
            if target != data_address(descriptor.data_offset)? {
                return Err(Diagnostic::error(
                    "final native query address does not resolve to its exact descriptor",
                ));
            }
        }
        Ok(())
    }

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub struct LinkedNativeCodeLayout {
        pub private_function: Option<function_identity::MachineFunctionIdentity>,
        pub data_section_offset: usize,
        pub terminal_psi: terminal_psi::TerminalPsiIdentity,
        pub machine: semantic_vocabulary::MachineId,
        pub entry: u64,
        pub regions: Vec<LinkedNativeCodeRegion>,
    }

    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct LinkedNativeCodeRegion {
        pub base: u64,
        pub length: u64,
    }

    pub fn inspect_native_code_layouts(
        artifact: &crate::ObjectArtifact,
        image: &crate::ExecutableImage,
    ) -> Result<Vec<LinkedNativeCodeLayout>, Diagnostic> {
        if artifact.psi() != image.psi() || artifact.target() != image.target() {
            return Err(Diagnostic::error(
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
            for descriptor in &pool.layouts {
                let address = |offset: u64| {
                    u64::try_from(namespace.text_offset)
                        .ok()
                        .and_then(|placement| {
                            output
                                .final_image_layout
                                .text_address
                                .checked_add(placement)
                        })
                        .and_then(|base| base.checked_add(offset))
                        .ok_or_else(|| {
                            Diagnostic::error("native layout inspection address overflows")
                        })
                };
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
}

pub(crate) fn validate_terminal_image(
    artifact: &ObjectArtifact,
    prepared: &PreparedParts<'_>,
    output: &EmittedImageOutput,
) -> Result<(), Diagnostic> {
    super::require_ordinary_image_root(artifact)?;
    let PreparedParts {
        object,
        relocations,
        text_bytes,
        entry_shim,
    } = *prepared;
    let expected_imports = object
        .layout
        .symbols
        .iter()
        .filter(|(_, symbol)| symbol.kind == native_object::SymbolKind::Import)
        .count();
    if artifact.target().object_format == target::ObjectFormat::MachO {
        image_macho::validate_macho_loader_mapping(
            &output.bytes,
            output.final_image_layout,
            &output.final_text_bytes,
            &output.final_data_bytes,
            output.bss_bytes,
            artifact.target(),
        )?;
        image_macho::validate_macho_object_fixups(
            object,
            relocations,
            text_bytes.len(),
            artifact.data_bytes().len(),
            output,
        )?;
        image_macho::validate_macho_import_binding_pairing(
            &output.final_text_bytes,
            &output.executable_regions,
            &output.data_regions,
            artifact.target(),
        )?;
    }
    if output.final_image_imports != expected_imports {
        return Err(Diagnostic::error(
            "terminal-Psi image import count drifted from its exact object plan",
        ));
    }
    if output.final_image_relocations != relocations.record_count() {
        return Err(Diagnostic::error(format!(
            "terminal-Psi image retained {} relocation(s), expected {}",
            output.final_image_relocations,
            relocations.record_count()
        )));
    }
    if output.final_image_layout.text_address != output.executable_regions.text_address
        || output.final_text_bytes.len() != output.executable_regions.text_byte_count
        || output.final_image_layout.text_address == 0
        || output.final_image_layout.data_address != output.data_regions.data_address
        || output.final_data_bytes.len() != output.data_regions.data_byte_count
    {
        return Err(Diagnostic::error(
            "terminal-Psi image section layout does not match its exact placed inventories",
        ));
    }
    image::validate_placed_executable_region_inventory(
        &output.executable_regions,
        &output.final_text_bytes,
    )?;
    image::validate_placed_data_region_inventory(&output.data_regions, &output.final_data_bytes)?;
    crate::image::entry_effects::validate(artifact, output, entry_shim)?;
    if !output.final_data_bytes.is_empty() {
        let text_end = output
            .final_image_layout
            .text_address
            .checked_add(output.final_text_bytes.len() as u64)
            .ok_or_else(|| Diagnostic::error("terminal-Psi final text placement overflows"))?;
        if output.final_image_layout.data_address < text_end
            || !output.final_image_layout.data_address.is_multiple_of(8)
        {
            return Err(Diagnostic::error(
                "terminal-Psi initialized data has an invalid final placement",
            ));
        }
    }
    if let Some(gap) = output.executable_regions.unclassified_gaps.first() {
        return Err(Diagnostic::error(format!(
            "terminal-Psi executable inventory left {} unclassified byte(s) at .text offset {}",
            gap.byte_count, gap.section_offset
        )));
    }
    if let Some(gap) = output.data_regions.unclassified_gaps.first() {
        return Err(Diagnostic::error(format!(
            "terminal-Psi data inventory left {} unclassified byte(s) at .data offset {}",
            gap.byte_count, gap.section_offset
        )));
    }
    let compiler_regions = output
        .executable_regions
        .regions
        .iter()
        .filter(|region| region.origin == FinalExecutableRegionOrigin::CompilerFunction)
        .collect::<Vec<_>>();
    let expected_region_count = artifact.functions.len()
        + artifact
            .private_functions
            .iter()
            .map(|private| {
                private.body.functions.len() + usize::from(private.entry_bridge.is_some())
            })
            .sum::<usize>()
        + usize::from(entry_shim.is_some());
    if compiler_regions.len() != expected_region_count {
        return Err(Diagnostic::error(format!(
            "terminal-Psi image retained {} compiler function region(s), expected {}",
            compiler_regions.len(),
            expected_region_count
        )));
    }
    for function in &artifact.functions {
        let symbol = native_object::object_symbol_name(object, function.symbol);
        let matching = compiler_regions
            .iter()
            .filter(|region| {
                region.symbol == symbol
                    && region.section_offset == function.text_offset
                    && region.byte_count == function.byte_count
            })
            .count();
        if matching != 1 {
            return Err(Diagnostic::error(format!(
                "terminal-Psi function {} must bind exactly one final executable region; found {matching}",
                function.machine
            )));
        }
    }
    for private in &artifact.private_functions {
        let function = &private.function;
        let Some((symbol_handle, symbol_plan)) =
            native_object::object_function_symbol(object, private.identity)
        else {
            return Err(Diagnostic::error(
                "compiler-private callback function has no exact object identity binding",
            ));
        };
        if symbol_handle != function.symbol
            || symbol_plan.offset != function.text_offset
            || symbol_plan.size != function.byte_count
        {
            return Err(Diagnostic::error(
                "compiler-private callback function identity changed its exact object span",
            ));
        }
        let matching = compiler_regions
            .iter()
            .filter(|region| {
                region.symbol == symbol_plan.name
                    && region.section_offset == function.text_offset
                    && region.byte_count == function.byte_count
            })
            .count();
        if matching != 1 {
            return Err(Diagnostic::error(format!(
                "compiler-private callback function must bind exactly one final executable region; found {matching}"
            )));
        }
        for helper in
            private.body.functions.iter().filter(|helper| {
                helper.machine != private.body.entry || private.entry_bridge.is_some()
            })
        {
            let symbol = remap(&private.symbol_bindings, helper.symbol)
                .map_err(|error| Diagnostic::error(error.to_string()))?;
            let name = native_object::object_symbol_name(object, symbol);
            let offset = private
                .text_offset
                .checked_add(helper.text_offset)
                .ok_or_else(|| Diagnostic::error("private helper text offset overflows"))?;
            if compiler_regions
                .iter()
                .filter(|region| {
                    region.symbol == name
                        && region.section_offset == offset
                        && region.byte_count == helper.byte_count
                })
                .count()
                != 1
            {
                return Err(Diagnostic::error(
                    "private helper has no exact final executable region",
                ));
            }
        }
    }
    if let Some(shim) = entry_shim {
        match shim.surface {
            EntrySurface::Physical => {
                let (symbol, offset) = shim.symbol_offset();
                crate::entries::physical_entry::validate_image(
                    artifact,
                    object,
                    text_bytes,
                    relocations,
                    symbol,
                    offset,
                    output,
                )?;
            }
            EntrySurface::DarwinReceiver
            | EntrySurface::LinuxReceiver
            | EntrySurface::LinuxArm64Receiver
            | EntrySurface::WindowsReceiver => {
                crate::entries::hosted_receiver::validate_image(
                    artifact,
                    object,
                    text_bytes,
                    relocations,
                    shim,
                    output,
                )?;
            }
            EntrySurface::ProvisionedUnit
            | EntrySurface::DarwinUnit
            | EntrySurface::DarwinX86_64Unit
            | EntrySurface::WindowsUnit
            | EntrySurface::WindowsArm64Unit
            | EntrySurface::LinuxUnit
            | EntrySurface::LinuxArm64Unit => {
                validate_unit_shim(shim, artifact, object, text_bytes, relocations, output)?
            }
        }
    }
    validate_final_text_relocation_envelope(text_bytes, &output.final_text_bytes, relocations)?;
    if output.data_bytes != output.final_data_bytes.len() {
        return Err(Diagnostic::error(
            "terminal-Psi image initialized-data count does not match its exact final bytes",
        ));
    }
    let encoded_final_data =
        encoded_final_data_with_image_import_slots(artifact, object, relocations)?;
    output.validate_final_initialized_data_relocation_envelope(&encoded_final_data, relocations)?;
    validate_image_data_relocations(artifact, object, relocations)
        .map_err(|error| Diagnostic::error(error.to_string()))?;
    for namespace in namespaces(artifact) {
        code_descriptors::validate_targets(&namespace, output)?;
        native_code_layouts::validate_targets(&namespace, output)?;
        validate_byte_literal_address_targets(&namespace, output)?;
    }
    validate_callback_relocation_targets(artifact, object, relocations, output)?;
    Ok(())
}

fn validate_byte_literal_address_targets(
    namespace: &ObjectNamespace<'_>,
    output: &EmittedImageOutput,
) -> Result<(), Diagnostic> {
    let artifact = namespace.artifact;
    let Some(pool) = artifact.byte_literal_pool() else {
        return Ok(());
    };
    let final_pool = output
        .final_text_bytes
        .get(
            namespace.text_offset(pool.text_offset)?
                ..namespace.text_offset(
                    pool.text_offset
                        .checked_add(pool.byte_count)
                        .ok_or_else(|| Diagnostic::error("literal pool range overflows"))?,
                )?,
        )
        .ok_or_else(|| Diagnostic::error("final byte-literal pool is truncated"))?;
    if artifact.text_bytes().get(
        pool.text_offset
            ..pool
                .text_offset
                .checked_add(pool.byte_count)
                .ok_or_else(|| Diagnostic::error("literal pool range overflows"))?,
    ) != Some(final_pool)
    {
        return Err(Diagnostic::error(
            "final byte-literal pool differs from its object octets",
        ));
    }
    let to_offset = |offset: u64| {
        usize::try_from(offset)
            .ok()
            .and_then(|offset| offset.checked_add(namespace.text_offset))
            .ok_or_else(|| Diagnostic::error("byte-literal address field offset overflows"))
    };
    for address in &pool.addresses {
        let expected_target = output
            .executable_regions
            .text_address
            .checked_add(namespace.text_offset(pool.text_offset)? as u64)
            .and_then(|pool_address| pool_address.checked_add(address.pool_offset as u64))
            .ok_or_else(|| Diagnostic::error("byte-literal target address overflows"))?;
        let actual_target = match address.fields {
            machine_code::ImageAddressFields::X86_64Relative32 { patch_offset } => {
                decode_x86_relative_target(output, to_offset(patch_offset)?)?
            }
            machine_code::ImageAddressFields::Aarch64PageAddress {
                page_patch_offset,
                page_offset_patch_offset,
            } => decode_aarch64_page_target(
                output,
                to_offset(page_patch_offset)?,
                to_offset(page_offset_patch_offset)?,
            )?,
        };
        if actual_target != expected_target {
            return Err(Diagnostic::error(
                "final byte-literal address does not resolve to its pool octets",
            ));
        }
    }
    Ok(())
}

fn encoded_final_data_with_image_import_slots(
    artifact: &ObjectArtifact,
    object: &native_object::ObjectPlan,
    relocations: &native_object::RelocationPlan,
) -> Result<Vec<u8>, Diagnostic> {
    let mut encoded = artifact.data_bytes().to_vec();
    if artifact.target().object_format != target::ObjectFormat::MachO {
        return Ok(encoded);
    }

    let referenced_import_count = object
        .layout
        .symbols
        .iter()
        .filter(|(handle, symbol)| {
            symbol.kind == native_object::SymbolKind::Import
                && relocations
                    .records()
                    .any(|(_, relocation)| relocation.symbol_handle == *handle)
        })
        .count();
    for _ in 0..referenced_import_count {
        let aligned = encoded
            .len()
            .checked_add(7)
            .map(|length| length & !7)
            .ok_or_else(|| Diagnostic::error("Mach-O import-pointer alignment overflows"))?;
        let end = aligned
            .checked_add(8)
            .ok_or_else(|| Diagnostic::error("Mach-O import-pointer data size overflows"))?;
        encoded.resize(end, 0);
    }
    Ok(encoded)
}

fn validate_callback_relocation_targets(
    artifact: &ObjectArtifact,
    object: &native_object::ObjectPlan,
    relocations: &native_object::RelocationPlan,
    output: &EmittedImageOutput,
) -> Result<(), Diagnostic> {
    for namespace in namespaces(artifact) {
        for call in &namespace.artifact.foreign_calls {
            for callback in &call.callback_addresses {
                let function = namespace
                    .artifact
                    .function_on_machine(call.machine)
                    .ok_or_else(|| Diagnostic::error(
                        "callback registrar call has no exact semantic function in the final image",
                    ))?;
                let operation = match call.owner {
                    target_vocabulary::CallSiteOwner::Operation(operation) => operation,
                    target_vocabulary::CallSiteOwner::InvokeNoNormal(_)
                    | target_vocabulary::CallSiteOwner::Installation { .. }
                    | target_vocabulary::CallSiteOwner::CleanupAction { .. }
                    | target_vocabulary::CallSiteOwner::ExternalCompletion(_) => {
                        return Err(Diagnostic::error(
                            "callback address relocation is not owned by a semantic registrar operation",
                        ));
                    }
                };
                let (callback_symbol, callback_symbol_plan) =
                    native_object::object_function_symbol(
                        object,
                        callback.target.callback_function,
                    )
                    .ok_or_else(|| {
                        Diagnostic::error(
                            "callback address relocation lost its compiler-private function symbol",
                        )
                    })?;
                let relocation_text_offset = |relative: usize| -> Result<usize, Diagnostic> {
                    if relative
                        .checked_add(4)
                        .is_none_or(|end| end > function.byte_count)
                    {
                        return Err(Diagnostic::error(
                            "callback relocation field escapes its registrar function",
                        ));
                    }
                    namespace.text_offset(function.text_offset.checked_add(relative).ok_or_else(
                        || Diagnostic::error("callback relocation function offset overflows"),
                    )?)
                };
                let expected_origin = native_object::RelocationOrigin::SemanticOperation {
                    function_symbol_handle: namespace
                        .symbol(function.symbol)
                        .map_err(|error| Diagnostic::error(error.to_string()))?,
                    operation_identity: operation.get(),
                };
                let expected = match callback.encoding {
                    machine_code::CallbackAddressEncoding::X86_64Relative32 {
                        relocation_offset,
                    } => {
                        vec![(
                            relocation_offset,
                            native_object::RelocationKind::X86_64Relative32,
                        )]
                    }
                    machine_code::CallbackAddressEncoding::Aarch64PageAddress {
                        page_relocation_offset,
                        page_offset_relocation_offset,
                    } => vec![
                        (
                            page_relocation_offset,
                            native_object::RelocationKind::Aarch64Page21,
                        ),
                        (
                            page_offset_relocation_offset,
                            native_object::RelocationKind::Aarch64PageOffset12,
                        ),
                    ],
                };
                let expected = expected
                    .into_iter()
                    .map(|(offset, kind)| {
                        relocation_text_offset(offset).map(|offset| (offset, kind))
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let private_target_relocations = relocations
                    .records()
                    .filter(|(_, relocation)| {
                        relocation.symbol_handle == callback_symbol
                            && relocation.origin == expected_origin
                    })
                    .map(|(_, relocation)| relocation)
                    .collect::<Vec<_>>();
                if private_target_relocations.len() != expected.len()
                    || expected.iter().any(|(offset, kind)| {
                        private_target_relocations
                            .iter()
                            .filter(|relocation| {
                                relocation.origin == expected_origin
                                    && relocation.section == native_object::SectionKind::Text
                                    && relocation.offset == *offset
                                    && relocation.byte_width == 4
                                    && relocation.addend == 0
                                    && relocation.kind == *kind
                            })
                            .count()
                            != 1
                    })
                {
                    return Err(Diagnostic::error(
                        "callback address relocation set does not exactly target its private function",
                    ));
                }
                let expected_target = output
                    .executable_regions
                    .text_address
                    .checked_add(callback_symbol_plan.offset as u64)
                    .ok_or_else(|| {
                        Diagnostic::error("callback private function address overflows")
                    })?;
                let actual_target = match callback.encoding {
                    machine_code::CallbackAddressEncoding::X86_64Relative32 {
                        relocation_offset,
                    } => decode_x86_relative_target(
                        output,
                        relocation_text_offset(relocation_offset)?,
                    )?,
                    machine_code::CallbackAddressEncoding::Aarch64PageAddress {
                        page_relocation_offset,
                        page_offset_relocation_offset,
                    } => decode_aarch64_page_target(
                        output,
                        relocation_text_offset(page_relocation_offset)?,
                        relocation_text_offset(page_offset_relocation_offset)?,
                    )?,
                };
                if actual_target != expected_target {
                    return Err(Diagnostic::error(
                        "final callback address does not resolve to its exact private function",
                    ));
                }
            }
        }
    }
    Ok(())
}

fn decode_x86_relative_target(
    output: &EmittedImageOutput,
    relocation_offset: usize,
) -> Result<u64, Diagnostic> {
    let displacement = output
        .final_text_bytes
        .get(relocation_offset..relocation_offset.saturating_add(4))
        .and_then(|bytes| <[u8; 4]>::try_from(bytes).ok())
        .map(i32::from_le_bytes)
        .ok_or_else(|| Diagnostic::error("final callback rel32 field is truncated"))?;
    output
        .executable_regions
        .text_address
        .checked_add(relocation_offset as u64)
        .and_then(|address| address.checked_add(4))
        .and_then(|instruction_end| instruction_end.checked_add_signed(i64::from(displacement)))
        .ok_or_else(|| Diagnostic::error("final callback rel32 target overflows"))
}

fn decode_aarch64_page_target(
    output: &EmittedImageOutput,
    page_relocation_offset: usize,
    page_offset_relocation_offset: usize,
) -> Result<u64, Diagnostic> {
    let read_word = |offset: usize| {
        output
            .final_text_bytes
            .get(offset..offset.saturating_add(4))
            .and_then(|bytes| <[u8; 4]>::try_from(bytes).ok())
            .map(u32::from_le_bytes)
            .ok_or_else(|| Diagnostic::error("final callback AArch64 address field is truncated"))
    };
    let adrp = read_word(page_relocation_offset)?;
    let add = read_word(page_offset_relocation_offset)?;
    let immediate = (((adrp >> 5) & 0x7ffff) << 2) | ((adrp >> 29) & 0b11);
    let signed_pages = i64::from((immediate << 11) as i32 >> 11);
    let instruction_page = output
        .executable_regions
        .text_address
        .checked_add(page_relocation_offset as u64)
        .map(|address| address & !0xfff)
        .ok_or_else(|| Diagnostic::error("final callback ADRP address overflows"))?;
    let page_target = instruction_page
        .checked_add_signed(
            signed_pages
                .checked_mul(4096)
                .ok_or_else(|| Diagnostic::error("final callback ADRP page delta overflows"))?,
        )
        .ok_or_else(|| Diagnostic::error("final callback ADRP target overflows"))?;
    let page_offset = u64::from((add >> 10) & 0xfff);
    page_target
        .checked_add(page_offset)
        .ok_or_else(|| Diagnostic::error("final callback ADD target overflows"))
}

#[cfg(test)]
mod tests {
    use super::{decode_aarch64_page_target, decode_x86_relative_target};
    use image::{
        EmittedImageOutput, FinalExecutableTextDigest, FinalImageLayout, PlacedDataRegionInventory,
        PlacedExecutableRegionInventory, PlacedExecutableRegionInventoryDigest,
    };

    fn emitted_output(final_text_bytes: Vec<u8>, text_address: u64) -> EmittedImageOutput {
        EmittedImageOutput {
            bytes: Vec::new(),
            final_image_layout: FinalImageLayout {
                text_address,
                data_address: 0,
                bss_address: 0,
            },
            final_text_bytes,
            final_data_bytes: Vec::new(),
            final_import_data_bytes: Vec::new(),
            callback_placement_identity_report_fingerprint: 0,
            file_name: String::new(),
            format: String::new(),
            text_bytes: 0,
            data_bytes: 0,
            bss_bytes: 0,
            symbols: 0,
            relocations: 0,
            final_image_symbols: 0,
            final_image_imports: 0,
            final_image_relocations: 0,
            executable_regions: PlacedExecutableRegionInventory {
                text_address,
                text_byte_count: 0,
                text_digest: FinalExecutableTextDigest::from_digest([0x11; 32]),
                text_report_fingerprint: 0,
                inventory_digest: PlacedExecutableRegionInventoryDigest::from_digest([0x22; 32]),
                inventory_report_fingerprint: 0,
                regions: Vec::new(),
                unclassified_gaps: Vec::new(),
            },
            data_regions: PlacedDataRegionInventory::empty(),
            import_data_regions: PlacedDataRegionInventory::empty(),
        }
    }

    #[test]
    fn x86_relative_target_resolves_forward_displacement() {
        let mut text = vec![0u8; 16];
        text[4..4 + 4].copy_from_slice(&0x40i32.to_le_bytes());
        let output = emitted_output(text, 0x1000);

        assert_eq!(decode_x86_relative_target(&output, 4).unwrap(), 0x1048);
    }

    #[test]
    fn x86_relative_target_resolves_backward_displacement() {
        let mut text = vec![0u8; 16];
        text[4..8].copy_from_slice(&(-8i32).to_le_bytes());
        let output = emitted_output(text, 0x1000);

        assert_eq!(decode_x86_relative_target(&output, 4).unwrap(), 0x1000);
    }

    #[test]
    fn x86_relative_target_rejects_truncated_fields() {
        let output = emitted_output(vec![0u8; 6], 0x1000);

        assert!(decode_x86_relative_target(&output, 4).is_err());
        assert!(decode_x86_relative_target(&output, 16).is_err());
    }

    #[test]
    fn x86_relative_target_rejects_address_overflow() {
        let mut text = vec![0u8; 8];
        text[0..4].copy_from_slice(&i32::MAX.to_le_bytes());
        let output = emitted_output(text, u64::MAX - 3);

        assert!(decode_x86_relative_target(&output, 0).is_err());
    }

    fn adrp_word(page_delta: i64) -> u32 {
        let value = page_delta as u32 & 0x1f_ffff;
        ((value >> 2) << 5) | ((value & 0b11) << 29)
    }

    fn add_imm_word(page_offset: u32) -> u32 {
        page_offset << 10
    }

    #[test]
    fn aarch64_page_target_resolves_forward_page_and_offset() {
        let mut text = vec![0u8; 0x20];
        text[0x10..0x10 + 4].copy_from_slice(&adrp_word(3).to_le_bytes());
        text[0x14..0x14 + 4].copy_from_slice(&add_imm_word(0x234).to_le_bytes());
        let output = emitted_output(text, 0x4000);

        assert_eq!(
            decode_aarch64_page_target(&output, 0x10, 0x14).unwrap(),
            0x7234
        );
    }

    #[test]
    fn aarch64_page_target_sign_extends_negative_page_delta() {
        let mut text = vec![0u8; 0x20];
        text[0x10..0x14].copy_from_slice(&adrp_word(-2).to_le_bytes());
        text[0x14..0x14 + 4].copy_from_slice(&add_imm_word(0x10).to_le_bytes());
        let output = emitted_output(text, 0x4000);

        assert_eq!(
            decode_aarch64_page_target(&output, 0x10, 0x14).unwrap(),
            0x2010
        );
    }

    #[test]
    fn aarch64_page_target_uses_the_instruction_page_base() {
        let mut text = vec![0u8; 0x20];
        text[0x14..0x14 + 4].copy_from_slice(&adrp_word(0).to_le_bytes());
        text[0x18..0x18 + 4].copy_from_slice(&add_imm_word(0x8).to_le_bytes());
        let output = emitted_output(text, 0x4000);

        assert_eq!(
            decode_aarch64_page_target(&output, 0x14, 0x18).unwrap(),
            0x4008
        );
    }

    #[test]
    fn aarch64_page_target_rejects_truncated_fields() {
        let output = emitted_output(vec![0u8; 0x14], 0x4000);

        assert!(decode_aarch64_page_target(&output, 0x10, 0x14).is_err());
        assert!(decode_aarch64_page_target(&output, 0x10, 0x20).is_err());
    }
}
