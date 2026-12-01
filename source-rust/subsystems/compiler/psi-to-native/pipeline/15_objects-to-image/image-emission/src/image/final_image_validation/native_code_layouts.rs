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
            .checked_add(u64::try_from(namespace.data_offset(offset)?).map_err(|_| {
                Diagnostic::error("native metadata data offset overflows").with_refusal_kind(
                    diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                )
            })?)
            .ok_or_else(|| {
                Diagnostic::error("native metadata data address overflows").with_refusal_kind(
                    diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                )
            })
    };
    let text_address = |offset: u64| -> Result<u64, Diagnostic> {
        output
            .final_image_layout
            .text_address
            .checked_add(u64::try_from(namespace.text_offset).map_err(|_| {
                Diagnostic::error("native metadata text offset overflows").with_refusal_kind(
                    diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                )
            })?)
            .and_then(|base| base.checked_add(offset))
            .ok_or_else(|| {
                Diagnostic::error("native metadata text address overflows").with_refusal_kind(
                    diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                )
            })
    };
    let word = |offset: usize| -> Result<u64, Diagnostic> {
        let offset = namespace.data_offset(offset)?;
        let end = offset.checked_add(8).ok_or_else(|| {
            Diagnostic::error("native metadata word end overflows")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
        })?;
        output
            .final_data_bytes
            .get(offset..end)
            .and_then(|bytes| <[u8; 8]>::try_from(bytes).ok())
            .map(u64::from_le_bytes)
            .ok_or_else(|| {
                Diagnostic::error("native metadata word is truncated").with_refusal_kind(
                    diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                )
            })
    };
    for descriptor in &pool.layouts {
        if word(descriptor.data_offset)? != text_address(descriptor.layout.entry_section_offset)?
            || word(descriptor.data_offset + 8)? != data_address(descriptor.data_offset + 24)?
            || word(descriptor.data_offset + 16)?
                != u64::try_from(descriptor.layout.regions.len()).map_err(|_| {
                    Diagnostic::error("native metadata region count overflows").with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    )
                })?
        {
            return Err(Diagnostic::error(
                "final native descriptor differs from its exact selected entry or finite region sequence",
            ).with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
        }
        for (ordinal, region) in descriptor.layout.regions.iter().enumerate() {
            let offset = descriptor.data_offset + 24 + ordinal * 16;
            if word(offset)? != text_address(region.section_offset)?
                || word(offset + 8)? != region.length
            {
                return Err(Diagnostic::error(
                    "final native region differs from finalized instruction attribution",
                )
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
            }
        }
    }
    for address in &pool.addresses {
        let SelectedImageAddressReference::NativeCodeLayout { machine } = address.reference else {
            return Err(
                Diagnostic::error("native metadata address has another image object kind")
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    ),
            );
        };
        let descriptor = pool
            .layouts
            .iter()
            .find(|row| row.layout.machine == machine)
            .ok_or_else(|| {
                Diagnostic::error("final native descriptor is absent").with_refusal_kind(
                    diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                )
            })?;
        let field = |offset: u64| -> Result<usize, Diagnostic> {
            namespace.text_offset(usize::try_from(offset).map_err(|_| {
                Diagnostic::error("native metadata relocation field overflows").with_refusal_kind(
                    diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                )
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
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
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
        )
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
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
                            .with_refusal_kind(
                                diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                            )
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
