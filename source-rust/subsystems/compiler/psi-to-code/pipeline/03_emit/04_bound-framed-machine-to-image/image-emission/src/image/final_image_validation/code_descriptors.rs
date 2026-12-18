// Verify that emitted `.text` code-descriptor address instructions and `.data`
// descriptor table cells in `EmittedImageOutput` resolve to their exact
// runtime virtual addresses (or 0 for trap slots).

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
    let descriptor_key = |source: published_object::CodeDescriptorSource| match source {
        published_object::CodeDescriptorSource::Machine(id) => id.get(),
    };
    let descriptors_sorted = pool.addresses.len() > 1
        && pool
            .descriptors
            .windows(2)
            .all(|pair| descriptor_key(pair[0].source) < descriptor_key(pair[1].source));
    for address in &pool.addresses {
        let expected_source = address_source(address);
        let descriptor = expected_source
            .and_then(|source| {
                let key = descriptor_key(source);
                usize::try_from(key.saturating_sub(1))
                    .ok()
                    .and_then(|slot| pool.descriptors.get(slot))
                    .filter(|descriptor| descriptor.source == source)
                    .or_else(|| {
                        if descriptors_sorted {
                            pool.descriptors
                                .binary_search_by_key(&key, |descriptor| {
                                    descriptor_key(descriptor.source)
                                })
                                .ok()
                                .map(|index| &pool.descriptors[index])
                        } else {
                            pool.descriptors
                                .iter()
                                .find(|descriptor| descriptor.source == source)
                        }
                    })
            })
            .ok_or_else(|| {
                Diagnostic::error("final selected machine address has no retained storage")
                    .with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    )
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
                        .with_refusal_kind(
                            diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                        )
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
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
        }
    }
    for descriptor in &pool.descriptors {
        let entries =
            target_entries(pool.catalogs.callables(), descriptor.source).map_err(|reason| {
                Diagnostic::error(format!(
                    "final selected machine storage is invalid: {reason:?}"
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
            })?;
        for (slot, machine) in entries.enumerate() {
            // Each code-descriptor table slot is an 8-byte little-endian
            // virtual address targeting the machine's placed `.text` entry, or
            // `0` for an unoccupied/trap slot.
            let expected_target = if let Some(machine) = machine {
                let function = artifact.function_on_machine(machine).ok_or_else(|| {
                    Diagnostic::error("final selected machine cell has no function")
                        .with_refusal_kind(
                            diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                        )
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
                        .with_refusal_kind(
                            diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                        )
                })?;
            let row_end = row_offset.checked_add(8).ok_or_else(|| {
                Diagnostic::error("final selected machine cell end overflows").with_refusal_kind(
                    diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                )
            })?;
            let actual_target = output
                .final_data_bytes
                .get(row_offset..row_end)
                .and_then(|bytes| <[u8; 8]>::try_from(bytes).ok())
                .map(u64::from_le_bytes)
                .ok_or_else(|| {
                    Diagnostic::error("final selected machine cell is truncated").with_refusal_kind(
                        diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                    )
                })?;
            if actual_target != expected_target {
                return Err(Diagnostic::error(
                    "final selected machine cell does not resolve to its exact function or trap",
                )
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
            }
        }
    }
    Ok(())
}

fn section_address(section_address: u64, offset: usize) -> Result<u64, Diagnostic> {
    u64::try_from(offset)
        .ok()
        .and_then(|offset| section_address.checked_add(offset))
        .ok_or_else(|| {
            Diagnostic::error("final selected machine target address overflows")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
        })
}
