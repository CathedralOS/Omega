// Support module for `object`: dispatches shared-component and foreign
// shared-library container emission across ELF, Mach-O, and PE writers and
// re-checks component entry effects on the emitted text bytes.

use crate::emission_error;
use diagnostics::Diagnostic;
use published_object::NativeEntryBridge;

macro_rules! delegate_shared_container_accessors {
    ($container:ty) => {
        impl $container {
            pub const fn image(&self) -> &image::FinalImage {
                match self {
                    Self::Elf(image) => image.image(),
                    Self::MachO(image) => image.image(),
                    Self::Pe(image) => image.image(),
                }
            }

            pub fn final_text_bytes(&self) -> &[u8] {
                match self {
                    Self::Elf(image) => image.final_text_bytes(),
                    Self::MachO(image) => image.final_text_bytes(),
                    Self::Pe(image) => image.final_text_bytes(),
                }
            }

            pub fn contents(&self) -> &[u8] {
                match self {
                    Self::Elf(image) => image.contents(),
                    Self::MachO(image) => image.contents(),
                    Self::Pe(image) => image.contents(),
                }
            }
        }
    };
}

#[derive(Debug)]
pub enum ComponentSharedContainer {
    Elf(crate::image_elf::ElfSharedComponentImage),
    MachO(image_macho::MachoSharedComponentImage),
    Pe(image_pe::PeSharedComponentImage),
}

delegate_shared_container_accessors!(ComponentSharedContainer);

pub struct ComponentSharedImage {
    companions: Vec<crate::NativeCompanionImage>, // Auxiliary native images (e.g. Windows helper companions) emitted alongside the component.
    body: crate::ObjectArtifact,
    entry_bridge: Option<NativeEntryBridge>,
    image: ComponentSharedContainer,
    slot_commitment: [u8; 32], // Matches the exported `__omega_slot_<hex>` symbol in `image`.
}

impl ComponentSharedImage {
    pub fn companion_images(&self) -> &[crate::NativeCompanionImage] {
        &self.companions
    }

    pub const fn body(&self) -> &crate::ObjectArtifact {
        &self.body
    }
    pub const fn entry_bridge(&self) -> Option<&NativeEntryBridge> {
        self.entry_bridge.as_ref()
    }
    pub const fn image(&self) -> &ComponentSharedContainer {
        &self.image
    }
    pub const fn slot_commitment(&self) -> &[u8; 32] {
        &self.slot_commitment
    }

    pub fn stack_demand(&self) -> Result<crate::StackDemand, Diagnostic> {
        let mut demand = self
            .body
            .entry_stack_demand()
            .map_err(|error| emission_error(format!("component stack demand: {error:?}")))?;
        if let Some(bridge) = &self.entry_bridge {
            // The bridge executes on the caller's stack before entering the body,
            // so total alignment must satisfy the body, inbound ABI, and internal ABI,
            // and entry cost includes both the bridge frame and its call-site stack bias.
            let alignment = demand
                .stack_alignment()
                .max(u32::from(bridge.request().inbound.call.stack_alignment))
                .max(u32::from(bridge.request().internal.stack_alignment));
            demand = demand
                .with_entry_cost(
                    u64::from(bridge.frame_bytes()) + u64::from(bridge.call_stack_bias()),
                    alignment,
                )
                .ok_or_else(|| emission_error("component entry stack demand overflows"))?;
        }
        Ok(demand)
    }
}

// On failure we hand `ComponentFunctionImage` back to the caller so it does
// not lose ownership of the prepared image when inspecting or retrying.
pub struct ComponentSharedImageEmissionError {
    pub function: crate::ComponentFunctionImage,
    pub diagnostic: Diagnostic,
}

pub fn emit_component_shared_image(
    function: crate::ComponentFunctionImage,
) -> Result<ComponentSharedImage, Box<ComponentSharedImageEmissionError>> {
    let crate::ComponentFunctionImage {
        body,
        entry_bridge,
        image,
        export_symbol,
        slot_commitment,
    } = function;
    let emitted = emit_shared_function_container(
        image,
        export_symbol,
        slot_commitment,
        crate::component_export_symbol(&slot_commitment).into_bytes(),
        body.profile(),
    );
    let emitted = emitted.and_then(|image| {
        let validation =
            validate_component_entry_effects(&image, &body, export_symbol, entry_bridge.as_ref());
        match validation {
            Ok(()) => Ok(image),
            Err(diagnostic) => Err((image.image().clone(), diagnostic)),
        }
    });
    match emitted {
        Ok(image) => Ok(ComponentSharedImage {
            companions: crate::companion_images::emit(&body),
            body,
            entry_bridge,
            image,
            slot_commitment,
        }),
        Err((image, diagnostic)) => Err(Box::new(ComponentSharedImageEmissionError {
            function: crate::ComponentFunctionImage {
                body,
                entry_bridge,
                image,
                export_symbol,
                slot_commitment,
            },
            diagnostic,
        })),
    }
}

#[derive(Debug)]
pub enum ForeignSharedLibraryContainer {
    Elf(crate::image_elf::ElfForeignSharedLibraryImage),
    MachO(image_macho::MachoForeignSharedLibraryImage),
    Pe(image_pe::PeForeignSharedLibraryImage),
}

delegate_shared_container_accessors!(ForeignSharedLibraryContainer);

impl ForeignSharedLibraryContainer {
    pub(crate) fn into_output(self) -> image::SharedLibraryOutput {
        match self {
            Self::Elf(image) => image.into_output(),
            Self::MachO(image) => image.into_output(),
            Self::Pe(image) => image.into_output(),
        }
    }
}

pub(crate) fn emit_foreign_shared_library_container(
    image: image::FinalImage,
    library_name: Vec<u8>,
    exports: Vec<image::SharedLibraryExport>,
    profile: Option<target::TargetProfile>,
) -> Result<ForeignSharedLibraryContainer, (image::FinalImage, Diagnostic)> {
    match image.target.object_format {
        target::ObjectFormat::Elf => {
            crate::image_elf::emit_elf_foreign_shared_library(image, library_name, exports)
                .map(ForeignSharedLibraryContainer::Elf)
                .map_err(|error| {
                    let (image, _, _, diagnostic) = error.into_parts();
                    (image, diagnostic)
                })
        }
        target::ObjectFormat::MachO => {
            let Some(platform) = profile.and_then(target::TargetProfile::macho_platform) else {
                return Err((
                    image,
                    emission_error(
                        "Mach-O foreign shared library requires an Apple deployment profile",
                    ),
                ));
            };
            image_macho::emit_macho_foreign_shared_library_for_platform(
                image,
                library_name,
                exports,
                platform,
            )
            .map(ForeignSharedLibraryContainer::MachO)
            .map_err(|error| {
                let (image, _, _, diagnostic) = error.into_parts();
                (image, diagnostic)
            })
        }
        target::ObjectFormat::Coff => {
            image_pe::emit_pe_foreign_shared_library(image, library_name, exports)
                .map(ForeignSharedLibraryContainer::Pe)
                .map_err(|error| {
                    let (image, _, _, diagnostic) = error.into_parts();
                    (image, diagnostic)
                })
        }
        target::ObjectFormat::AlphaTape
        | target::ObjectFormat::WasmModule
        | target::ObjectFormat::WasmComponent => Err((
            image,
            emission_error("target does not support foreign shared library emission"),
        )),
    }
}

pub fn emit_foreign_shared_library_container_for_platform(
    image: image::FinalImage,
    library_name: Vec<u8>,
    exports: Vec<image::SharedLibraryExport>,
    macho_platform: target::MachoPlatform,
) -> Result<ForeignSharedLibraryContainer, (image::FinalImage, Diagnostic)> {
    match image.target.object_format {
        target::ObjectFormat::MachO => image_macho::emit_macho_foreign_shared_library_for_platform(
            image,
            library_name,
            exports,
            macho_platform,
        )
        .map(ForeignSharedLibraryContainer::MachO)
        .map_err(|error| {
            let (image, _, _, diagnostic) = error.into_parts();
            (image, diagnostic)
        }),
        target::ObjectFormat::Elf
        | target::ObjectFormat::Coff
        | target::ObjectFormat::AlphaTape
        | target::ObjectFormat::WasmModule
        | target::ObjectFormat::WasmComponent => {
            emit_foreign_shared_library_container(image, library_name, exports, None)
        }
    }
}

pub(crate) fn emit_shared_function_container(
    image: image::FinalImage,
    export_symbol: image::FinalImageSymbolHandle,
    slot_commitment: [u8; 32],
    name: Vec<u8>,
    profile: Option<target::TargetProfile>,
) -> Result<ComponentSharedContainer, (image::FinalImage, Diagnostic)> {
    match image.target.object_format {
        target::ObjectFormat::Elf => crate::image_elf::emit_elf_shared_component(
            image,
            vec![crate::image_elf::ElfComponentExport {
                symbol: export_symbol,
                name,
                slot_commitment,
            }],
        )
        .map(ComponentSharedContainer::Elf)
        .map_err(|error| {
            let (image, _, diagnostic) = error.into_parts();
            (image, diagnostic)
        }),
        target::ObjectFormat::MachO => {
            let Some(platform) = profile.and_then(target::TargetProfile::macho_platform) else {
                return Err((
                    image,
                    emission_error("Mach-O shared component requires an Apple deployment profile"),
                ));
            };
            image_macho::emit_macho_shared_component_for_platform(
                image,
                vec![image_macho::MachoComponentExport {
                    symbol: export_symbol,
                    name,
                    slot_commitment,
                }],
                platform,
            )
            .map(ComponentSharedContainer::MachO)
            .map_err(|error| {
                let (image, _, diagnostic) = error.into_parts();
                (image, diagnostic)
            })
        }
        target::ObjectFormat::Coff => image_pe::emit_pe_shared_component(
            image,
            vec![image_pe::PeComponentExport {
                symbol: export_symbol,
                name,
                slot_commitment,
            }],
        )
        .map(ComponentSharedContainer::Pe)
        .map_err(|error| {
            let (image, _, diagnostic) = error.into_parts();
            (image, diagnostic)
        }),
        target::ObjectFormat::AlphaTape
        | target::ObjectFormat::WasmModule
        | target::ObjectFormat::WasmComponent => Err((
            image,
            emission_error("target does not support shared component emission"),
        )),
    }
}

fn validate_component_entry_effects(
    container: &ComponentSharedContainer,
    body: &crate::ObjectArtifact,
    export: image::FinalImageSymbolHandle,
    bridge: Option<&NativeEntryBridge>,
) -> Result<(), Diagnostic> {
    let image = container.image();
    let symbol = image.symbol_table.symbols.get(export);
    let region_index = crate::object::component_object::find_executable_region(
        &image.executable_regions,
        symbol.offset,
        symbol.size,
    )
    .ok_or_else(|| emission_error("component entry has no exact state-evidence region"))?;
    let region = &image.executable_regions[region_index];
    let complete = region
        .entry_effects
        .as_ref()
        .ok_or_else(|| emission_error("component entry lost its complete state evidence"))?;
    if let Some(bridge) = bridge {
        let function = body.entry_function();
        let body_handle =
            arena::Handle::from_parts(function.symbol.arena_index(), function.symbol.generation());
        let Some(body_symbol) = (image.symbol_table.entry_symbol == body_handle)
            .then(|| image.symbol_table.symbols.try_get(body_handle))
            .flatten()
        else {
            return Err(emission_error("component entry lost its exact body symbol"));
        };
        if body_symbol.section != image::FinalImageSection::Text
            || body_symbol.kind != native_object::SymbolKind::Function
            || body_symbol.offset != function.text_offset
            || body_symbol.size != function.byte_count
        {
            return Err(emission_error(
                "component entry changed its retained body placement",
            ));
        }
        crate::image::entry_effects::validate_body_call_target(
            bridge.request().target.architecture,
            container.final_text_bytes(),
            symbol.offset,
            bridge.call_relocation().offset,
            body_symbol.offset,
        )?;
        if complete != bridge.complete_effects() {
            return Err(emission_error(
                "component entry state differs from its checked closure",
            ));
        }
        let end = symbol
            .offset
            .checked_add(symbol.size)
            .ok_or_else(|| emission_error("component entry byte span overflows"))?;
        let bytes = container
            .final_text_bytes()
            .get(symbol.offset..end)
            .ok_or_else(|| emission_error("component entry byte span is stale"))?;
        crate::published_entry_bytes::verify_entry_bridge_bytes(bridge, bytes)
            .map_err(|reason| emission_error(reason.to_string()))?;
        if region.footprint.as_ref() != Some(bridge.adapter_effects().footprint()) {
            return Err(emission_error(
                "component entry effects differ from its physical plan",
            ));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use native_object::{
        ObjectPlan, RelocationPlan, SectionKind, SectionPlan, SymbolKind, SymbolPlan, SymbolSection,
    };

    fn minimal_macho_arm64_image() -> (image::FinalImage, image::FinalImageSymbolHandle) {
        let target = target::NativeTarget::macos_arm64();
        let text = [0xc0, 0x03, 0x5f, 0xd6];
        let mut object = ObjectPlan::with_capacity(target, 1, 1);
        object.layout.sections.insert(SectionPlan {
            kind: SectionKind::Text,
            size: text.len(),
            alignment: 4,
        });
        object.layout.entry_symbol = object.layout.symbols.insert(SymbolPlan {
            name: "entry".into(),
            section: SymbolSection::Section(SectionKind::Text),
            offset: 0,
            size: text.len(),
            kind: SymbolKind::Function,
        });
        let relocations = RelocationPlan::with_target(target);
        let imports = machine_code::import_code::EncodedImportProgram::empty(target);
        let final_image = image::build_final_image(image::FinalImageInput {
            target,
            object: &object,
            relocations: &relocations,
            import_program: &imports,
            text_bytes: &text,
            data_bytes: &[],
        });
        let symbol = final_image.symbol_table.entry_symbol;
        (final_image, symbol)
    }

    #[test]
    fn macho_foreign_shared_library_fails_closed_without_apple_profile() {
        for rejected in [
            None,
            Some(target::TargetProfile::LinuxX64),
            Some(target::TargetProfile::WindowsX64),
            Some(target::TargetProfile::Wasm32Wasi),
        ] {
            let (final_image, symbol) = minimal_macho_arm64_image();
            let result = emit_foreign_shared_library_container(
                final_image,
                b"libtest.dylib".to_vec(),
                vec![image::SharedLibraryExport {
                    symbol,
                    name: b"entry".to_vec(),
                    ordinal: None,
                }],
                rejected,
            );
            let Err((_, diagnostic)) = result else {
                panic!("expected Mach-O shared library refusal for profile {rejected:?}");
            };
            assert!(
                diagnostic
                    .message
                    .contains("requires an Apple deployment profile"),
                "unexpected diagnostic for {rejected:?}: {}",
                diagnostic.message
            );
        }

        for accepted in [
            target::TargetProfile::MacosArm64,
            target::TargetProfile::IosArm64,
            target::TargetProfile::IosArm64Simulator,
        ] {
            let (final_image, symbol) = minimal_macho_arm64_image();
            emit_foreign_shared_library_container(
                final_image,
                b"libtest.dylib".to_vec(),
                vec![image::SharedLibraryExport {
                    symbol,
                    name: b"entry".to_vec(),
                    ordinal: None,
                }],
                Some(accepted),
            )
            .unwrap_or_else(|(_, diagnostic)| {
                panic!(
                    "expected Mach-O shared library success for {accepted:?}, got {}",
                    diagnostic.message
                )
            });
        }
    }
}
