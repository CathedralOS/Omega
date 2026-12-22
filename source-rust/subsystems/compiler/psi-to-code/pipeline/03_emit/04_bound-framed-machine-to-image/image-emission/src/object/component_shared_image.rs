// Support module for `object`: dispatches shared-component and foreign
// shared-library container emission across ELF, Mach-O, and PE writers and
// re-checks component entry effects on the emitted text bytes.

use diagnostics::Diagnostic;
use published_object::NativeEntryBridge;

#[derive(Debug)]
pub enum ComponentSharedContainer {
    Elf(crate::image_elf::ElfSharedComponentImage),
    MachO(image_macho::MachoSharedComponentImage),
    Pe(image_pe::PeSharedComponentImage),
}

impl ComponentSharedContainer {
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
        let mut demand = self.body.entry_stack_demand().map_err(|error| {
            Diagnostic::error(format!("component stack demand: {error:?}"))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
        })?;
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
                .ok_or_else(|| {
                    Diagnostic::error("component entry stack demand overflows")
                        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
                })?;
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

impl ForeignSharedLibraryContainer {
    pub(crate) fn into_output(self) -> image::SharedLibraryOutput {
        match self {
            Self::Elf(image) => image.into_output(),
            Self::MachO(image) => image.into_output(),
            Self::Pe(image) => image.into_output(),
        }
    }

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

pub fn emit_foreign_shared_library_container(
    image: image::FinalImage,
    library_name: Vec<u8>,
    exports: Vec<image::SharedLibraryExport>,
) -> Result<ForeignSharedLibraryContainer, (image::FinalImage, Diagnostic)> {
    emit_foreign_shared_library_container_for_platform(
        image,
        library_name,
        exports,
        target::MachoPlatform::Macos,
    )
}

pub fn emit_foreign_shared_library_container_for_platform(
    image: image::FinalImage,
    library_name: Vec<u8>,
    exports: Vec<image::SharedLibraryExport>,
    macho_platform: target::MachoPlatform,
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
            Diagnostic::error("target does not support foreign shared library emission")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed),
        )),
    }
}

pub(crate) fn emit_shared_function_container(
    image: image::FinalImage,
    export_symbol: image::FinalImageSymbolHandle,
    slot_commitment: [u8; 32],
    name: Vec<u8>,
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
        target::ObjectFormat::MachO => image_macho::emit_macho_shared_component(
            image,
            vec![image_macho::MachoComponentExport {
                symbol: export_symbol,
                name,
                slot_commitment,
            }],
        )
        .map(ComponentSharedContainer::MachO)
        .map_err(|error| {
            let (image, _, diagnostic) = error.into_parts();
            (image, diagnostic)
        }),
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
            Diagnostic::error("target does not support shared component emission")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed),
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
    .ok_or_else(|| {
        Diagnostic::error("component entry has no exact state-evidence region")
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
    })?;
    let region = &image.executable_regions[region_index];
    let complete = region.entry_effects.as_ref().ok_or_else(|| {
        Diagnostic::error("component entry lost its complete state evidence")
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
    })?;
    if let Some(bridge) = bridge {
        let function = body.entry_function();
        let body_handle =
            arena::Handle::from_parts(function.symbol.arena_index(), function.symbol.generation());
        let Some(body_symbol) = (image.symbol_table.entry_symbol == body_handle)
            .then(|| image.symbol_table.symbols.try_get(body_handle))
            .flatten()
        else {
            return Err(
                Diagnostic::error("component entry lost its exact body symbol")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed),
            );
        };
        if body_symbol.section != image::FinalImageSection::Text
            || body_symbol.kind != native_object::SymbolKind::Function
            || body_symbol.offset != function.text_offset
            || body_symbol.size != function.byte_count
        {
            return Err(
                Diagnostic::error("component entry changed its retained body placement")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed),
            );
        }
        crate::image::entry_effects::validate_body_call_target(
            bridge.request().target.architecture,
            container.final_text_bytes(),
            symbol.offset,
            bridge.call_relocation().offset,
            body_symbol.offset,
        )?;
        if complete != bridge.complete_effects() {
            return Err(Diagnostic::error(
                "component entry state differs from its checked closure",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed));
        }
        let end = symbol.offset.checked_add(symbol.size).ok_or_else(|| {
            Diagnostic::error("component entry byte span overflows")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
        })?;
        let bytes = container
            .final_text_bytes()
            .get(symbol.offset..end)
            .ok_or_else(|| {
                Diagnostic::error("component entry byte span is stale")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
            })?;
        crate::published_entry_bytes::verify_entry_bridge_bytes(bridge, bytes).map_err(
            |reason| {
                Diagnostic::error(reason.to_string())
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
            },
        )?;
        if region.footprint.as_ref() != Some(bridge.adapter_effects().footprint()) {
            return Err(
                Diagnostic::error("component entry effects differ from its physical plan")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed),
            );
        }
    }
    Ok(())
}
