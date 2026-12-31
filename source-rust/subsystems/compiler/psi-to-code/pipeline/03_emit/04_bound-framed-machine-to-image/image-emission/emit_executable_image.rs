// We dispatch executable and foreign shared-library image emission from an
// `ObjectArtifact` (`emit_executable_image`) and verify emitted outputs against
// independent replay (`validate_direct_executable_image_output`).
//
// `ObjectArtifact::settle_elf_loader` upgrades a `Direct` request to
// `DynamicElf` when an ELF artifact carries normalized imports, refusing
// missing or mismatched interpreter plans before emission. `emit_executable_image`
// then enforces that private object definitions are complete and routes:
// - import-bearing ELF objects to `emit_dynamic_elf_image`;
// - direct ELF, Mach-O (optionally code-signed), and PE/COFF (with loader stack
//   reserve sizing) objects through `emit_direct_executable_image_signed`;
// - `ForeignSharedLibrary` requests through `emit_foreign_shared_library_image`,
//   which validates export sections, materializes aligned exported data and
//   callback relocations into `FinalImage`, and hands off to the format writer.

// Scope boundary: WebAssembly module/component requests and Alpha tapes are
// refused here because they emit through separate pipelines. Default emission
// trusts the format writers to resolve fixups and place regions; independent
// replay and PE unwind verification run in `validate_direct_executable_image_output`.

pub use target::ExecutableImageEmissionRequest;

use diagnostics::Diagnostic;
use image::{EmittedImageOutput, emitted_direct_executable_output};
use target::{Architecture, NativeTarget, NormalizedElfInterpreterPlan, ObjectFormat};
use terminal_psi::TerminalPsiIdentity;

use crate::image::dynamic_elf::{
    DynamicElfOrchestrationError, RequestedDynamicElfImage, emit_dynamic_elf_image,
};
use crate::image::final_image_validation::validate_terminal_image;
use crate::{
    ObjectArtifact, ObjectBoundarySettlement, ObjectCodeAttribution, ObjectCompilerPrivateFunction,
    ObjectFunction, ObjectPortEffect,
};

impl ObjectArtifact {
    pub fn settle_elf_loader(
        &self,
        request: ExecutableImageEmissionRequest,
        elf_interpreter: Option<&NormalizedElfInterpreterPlan>,
    ) -> Result<ExecutableImageEmissionRequest, Box<RequestedExecutableImageError>> {
        if !requires_dynamic_elf(self) {
            return Ok(request);
        }
        let ExecutableImageEmissionRequest::Direct { subsystem, .. } = request else {
            return Ok(request);
        };
        match elf_interpreter {
            Some(interpreter) if interpreter.target().native_target() == self.target() => Ok(
                ExecutableImageEmissionRequest::dynamic_elf(interpreter.clone()),
            ),
            Some(interpreter) => Err(Box::new(
                RequestedExecutableImageError::UnexpectedDynamicElfInterpreter {
                    interpreter: interpreter.clone(),
                    diagnostic: Diagnostic::error(format!(
                        "ELF interpreter selected for target `{}` cannot load an object emitted for {:?}",
                        interpreter.target().target_name(),
                        self.target(),
                    )).with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed),
                },
            )),
            None => Err(Box::new(
                RequestedExecutableImageError::MissingDynamicElfInterpreter {
                    target: self.target(),
                    subsystem,
                    diagnostic: Diagnostic::error(
                        "missing output configuration: dynamically linked ELF output requires an interpreter pathname; select `Build.elf_interpreter` for the target, whose environment declares no default",
                    ).with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed),
                },
            )),
        }
    }
}

fn requires_dynamic_elf(artifact: &ObjectArtifact) -> bool {
    artifact.target().object_format == ObjectFormat::Elf
        && !artifact.object().layout.normalized_imports.is_empty()
}

#[derive(Debug)]
#[must_use = "requested image emission retains its exact authority boundary"]
pub enum RequestedExecutableImage {
    Direct(ExecutableImage),
    DynamicElf(RequestedDynamicElfImage),
}

impl RequestedExecutableImage {
    pub const fn output(&self) -> &EmittedImageOutput {
        match self {
            Self::Direct(image) => image.output(),
            Self::DynamicElf(image) => image.output(),
        }
    }
}

#[derive(Debug)]
#[must_use = "requested image-emission rejection may retain loader custody"]
pub enum RequestedExecutableImageError {
    MissingDynamicElfInterpreter {
        target: target::NativeTarget,
        subsystem: u16,
        diagnostic: Diagnostic,
    },
    UnexpectedDynamicElfInterpreter {
        interpreter: NormalizedElfInterpreterPlan,
        diagnostic: Diagnostic,
    },
    Direct(Diagnostic),
    DynamicElf(std::sync::Arc<DynamicElfOrchestrationError>),
}

impl RequestedExecutableImageError {
    pub fn diagnostic(&self) -> &Diagnostic {
        match self {
            Self::MissingDynamicElfInterpreter { diagnostic, .. }
            | Self::UnexpectedDynamicElfInterpreter { diagnostic, .. }
            | Self::Direct(diagnostic) => diagnostic,
            Self::DynamicElf(error) => error.diagnostic(),
        }
    }
}

impl std::fmt::Display for RequestedExecutableImageError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.diagnostic().fmt(formatter)
    }
}

impl std::error::Error for RequestedExecutableImageError {}

pub fn emit_executable_image(
    artifact: &ObjectArtifact,
    request: ExecutableImageEmissionRequest,
) -> Result<RequestedExecutableImage, Box<RequestedExecutableImageError>> {
    crate::object::private_object_composition::require_definitions(&artifact.object).map_err(
        |error| {
            Box::new(RequestedExecutableImageError::Direct(
                Diagnostic::error(error.to_string()).with_refusal_kind(
                    diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                ),
            ))
        },
    )?;
    match (requires_dynamic_elf(artifact), request) {
        (true, ExecutableImageEmissionRequest::DynamicElf { interpreter }) => {
            emit_dynamic_elf_image(artifact, interpreter)
                .map(|emission| {
                    RequestedExecutableImage::DynamicElf(RequestedDynamicElfImage {
                        artifact: artifact.clone(),
                        emission,
                    })
                })
                .map_err(|error| {
                    Box::new(RequestedExecutableImageError::DynamicElf(
                        std::sync::Arc::from(error),
                    ))
                })
        }
        (true, ExecutableImageEmissionRequest::Direct { subsystem, .. }) => Err(Box::new(
            RequestedExecutableImageError::MissingDynamicElfInterpreter {
                target: artifact.target(),
                subsystem,
                diagnostic: Diagnostic::error(
                    "import-bearing ELF image emission requires an exact normalized interpreter input",
                ).with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed),
            },
        )),
        (false, ExecutableImageEmissionRequest::DynamicElf { interpreter }) => Err(Box::new(
            RequestedExecutableImageError::UnexpectedDynamicElfInterpreter {
                interpreter,
                diagnostic: Diagnostic::error(
                    "a normalized ELF interpreter cannot select the dynamic writer without normalized ELF imports",
                ).with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed),
            },
        )),
        (
            false,
            ExecutableImageEmissionRequest::Direct {
                subsystem,
                code_signature_identifier,
            },
        ) => emit_direct_executable_image_signed(
            artifact,
            subsystem,
            code_signature_identifier.as_deref(),
        )
        .map(RequestedExecutableImage::Direct)
        .map_err(|diagnostic| Box::new(RequestedExecutableImageError::Direct(diagnostic))),
        (_, ExecutableImageEmissionRequest::ForeignSharedLibrary(shared)) => {
            emit_foreign_shared_library_image(artifact, shared)
                .map(RequestedExecutableImage::Direct)
                .map_err(|diagnostic| Box::new(RequestedExecutableImageError::Direct(diagnostic)))
        }
        (
            _,
            ExecutableImageEmissionRequest::WasmModule
            | ExecutableImageEmissionRequest::WasmComponent,
        ) => Err(Box::new(RequestedExecutableImageError::Direct(
            Diagnostic::error(
                "WebAssembly module and component requests emit through the Wasm pipeline, not native object-image linking",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed),
        ))),
    }
}

fn can_emit_executable_image(target: NativeTarget) -> bool {
    target.pointer_size == 8
        && target.pointer_alignment == 8
        && matches!(
            (target.object_format, target.architecture),
            (ObjectFormat::Elf, Architecture::Aarch64)
                | (ObjectFormat::Elf, Architecture::X86_64)
                | (ObjectFormat::MachO, Architecture::Aarch64)
                | (ObjectFormat::MachO, Architecture::X86_64)
                | (ObjectFormat::Coff, Architecture::X86_64)
                | (ObjectFormat::Coff, Architecture::Aarch64)
        )
}

pub(crate) fn emit_direct_executable_image_signed(
    artifact: &ObjectArtifact,
    subsystem: u16,
    code_signature_identifier: Option<&str>,
) -> Result<ExecutableImage, Diagnostic> {
    if !can_emit_executable_image(artifact.target) {
        return Err(Diagnostic::error(format!(
            "cannot emit terminal-Psi executable image for {:?}",
            artifact.target
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
    }
    super::require_ordinary_image_root(artifact)?;
    let prepared_entry = crate::entries::hosted_unit_entry::prepare(artifact)?;
    let prepared =
        crate::entries::hosted_unit_entry::prepared_parts(artifact, prepared_entry.as_ref());
    let image = super::build_entry_image(artifact, &prepared)?;
    let final_image_symbol_digest = image::final_image_symbol_digest(&image);
    let output = match artifact.target.object_format {
        ObjectFormat::Elf => crate::image_elf::emit_elf_executable(image),
        ObjectFormat::MachO => {
            let platform = require_macho_platform(artifact)?;
            image_macho::emit_macho_program_for_platform(
                image,
                code_signature_identifier,
                macho_stack_size(artifact)?,
                platform,
            )
        }
        ObjectFormat::Coff => {
            image_pe::emit_pe_executable(image, subsystem, pe_stack_reserve(artifact)?)
        }
        ObjectFormat::AlphaTape => {
            return Err(Diagnostic::error(
                "Alpha tape emission does not accept a native object image",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed));
        }
        ObjectFormat::WasmModule | ObjectFormat::WasmComponent => {
            return Err(
                Diagnostic::error("WebAssembly image emission is not yet implemented")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed),
            );
        }
    }?;
    // Writers resolve fixups and place emitted regions. Independent replay
    // belongs to retained-artifact receiving checks and backend tests.
    let output = emitted_direct_executable_output(output);
    Ok(ExecutableImage {
        companions: crate::companion_images::emit(artifact),
        psi: artifact.psi,
        target: artifact.target,
        subsystem: matches!(artifact.target.object_format, ObjectFormat::Coff).then_some(subsystem),
        functions: std::sync::Arc::clone(&artifact.functions),
        private_functions: std::sync::Arc::clone(&artifact.private_functions),
        semantic_code_attribution: std::sync::Arc::clone(&artifact.semantic_code_attribution),
        port_effects: std::sync::Arc::clone(&artifact.port_effects),
        boundary_settlements: std::sync::Arc::clone(&artifact.boundary_settlements),
        foreign_calls: std::sync::Arc::clone(&artifact.foreign_calls),
        final_image_symbol_digest,
        foreign_shared_library: None,
        output,
    })
}

fn validate_foreign_export_section(
    object_format: ObjectFormat,
    section: &[u8],
    is_data: bool,
    has_relocations: bool,
    declaration_path: &str,
) -> Result<(), Diagnostic> {
    if section.is_empty() {
        return Ok(());
    }
    let supported = match (object_format, is_data) {
        (ObjectFormat::Coff, false) => matches!(section, b".text"),
        (ObjectFormat::Coff, true) => matches!(section, b".data" | b".rdata"),
        (ObjectFormat::Elf, false) => matches!(section, b".text"),
        (ObjectFormat::Elf, true) => {
            matches!(section, b".data" | b".data.rel.ro")
                || (!has_relocations && matches!(section, b".rodata"))
        }
        (ObjectFormat::MachO, false) => matches!(section, b"__TEXT,__text"),
        (ObjectFormat::MachO, true) => {
            matches!(section, b"__DATA,__data" | b"__DATA_CONST,__const")
                || (!has_relocations && matches!(section, b"__TEXT,__const"))
        }
        (ObjectFormat::AlphaTape | ObjectFormat::WasmModule | ObjectFormat::WasmComponent, _) => {
            false
        }
    };
    if !supported {
        let rendered = String::from_utf8_lossy(section);
        return Err(Diagnostic::error(format!(
            "foreign shared library export `{declaration_path}` names unsupported target section `{rendered}` for {object_format:?}"
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed));
    }
    Ok(())
}

fn emit_foreign_shared_library_image(
    artifact: &ObjectArtifact,
    shared: target::ForeignSharedLibraryRequest,
) -> Result<ExecutableImage, Diagnostic> {
    if !can_emit_executable_image(artifact.target) {
        return Err(Diagnostic::error(format!(
            "cannot emit foreign shared library for {:?}",
            artifact.target
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
    }
    super::require_ordinary_image_root(artifact)?;
    let mut image = image::build_final_image(image::FinalImageInput {
        target: artifact.target(),
        import_program: &artifact.imports,
        object: artifact.object(),
        relocations: artifact.relocations(),
        text_bytes: artifact.text_bytes(),
        data_bytes: artifact.data_bytes(),
    });
    let mut emitted_bridges: Vec<(u64, image::FinalImageSymbolHandle)> = Vec::new();
    let mut resolve_export_symbol = |image: &mut image::FinalImage,
                                     machine_id: u64,
                                     label: &str|
     -> Result<image::FinalImageSymbolHandle, Diagnostic> {
        if let Some(&(_, handle)) = emitted_bridges
            .iter()
            .find(|&&(cached_machine, _)| cached_machine == machine_id)
        {
            return Ok(handle);
        }
        let function = artifact
            .functions
            .iter()
            .find(|function| function.machine.get() == machine_id)
            .ok_or_else(|| {
                Diagnostic::error(format!(
                    "foreign shared library export `{label}` (machine {machine_id}) was not emitted into the object"
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
            })?;
        let expected_name = native_object::object_symbol_name(artifact.object(), function.symbol);
        let body_handle = image
            .symbol_table
            .symbols
            .iter()
            .find(|(_, symbol)| {
                symbol.name.as_ref() == expected_name
                    && symbol.section == image::FinalImageSection::Text
                    && symbol.offset == function.text_offset
                    && symbol.size == function.byte_count
            })
            .map(|(handle, _)| handle)
            .ok_or_else(|| {
                Diagnostic::error(format!(
                    "foreign shared library export `{label}` has no final image symbol"
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
            })?;
        let export_handle = match artifact
            .foreign_export_entries
            .binary_search_by_key(&machine_id, |entry| entry.context().entry.get())
            .ok()
            .map(|index| &artifact.foreign_export_entries[index])
        {
            Some(transport) => match transport.bridge() {
                Some(bridge) => {
                    if bridge.request().target != artifact.target() {
                        return Err(Diagnostic::error(format!(
                            "foreign shared library export `{label}` entry bridge target differs from image target"
                        ))
                        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed));
                    }
                    crate::published_entry_bytes::verify_entry_bridge_bytes(bridge, bridge.bytes())
                        .map_err(|error| {
                            Diagnostic::error(format!(
                                "foreign shared library export `{label}` entry bridge verification failed: {error}"
                            ))
                            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
                        })?;
                    let bridge_offset = image
                        .memory
                        .text
                        .len()
                        .checked_add(15)
                        .ok_or_else(|| {
                            Diagnostic::error(format!(
                                "foreign shared library export `{label}` entry bridge offset overflows"
                            ))
                            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
                        })?
                        & !15;
                    image.memory.text.resize(bridge_offset, 0);
                    image.memory.text.extend_from_slice(bridge.bytes());
                    let bridge_name: std::sync::Arc<str> =
                        format!("omega_foreign_export_entry_{machine_id}").into();
                    let bridge_handle =
                        image.symbol_table.symbols.insert(image::FinalImageSymbol {
                            name: std::sync::Arc::clone(&bridge_name),
                            section: image::FinalImageSection::Text,
                            offset: bridge_offset,
                            size: bridge.bytes().len(),
                            kind: native_object::SymbolKind::Function,
                        });
                    let relocation_offset = bridge_offset
                        .checked_add(bridge.call_relocation().offset)
                        .ok_or_else(|| {
                            Diagnostic::error(format!(
                                "foreign shared library export `{label}` entry bridge call offset overflows"
                            ))
                            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
                        })?;
                    image
                        .relocation_table
                        .relocations
                        .insert(image::FinalImageRelocation {
                            section: image::FinalImageSection::Text,
                            offset: relocation_offset,
                            byte_width: 4,
                            symbol_handle: body_handle,
                            addend: 0,
                            kind: bridge.call_relocation().kind,
                        });
                    image.executable_regions.push(image::FinalExecutableRegion {
                        origin: image::FinalExecutableRegionOrigin::CompilerFunction,
                        section_offset: bridge_offset,
                        byte_count: bridge.bytes().len(),
                        symbol: bridge_name,
                        footprint: Some(bridge.adapter_effects().footprint().clone()),
                        entry_effects: Some(transport.context().effects.clone()),
                    });
                    bridge_handle
                }
                None => {
                    if let Some(region_index) =
                        crate::object::component_object::find_executable_region(
                            &image.executable_regions,
                            function.text_offset,
                            function.byte_count,
                        )
                    {
                        image.executable_regions[region_index].entry_effects =
                            Some(transport.context().effects.clone());
                    }
                    body_handle
                }
            },
            None => {
                return Err(Diagnostic::error(format!(
                    "foreign shared library export `{label}` (machine {machine_id}) has no planned inbound ABI transport"
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed));
            }
        };
        emitted_bridges.push((machine_id, export_handle));
        Ok(export_handle)
    };
    let mut exports = Vec::with_capacity(shared.exports.len());
    for (index, export) in shared.exports.iter().enumerate() {
        match &export.target {
            target::ForeignSharedLibraryExportTarget::Unresolved => {
                return Err(Diagnostic::error(format!(
                    "foreign shared library export `{}` lost its resolved target",
                    export.declaration_path
                ))
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed));
            }
            target::ForeignSharedLibraryExportTarget::Function { machine_id } => {
                validate_foreign_export_section(
                    artifact.target.object_format,
                    &export.section,
                    false,
                    false,
                    &export.declaration_path,
                )?;
                let handle =
                    resolve_export_symbol(&mut image, *machine_id, &export.declaration_path)?;
                exports.push(image::SharedLibraryExport {
                    symbol: handle,
                    name: export.export_name.clone(),
                    ordinal: export.ordinal,
                });
            }
            target::ForeignSharedLibraryExportTarget::Data {
                bytes,
                align,
                relocations,
            } => {
                validate_foreign_export_section(
                    artifact.target.object_format,
                    &export.section,
                    true,
                    !relocations.is_empty(),
                    &export.declaration_path,
                )?;
                if bytes.is_empty() {
                    return Err(Diagnostic::error(format!(
                        "foreign shared library data export `{}` cannot be zero-sized",
                        export.declaration_path
                    ))
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed));
                }
                let align = usize::try_from((*align).max(1)).map_err(|_| {
                    Diagnostic::error(format!(
                        "foreign shared library data export `{}` alignment overflows",
                        export.declaration_path
                    ))
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
                })?;
                if !align.is_power_of_two() {
                    return Err(Diagnostic::error(format!(
                        "foreign shared library data export `{}` alignment {} is not a power of two",
                        export.declaration_path, align
                    ))
                    .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed));
                }
                let pad = (align - (image.memory.data.len() % align)) % align;
                if pad > 0 {
                    let pad_offset = image.memory.data.len();
                    image.memory.data.resize(pad_offset + pad, 0);
                    image.data_regions.push(image::FinalDataRegion {
                        origin: image::FinalDataRegionOrigin::AlignmentPadding,
                        section_offset: pad_offset,
                        byte_count: pad,
                        symbol: format!("omega_export_data_pad_{index}").into(),
                    });
                }
                let data_offset = image.memory.data.len();
                image.memory.data.extend_from_slice(bytes);
                let symbol_name: std::sync::Arc<str> = format!("omega_export_data_{index}").into();
                image.data_regions.push(image::FinalDataRegion {
                    origin: image::FinalDataRegionOrigin::CompilerData,
                    section_offset: data_offset,
                    byte_count: bytes.len(),
                    symbol: symbol_name.clone(),
                });
                let data_handle = image.symbol_table.symbols.insert(image::FinalImageSymbol {
                    name: symbol_name,
                    section: image::FinalImageSection::Data,
                    offset: data_offset,
                    size: bytes.len(),
                    kind: native_object::SymbolKind::Object,
                });
                for reloc in relocations {
                    let reloc_offset = usize::try_from(reloc.offset).map_err(|_| {
                        Diagnostic::error(format!(
                            "foreign shared library data export `{}` relocation offset overflows",
                            export.declaration_path
                        ))
                        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
                    })?;
                    let reloc_end = reloc_offset.checked_add(8).ok_or_else(|| {
                        Diagnostic::error(format!(
                            "foreign shared library data export `{}` relocation end overflows",
                            export.declaration_path
                        ))
                        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
                    })?;
                    if reloc_end > bytes.len() || bytes[reloc_offset..reloc_end] != [0u8; 8] {
                        return Err(Diagnostic::error(format!(
                            "foreign shared library data export `{}` relocation at +{reloc_offset} is out of bounds or non-zero",
                            export.declaration_path
                        ))
                        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed));
                    }
                    let callback_handle = resolve_export_symbol(
                        &mut image,
                        reloc.target_machine_id,
                        &export.declaration_path,
                    )?;
                    image
                        .relocation_table
                        .relocations
                        .insert(image::FinalImageRelocation {
                            section: image::FinalImageSection::Data,
                            offset: data_offset + reloc_offset,
                            byte_width: 8,
                            kind: native_object::RelocationKind::Absolute64,
                            symbol_handle: callback_handle,
                            addend: 0,
                        });
                }
                exports.push(image::SharedLibraryExport {
                    symbol: data_handle,
                    name: export.export_name.clone(),
                    ordinal: export.ordinal,
                });
            }
        }
    }
    let final_image_symbol_digest = image::final_image_symbol_digest(&image);
    let container = crate::object::component_shared_image::emit_foreign_shared_library_container(
        image,
        shared.library_name.clone(),
        exports,
        artifact.profile,
    )
    .map_err(|(_, diagnostic)| diagnostic)?;
    let format = match artifact.target.object_format {
        ObjectFormat::Coff => "pe-dll",
        ObjectFormat::Elf => "elf-so",
        ObjectFormat::MachO => "macho-dylib",
        ObjectFormat::WasmModule => "wasm-module",
        ObjectFormat::WasmComponent => "wasm-component",
        ObjectFormat::AlphaTape => "alpha-tape",
    };
    let image::SharedLibraryOutput {
        image: final_image,
        bytes,
        final_text_bytes,
    } = container.into_output();
    let final_data_bytes = final_image.memory.data;
    let executable_regions =
        image::place_executable_extent(&final_text_bytes, final_image.executable_regions, 0)?;
    let data_regions = image::place_data_extent(
        &final_data_bytes,
        final_image.data_regions,
        0,
        "initialized data",
    )?;
    let output = EmittedImageOutput {
        bytes,
        final_image_layout: image::FinalImageLayout::default(),
        text_bytes: final_text_bytes.len(),
        data_bytes: final_data_bytes.len(),
        bss_bytes: final_image.memory.bss_size,
        symbols: final_image.symbol_table.symbols.len(),
        relocations: final_image.relocation_table.relocations.len(),
        final_image_symbols: final_image.symbol_table.symbols.len(),
        final_image_imports: final_image.symbol_table.imports.len(),
        final_image_relocations: final_image.relocation_table.relocations.len(),
        final_text_bytes,
        final_data_bytes: final_data_bytes.into(),
        final_import_data_bytes: Vec::new(),
        callback_placement_identity_report_fingerprint: 0,
        file_name: shared.file_name.as_str().into(),
        format: format.into(),
        executable_regions,
        data_regions,
        import_data_regions: image::PlacedDataRegionInventory::empty(),
    };
    Ok(ExecutableImage {
        companions: crate::companion_images::emit(artifact),
        psi: artifact.psi,
        target: artifact.target,
        subsystem: None,
        functions: std::sync::Arc::clone(&artifact.functions),
        private_functions: std::sync::Arc::clone(&artifact.private_functions),
        semantic_code_attribution: std::sync::Arc::clone(&artifact.semantic_code_attribution),
        port_effects: std::sync::Arc::clone(&artifact.port_effects),
        boundary_settlements: std::sync::Arc::clone(&artifact.boundary_settlements),
        foreign_calls: std::sync::Arc::clone(&artifact.foreign_calls),
        final_image_symbol_digest,
        foreign_shared_library: Some(shared),
        output,
    })
}

fn require_macho_platform_for_profile(
    profile: Option<target::TargetProfile>,
) -> Result<target::MachoPlatform, Diagnostic> {
    profile
        .and_then(target::TargetProfile::macho_platform)
        .ok_or_else(|| {
            crate::emission_error("Mach-O image emission requires an Apple deployment profile")
        })
}

fn require_macho_platform(artifact: &ObjectArtifact) -> Result<target::MachoPlatform, Diagnostic> {
    require_macho_platform_for_profile(artifact.profile)
}

pub(super) fn macho_stack_size(artifact: &ObjectArtifact) -> Result<u64, Diagnostic> {
    let frames = if let Some(dispatch) = &artifact.cohort_dispatch {
        dispatch.max_known_stack_bytes
    } else {
        artifact
            .hosted_entry
            .as_ref()
            .filter(|entry| {
                matches!(
                    entry.context().backing,
                    physical_recipes::hosted_program::HostedStackBacking::Loader
                )
            })
            .map_or(0, |entry| {
                entry
                    .context()
                    .demand
                    .known_stack_bytes()
                    .saturating_add(entry.program().call_overhead)
            })
    };
    let platform = require_macho_platform(artifact)?;
    artifact
        .target
        .macho_stack_size_for_platform(frames, platform)
        .ok_or_else(|| {
            Diagnostic::error("Mach-O main stack size overflows")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
        })
}

/// A hosted entry on the loader's stack gets a reserve that fits its
/// checked frames; any other entry runs on its own stack.
fn pe_stack_reserve(artifact: &ObjectArtifact) -> Result<u64, Diagnostic> {
    if let Some(dispatch) = &artifact.cohort_dispatch {
        return artifact
            .target
            .loader_stack_supply_bytes(dispatch.max_known_stack_bytes)
            .ok_or_else(|| {
                Diagnostic::error("hosted cohort entry: stack reserve overflows").with_refusal_kind(
                    diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed,
                )
            });
    }
    let Some(entry) = artifact.hosted_entry.as_ref() else {
        return Ok(target::WINDOWS_LOADER_STACK_RESERVE_BYTES);
    };
    let context = entry.context();
    if !matches!(
        context.backing,
        physical_recipes::hosted_program::HostedStackBacking::Loader
    ) {
        return Ok(target::WINDOWS_LOADER_STACK_RESERVE_BYTES);
    }
    artifact
        .target
        .loader_stack_supply_bytes(
            context
                .demand
                .known_stack_bytes()
                .saturating_add(entry.program().call_overhead),
        )
        .ok_or_else(|| {
            Diagnostic::error("hosted loader-stack entry: stack reserve overflows")
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed)
        })
}

pub fn validate_direct_executable_image(
    artifact: &ObjectArtifact,
    image: &ExecutableImage,
) -> Result<(), Diagnostic> {
    validate_direct_executable_image_output(artifact, image, image.output())
}

pub fn validate_direct_executable_image_output(
    artifact: &ObjectArtifact,
    image: &ExecutableImage,
    output: &EmittedImageOutput,
) -> Result<(), Diagnostic> {
    crate::function_fragments::replay::validate(artifact)?;
    if artifact.target().object_format == ObjectFormat::Coff {
        crate::unwind_check::validate(artifact, output)?;
    }
    if image.companions != crate::companion_images::emit(artifact)
        || artifact.psi() != image.psi()
        || artifact.target() != image.target()
        || !(std::sync::Arc::ptr_eq(&artifact.functions, &image.functions)
            || artifact.functions() == image.functions())
        || !(std::sync::Arc::ptr_eq(&artifact.private_functions, &image.private_functions)
            || artifact.private_functions() == image.private_functions())
        || !(std::sync::Arc::ptr_eq(
            &artifact.semantic_code_attribution,
            &image.semantic_code_attribution,
        ) || artifact.semantic_code_attribution() == image.semantic_code_attribution())
        || !(std::sync::Arc::ptr_eq(&artifact.port_effects, &image.port_effects)
            || artifact.port_effects() == image.port_effects())
        || !(std::sync::Arc::ptr_eq(&artifact.boundary_settlements, &image.boundary_settlements)
            || artifact.boundary_settlements() == image.boundary_settlements())
        || !(std::sync::Arc::ptr_eq(&artifact.foreign_calls, &image.foreign_calls)
            || artifact.foreign_calls() == image.foreign_calls())
    {
        return Err(Diagnostic::error(
            "terminal object and executable image have different semantic or evidence identity",
        )
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
    }
    if let Some(shared) = image.foreign_shared_library.as_ref() {
        let replayed = emit_foreign_shared_library_image(artifact, shared.clone())?;
        if replayed.final_image_symbol_digest != image.final_image_symbol_digest
            || replayed.output.bytes != output.bytes
        {
            return Err(Diagnostic::error(
                "foreign shared library image does not match its exact replayed emission",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
        }
        return Ok(());
    }
    let prepared_entry = crate::entries::hosted_unit_entry::prepare(artifact)?;
    let prepared =
        crate::entries::hosted_unit_entry::prepared_parts(artifact, prepared_entry.as_ref());
    let replayed_final_image = super::build_entry_image(artifact, &prepared)?;
    if image.final_image_symbol_digest != image::final_image_symbol_digest(&replayed_final_image) {
        return Err(Diagnostic::error(
            "terminal executable image symbol evidence does not match its exact object entry/data-symbol table",
        ).with_refusal_kind(diagnostics::NativeRefusalKind::ImageRelocationOrLayoutFailed));
    }
    validate_terminal_image(artifact, &prepared, output)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExecutableImage {
    companions: Vec<crate::NativeCompanionImage>,
    psi: TerminalPsiIdentity,
    target: NativeTarget,
    subsystem: Option<u16>, // `Some` only for COFF/PE direct executables; `None` for ELF, Mach-O, and shared libraries.
    functions: std::sync::Arc<[ObjectFunction]>,
    private_functions: std::sync::Arc<[ObjectCompilerPrivateFunction]>,
    semantic_code_attribution: std::sync::Arc<[ObjectCodeAttribution]>,
    port_effects: std::sync::Arc<[ObjectPortEffect]>,
    boundary_settlements: std::sync::Arc<[ObjectBoundarySettlement]>,
    foreign_calls: std::sync::Arc<[crate::ObjectForeignCall]>,
    final_image_symbol_digest: image::FinalImageSymbolDigest,
    foreign_shared_library: Option<target::ForeignSharedLibraryRequest>, // Retained for replay validation when emitted as a foreign shared library.
    output: EmittedImageOutput,
}

impl ExecutableImage {
    pub fn companion_images(&self) -> &[crate::NativeCompanionImage] {
        &self.companions
    }

    pub const fn psi(&self) -> TerminalPsiIdentity {
        self.psi
    }

    pub const fn target(&self) -> NativeTarget {
        self.target
    }

    pub const fn subsystem(&self) -> Option<u16> {
        self.subsystem
    }

    pub const fn output(&self) -> &EmittedImageOutput {
        &self.output
    }

    pub fn boundary_settlements(&self) -> &[ObjectBoundarySettlement] {
        &self.boundary_settlements
    }

    /// Instruction ranges that implement an explicit process exit in this
    /// fixed-address executable. The host can attribute an observed system
    /// call to its Omega operation even when a unit return also exits zero.
    pub fn linux_process_exit_sites(&self) -> impl Iterator<Item = std::ops::Range<u64>> + '_ {
        linux_process_exit_sites(self.target, &self.boundary_settlements, &self.output)
    }

    /// Return addresses of this image's never-returning foreign calls; see
    /// [`linux_foreign_exit_returns`].
    pub fn linux_process_exit_returns(&self) -> Vec<u64> {
        linux_foreign_exit_returns(self.target, &self.foreign_calls, &self.output)
    }

    pub fn foreign_calls(&self) -> &[crate::ObjectForeignCall] {
        &self.foreign_calls
    }

    pub fn functions(&self) -> &[ObjectFunction] {
        &self.functions
    }

    pub fn private_functions(&self) -> &[ObjectCompilerPrivateFunction] {
        &self.private_functions
    }

    pub fn port_effects(&self) -> &[ObjectPortEffect] {
        &self.port_effects
    }

    pub fn semantic_code_attribution(&self) -> &[ObjectCodeAttribution] {
        &self.semantic_code_attribution
    }

    pub const fn final_image_symbol_digest(&self) -> image::FinalImageSymbolDigest {
        self.final_image_symbol_digest
    }
}

fn is_hosted_linux_target(target: NativeTarget) -> bool {
    target == NativeTarget::linux_x64() || target == NativeTarget::linux_arm64()
}

pub(crate) fn linux_process_exit_sites<'image>(
    target: NativeTarget,
    settlements: &'image [ObjectBoundarySettlement],
    output: &'image EmittedImageOutput,
) -> impl Iterator<Item = std::ops::Range<u64>> + 'image {
    settlements.iter().filter_map(move |site| {
        if !is_hosted_linux_target(target)
            || !matches!(
                site.settlement.realization,
                target_vocabulary::BoundaryRealization::HostedExitProcessI32(_)
            )
        {
            return None;
        }
        let start = output
            .final_image_layout
            .text_address
            .checked_add(u64::try_from(site.text_offset).ok()?)?;
        let end = start.checked_add(u64::try_from(site.settlement.byte_count).ok()?)?;
        Some(start..end)
    })
}

/// Return addresses of the foreign calls that never return normally, such as
/// a bound libc `exit`. A dynamically linked program makes its exit system
/// call inside the library, so the host attributes that call to Omega by
/// finding one of these addresses as the first program frame of its stack.
pub(crate) fn linux_foreign_exit_returns(
    target: NativeTarget,
    calls: &[crate::ObjectForeignCall],
    output: &EmittedImageOutput,
) -> Vec<u64> {
    if !is_hosted_linux_target(target) {
        return Vec::new();
    }
    calls
        .iter()
        .filter(|call| {
            matches!(
                call.owner,
                target_vocabulary::CallSiteOwner::ExternalCompletion(_)
                    | target_vocabulary::CallSiteOwner::InvokeNoNormal(_)
            )
        })
        .filter_map(|call| {
            output
                .final_image_layout
                .text_address
                .checked_add(u64::try_from(call.return_text_offset).ok()?)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::require_macho_platform_for_profile;

    #[test]
    fn macho_profile_resolution_fails_closed_on_missing_or_non_apple_profile() {
        for rejected in [
            None,
            Some(target::TargetProfile::LinuxX64),
            Some(target::TargetProfile::LinuxArm64),
            Some(target::TargetProfile::WindowsX64),
            Some(target::TargetProfile::Wasm32Wasi),
        ] {
            let error = require_macho_platform_for_profile(rejected)
                .expect_err("non-Apple or absent profile must fail closed");
            assert!(
                error
                    .message
                    .contains("requires an Apple deployment profile"),
                "unexpected diagnostic for {rejected:?}: {}",
                error.message
            );
        }
        assert_eq!(
            require_macho_platform_for_profile(Some(target::TargetProfile::MacosX64)).unwrap(),
            target::MachoPlatform::Macos
        );
        assert_eq!(
            require_macho_platform_for_profile(Some(target::TargetProfile::MacosArm64)).unwrap(),
            target::MachoPlatform::Macos
        );
        assert_eq!(
            require_macho_platform_for_profile(Some(target::TargetProfile::IosArm64)).unwrap(),
            target::MachoPlatform::Ios
        );
        assert_eq!(
            require_macho_platform_for_profile(Some(target::TargetProfile::IosArm64Simulator))
                .unwrap(),
            target::MachoPlatform::IosSimulator
        );
    }
}
