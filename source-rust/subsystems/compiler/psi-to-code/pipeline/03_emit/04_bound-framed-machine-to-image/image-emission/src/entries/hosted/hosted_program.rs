// Binds a sealed `EncodedHostedProgramEntry` to an `ObjectArtifact`, provisions any owned BSS
// stack/receiver backing, installs normalized foreign imports, and resolves symbolic entry
// fixups into either in-place text displacements or object relocation records.
use crate::entries::{hosted_entry_storage, hosted_receiver, hosted_unit_entry};
use diagnostics::Diagnostic;
use machine_code::hosted_entry::{EntryFixupKind, EntrySymbol, HostedEntryMode};
use native_object::{ObjectSymbolHandle, RelocationOrigin, RelocationRecord, SectionKind};

pub type EncodedHostedProgramEntry = published_object::HostedProgramObject<
    physical_recipes::hosted_program::HostedProgramContext<
        program_entry_contracts::hosted_receiver::AdmittedHostedReceiver,
    >,
>;

impl crate::ObjectArtifact {
    /// Additional virtual address space reserved at process entry, including
    /// the guard. Read the selected backing so launchers never recompute WCSU.
    pub fn entry_stack_mapping_bytes(&self) -> u64 {
        if let Some(dispatch) = &self.cohort_dispatch {
            return dispatch.linux_stack_mapping_bytes();
        }
        use physical_recipes::hosted_program::HostedStackBacking;
        match self
            .hosted_entry
            .as_ref()
            .map(|entry| &entry.context().backing)
        {
            Some(HostedStackBacking::Linux {
                stack: machine_code::hosted_entry::LinuxStack::Mapped { mapping_bytes },
                ..
            }) => *mapping_bytes,
            _ => 0,
        }
    }
}

pub fn bind_hosted_program_entry(
    artifact: &mut crate::ObjectArtifact,
    encoded: EncodedHostedProgramEntry,
) -> Result<(), Diagnostic> {
    if artifact.hosted_entry.is_some()
        || artifact.cohort_dispatch.is_some()
        || artifact.physical_entry.is_some()
        || artifact.psi != encoded.context().demand.psi()
        || artifact.entry != encoded.context().demand.entry()
        || artifact.target != encoded.program().target
        || artifact.profile != encoded.context().profile
    {
        return Err(Diagnostic::error(
            "hosted entry program belongs to another body, target or arrival binding",
        )
        .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed));
    }
    std::sync::Arc::make_mut(&mut artifact.imports)
        .join(encoded.imports())
        .map_err(|message| {
            Diagnostic::error(message)
                .with_refusal_kind(diagnostics::NativeRefusalKind::ImageEmissionFailed)
        })?;
    artifact.hosted_entry = Some(encoded);
    Ok(())
}

pub(crate) struct PreparedEntryShim {
    pub object: native_object::ObjectPlan,
    pub shim_bytes: Vec<u8>, // Appended immediately after `artifact.text_bytes`.
    pub relocations: native_object::RelocationPlan,
    pub shim: hosted_unit_entry::EntryShim,
}

pub(crate) fn install_import(
    object: &mut native_object::ObjectPlan,
    locator: &target::NormalizedForeignLocator,
) -> ObjectSymbolHandle {
    let existing = native_object::object_symbol_handle_by_foreign_locator(object, locator);
    if object.layout.symbols.is_valid(existing) {
        return existing;
    }
    let symbol = object.layout.symbols.insert(native_object::SymbolPlan {
        name: native_object::normalized_foreign_import_symbol_name(locator).into(),
        section: native_object::SymbolSection::None,
        offset: 0,
        size: 0,
        kind: native_object::SymbolKind::Import,
    });
    object
        .layout
        .normalized_imports
        .push(native_object::NormalizedImportPlan {
            symbol,
            locator: locator.clone().into(),
        });
    symbol
}

pub(crate) fn prepare_shim(
    artifact: &crate::ObjectArtifact,
) -> Result<Option<PreparedEntryShim>, Diagnostic> {
    let Some(binding) = &artifact.hosted_entry else {
        return Ok(None);
    };
    let code = binding.program();
    let invalid = || hosted_receiver::invalid(artifact.target);
    use physical_recipes::hosted_program::HostedStackBacking;
    let (mut object, placed) = match (code.mode, &binding.context().backing) {
        (HostedEntryMode::LoaderStack, HostedStackBacking::Loader)
            if artifact.target.object_format != target::ObjectFormat::Elf =>
        {
            ((*artifact.object).clone(), None)
        }
        (
            HostedEntryMode::LinuxArguments,
            HostedStackBacking::Linux {
                arguments: Some(_),
                stack,
            },
        )
        | (
            HostedEntryMode::LoaderStack,
            HostedStackBacking::Linux {
                arguments: None,
                stack,
            },
        ) => {
            let demand = &binding.context().demand;
            let adapter = if code.mode == HostedEntryMode::LinuxArguments {
                16
            } else {
                0
            } + if artifact.target == target::NativeTarget::linux_x64() {
                8
            } else {
                0
            };
            if machine_code::hosted_entry::LinuxStack::plan(
                artifact.target,
                demand.known_stack_bytes(),
                adapter,
                demand.requires_host_stack(),
            ) != Some(*stack)
            {
                return Err(invalid());
            }
            ((*artifact.object).clone(), None)
        }
        (HostedEntryMode::OwnedStack, HostedStackBacking::Owned(layout))
        | (HostedEntryMode::Receiver, HostedStackBacking::Receiver { layout, .. }) => {
            let (object, partitions, storage) = hosted_entry_storage::provision(artifact, layout)?;
            (object, Some((partitions, storage)))
        }
        _ => return Err(invalid()),
    };
    let imports: Vec<_> = code
        .imports
        .iter()
        .map(|locator| install_import(&mut object, locator))
        .collect();
    let destination = |symbol: EntrySymbol| -> Result<ObjectSymbolHandle, Diagnostic> {
        let storage_plan = || Ok(&placed.as_ref().ok_or_else(invalid)?.1);
        Ok(match symbol {
            EntrySymbol::Body => artifact.entry_function().symbol,
            EntrySymbol::Import(index) => *imports.get(index).ok_or_else(invalid)?,
            EntrySymbol::Scratch => storage_plan()?.scratch,
            EntrySymbol::StackTop => storage_plan()?.stack_top,
            EntrySymbol::PrivateRam(index) => {
                *storage_plan()?.private_ram.get(index).ok_or_else(invalid)?
            }
            EntrySymbol::ObservationHeader(index) => *storage_plan()?
                .observation_headers
                .get(index)
                .ok_or_else(invalid)?,
        })
    };
    let mut bytes = code.bytes.clone();
    let start = artifact.text_bytes.len();
    let form = hosted_unit_entry::unit_entry_form(artifact.target).ok_or_else(invalid)?;
    use hosted_unit_entry::EntrySurface;
    let (name, surface) = match (code.mode, artifact.target) {
        (HostedEntryMode::LinuxArguments, _) => {
            ("omega_linux_cli_entry", EntrySurface::LinuxArguments)
        }
        (HostedEntryMode::Receiver, target) if target == target::NativeTarget::windows_x64() => (
            "omega_windows_x86_64_installed_entry_ram",
            EntrySurface::WindowsReceiver,
        ),
        (HostedEntryMode::Receiver, target) if target == target::NativeTarget::windows_arm64() => (
            "omega_windows_arm64_installed_entry_ram",
            EntrySurface::WindowsReceiver,
        ),
        (HostedEntryMode::Receiver, target) if target == target::NativeTarget::linux_x64() => (
            "omega_linux_x86_64_hosted_receiver_entry",
            EntrySurface::LinuxReceiver,
        ),
        (HostedEntryMode::Receiver | HostedEntryMode::OwnedStack, target)
            if target == target::NativeTarget::macos_arm64() =>
        {
            (
                "omega_macos_arm64_installed_entry_ram",
                EntrySurface::DarwinReceiver,
            )
        }
        (HostedEntryMode::Receiver | HostedEntryMode::OwnedStack, target)
            if target == target::NativeTarget::macos_x64() =>
        {
            (
                "omega_macos_x86_64_installed_entry_ram",
                EntrySurface::DarwinReceiver,
            )
        }
        (HostedEntryMode::Receiver | HostedEntryMode::OwnedStack, target)
            if target == target::NativeTarget::linux_arm64() =>
        {
            (
                "omega_linux_arm64_installed_entry_ram",
                EntrySurface::LinuxArm64Receiver,
            )
        }
        _ => (form.name, form.surface),
    };
    let (symbol, offset) = hosted_unit_entry::install_entry_shim_metadata(
        &mut object,
        start,
        bytes.len(),
        name,
        &invalid,
    )?;
    let mut relocations = (*artifact.relocations).clone();
    for (fixup, kind) in binding.relocations() {
        // These calls were internal displacements before the migration. Resolve
        // only their declared fields after body placement; retain object relocation
        // records for receiver imports, data and x86 receiver body calls.
        if fixup.destination == EntrySymbol::Body
            && (code.mode != HostedEntryMode::Receiver
                || artifact.target.architecture == target::Architecture::Aarch64)
        {
            let origin = start.checked_add(fixup.offset).ok_or_else(invalid)?;
            match fixup.kind {
                EntryFixupKind::X86Relative32 => {
                    // `origin` points at the 4-byte displacement field, so RIP at execution is `origin + 4`.
                    let delta = i32::try_from(
                        artifact.entry_function().text_offset as i128 - origin as i128 - 4,
                    )
                    .map_err(|_| invalid())?;
                    bytes
                        .get_mut(fixup.offset..fixup.offset + 4)
                        .ok_or_else(invalid)?
                        .copy_from_slice(&delta.to_le_bytes());
                }
                EntryFixupKind::Aarch64Branch26 => {
                    // AArch64 `BL` encodes a signed 26-bit word offset (±128 MiB) from the instruction itself.
                    let delta = artifact.entry_function().text_offset as i128 - origin as i128;
                    if !origin.is_multiple_of(4)
                        || delta % 4 != 0
                        || !(-134_217_728..134_217_728).contains(&delta)
                    {
                        return Err(invalid());
                    }
                    bytes
                        .get_mut(fixup.offset..fixup.offset + 4)
                        .ok_or_else(invalid)?
                        .copy_from_slice(
                            &(0x9400_0000 | ((delta / 4) as u32 & 0x03ff_ffff)).to_le_bytes(),
                        );
                }
                EntryFixupKind::Aarch64Page21 | EntryFixupKind::Aarch64PageOffset12 => {
                    return Err(invalid());
                }
            }
        } else {
            let destination = destination(fixup.destination)?;
            relocations.push_record(RelocationRecord {
                origin: RelocationOrigin::Materialization {
                    object_symbol_handle: symbol,
                },
                section: SectionKind::Text,
                offset: offset.checked_add(fixup.offset).ok_or_else(invalid)?,
                byte_width: 4,
                symbol_handle: destination,
                addend: fixup.addend,
                kind,
            });
        }
    }
    let mut shim = surface.shim(symbol, offset);
    if code.mode == HostedEntryMode::OwnedStack {
        shim = shim.with_stack(
            binding.context().demand.clone(),
            placed.ok_or_else(invalid)?.0,
        );
    }
    Ok(Some(PreparedEntryShim {
        object,
        shim_bytes: bytes,
        relocations,
        shim,
    }))
}

pub(crate) fn prepare(
    artifact: &crate::ObjectArtifact,
) -> Result<Option<hosted_unit_entry::PreparedEntry>, Diagnostic> {
    let Some(prepared) = prepare_shim(artifact)? else {
        return Ok(None);
    };
    let mut text = Vec::with_capacity(artifact.text_bytes.len() + prepared.shim_bytes.len());
    text.extend_from_slice(&artifact.text_bytes);
    text.extend_from_slice(&prepared.shim_bytes);
    Ok(Some(hosted_unit_entry::PreparedEntry {
        object: prepared.object,
        text,
        relocations: prepared.relocations,
        shim: prepared.shim,
    }))
}
