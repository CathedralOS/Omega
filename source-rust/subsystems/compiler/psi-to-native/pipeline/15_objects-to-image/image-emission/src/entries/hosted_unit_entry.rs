// An ordinary hosted import has no finite foreign-stack bound. Keep the
// loader's OS-backed stack for that closure instead of switching onto a
// fixed BSS stack sized only for the checked Omega frames.
mod loader_stack {
    use super::UnitEntryForm;
    use diagnostics::Diagnostic;

    fn invalid(reason: &str) -> Diagnostic {
        Diagnostic::error(format!("hosted loader-stack entry: {reason}"))
    }

    fn require_hosted_entry(artifact: &crate::ObjectArtifact) -> Result<(), Diagnostic> {
        if artifact.profile().is_none_or(|profile| {
            profile.program_entry_slot().schema != target::ProgramEntrySchema::HostedApplication
        }) || artifact.physical_entry_binding().is_some()
            || artifact.hosted_receiver_binding().is_some()
            || !artifact.has_free_unit_entry()?
        {
            return Err(invalid("requires the exact free Unit hosted program entry"));
        }
        let demand = crate::derive_stack_demand(artifact, artifact.entry)
            .map_err(|error| invalid(&error.to_string()))?;
        if !demand.requires_host_stack() || demand.ceiling_bytes().is_some() {
            return Err(invalid("closure has no hosted foreign-stack demand"));
        }
        Ok(())
    }

    pub(super) fn validate(
        form: &UnitEntryForm,
        artifact: &crate::ObjectArtifact,
        object: &native_object::ObjectPlan,
        text: &[u8],
        relocations: &native_object::RelocationPlan,
        shim: &super::EntryShim,
        output: &image::EmittedImageOutput,
    ) -> Result<(), Diagnostic> {
        require_hosted_entry(artifact)?;
        let start = artifact.text_bytes.len();
        let bytes = text
            .get(start..)
            .ok_or_else(|| invalid("entry span is outside its text"))?;
        if !crate::hosted_loader::matches_entry(
            artifact.target,
            start,
            artifact.entry_function().text_offset,
            bytes,
        ) {
            return Err(invalid("loader stack, call, return or image entry changed"));
        }
        let mut expected_object = artifact.object.clone();
        let mut expected_text = artifact.text_bytes.clone();
        let (symbol, offset) = super::install_entry_shim(
            &mut expected_object,
            &mut expected_text,
            bytes,
            form.name,
            &|| invalid("entry text section is missing"),
        )?;
        if *shim != form.surface.shim(symbol, offset)
            || *object != expected_object
            || text != expected_text
            || *relocations != artifact.relocations
            || !super::unique_region(object, symbol, offset, bytes.len(), output)
            || output.final_text_bytes.get(offset..text.len()) != Some(bytes)
            || !(form.header_check)(output, offset, bytes)
        {
            return Err(invalid("loader stack, call, return or image entry changed"));
        }
        Ok(())
    }
}

mod owned_stack {
    use super::{EntryShim, UnitEntryForm};
    use crate::entries::hosted_entry_storage::HostedEntryPartitions;
    use diagnostics::Diagnostic;
    use native_object::ObjectPlan;

    #[derive(Debug, Clone, PartialEq, Eq)]
    pub(crate) struct HostedUnitStackPlan {
        pub(in crate::entries) demand: crate::StackDemand,
        pub(in crate::entries) partitions: HostedEntryPartitions,
    }

    fn invalid() -> Diagnostic {
        Diagnostic::error("free Unit entry lost exact stack, call, or loader-continuation custody")
    }

    fn call_overhead(target: target::NativeTarget) -> u64 {
        if target.architecture == target::Architecture::Aarch64 {
            0
        } else if target == target::NativeTarget::windows_x64() {
            40
        } else {
            8
        }
    }

    pub(super) fn validate(
        form: &UnitEntryForm,
        artifact: &crate::ObjectArtifact,
        object: &ObjectPlan,
        text: &[u8],
        shim: &EntryShim,
        output: &image::EmittedImageOutput,
    ) -> Result<(), Diagnostic> {
        let target = artifact.target;
        let plan = shim.stack.as_ref().ok_or_else(invalid)?;
        let (symbol, offset) = shim.symbol_offset();
        if plan.demand.psi() != artifact.psi
            || plan.demand.target() != artifact.target()
            || plan.demand.entry() != artifact.entry()
            || artifact.physical_entry_binding().is_some()
            || artifact.hosted_receiver_binding().is_some()
            || offset != artifact.text_bytes.len()
            || object.layout.entry_symbol != symbol
        {
            return Err(invalid());
        }
        let byte_count = text.len().checked_sub(offset).ok_or_else(invalid)?;
        if !super::unique_region(object, symbol, offset, byte_count, output) {
            return Err(invalid());
        }
        let bytes = output
            .final_text_bytes
            .get(offset..offset + byte_count)
            .ok_or_else(invalid)?;
        if !(form.header_check)(output, offset, bytes) {
            return Err(Diagnostic::error(form.header_error));
        }
        let demand = &plan.demand;
        let original_bss = artifact.original_bss_bytes()?;
        let context = artifact
            .hosted_entry
            .as_ref()
            .ok_or_else(invalid)?
            .context();
        let physical_recipes::hosted_program::HostedStackBacking::Owned(layout) = &context.backing
        else {
            return Err(invalid());
        };
        let partitions =
            crate::entries::hosted_entry_storage::partitions(target, layout, original_bss)?;
        // The byte verifier checks the target calling convention independently
        // of the stack dimensions selected by the physical planner.
        let expected_stack_bytes = demand
            .ceiling_bytes()
            .and_then(|bytes| bytes.max(16).checked_add(call_overhead(target)))
            .and_then(|bytes| bytes.checked_next_multiple_of(16))
            .ok_or_else(invalid)?;
        if partitions != plan.partitions || partitions.stack_byte_count != expected_stack_bytes {
            return Err(invalid());
        }
        crate::entries::hosted_entry_storage::validate_partitions(
            target,
            demand,
            partitions,
            original_bss,
            output,
        )?;
        let address = output
            .final_image_layout
            .text_address
            .checked_add(offset as u64)
            .ok_or_else(invalid)?;
        let entry = output
            .final_image_layout
            .text_address
            .checked_add(artifact.entry_function().text_offset as u64)
            .ok_or_else(invalid)?;
        if target.architecture == target::Architecture::Aarch64 {
            crate::entries::hosted_receiver::validate_aarch64_entry(
                target,
                bytes,
                address,
                entry,
                output.final_image_layout.bss_address,
                partitions,
                &[],
            )
        } else {
            validate_x86_64(
                target,
                bytes,
                address,
                entry,
                output.final_image_layout.bss_address,
                partitions,
            )
        }
    }

    fn validate_x86_64(
        target: target::NativeTarget,
        bytes: &[u8],
        address: u64,
        entry: u64,
        bss: u64,
        partitions: HostedEntryPartitions,
    ) -> Result<(), Diagnostic> {
        let continuation = bss
            .checked_add(partitions.saved_continuation_offset)
            .ok_or_else(invalid)?;
        let stack_top = bss
            .checked_add(partitions.stack_offset)
            .and_then(|v| v.checked_add(partitions.stack_byte_count))
            .ok_or_else(invalid)?;
        let mut cursor = 0;
        read_pointer(
            bytes,
            address,
            &mut cursor,
            &[0x48, 0x89, 0x25],
            continuation,
        )?;
        read_pointer(bytes, address, &mut cursor, &[0x48, 0x8d, 0x25], stack_top)?;
        if target == target::NativeTarget::windows_x64() {
            read_exact(bytes, &mut cursor, &[0x48, 0x83, 0xec, 0x20])?;
        }
        read_pointer(bytes, address, &mut cursor, &[0xe8], entry)?;
        read_pointer(
            bytes,
            address,
            &mut cursor,
            &[0x48, 0x8b, 0x25],
            continuation,
        )?;
        let tail = if target == target::NativeTarget::linux_x64() {
            crate::hosted_loader::LINUX_X64_EXIT_ZERO
        } else {
            &[0x31, 0xc0, 0xc3]
        };
        read_exact(bytes, &mut cursor, tail)?;
        if cursor != bytes.len() {
            return Err(invalid());
        }
        Ok(())
    }

    fn read_exact(bytes: &[u8], cursor: &mut usize, expected: &[u8]) -> Result<(), Diagnostic> {
        let end = cursor.checked_add(expected.len()).ok_or_else(invalid)?;
        if bytes.get(*cursor..end) != Some(expected) {
            return Err(invalid());
        }
        *cursor = end;
        Ok(())
    }

    fn read_pointer(
        bytes: &[u8],
        address: u64,
        cursor: &mut usize,
        opcode: &[u8],
        expected: u64,
    ) -> Result<(), Diagnostic> {
        read_exact(bytes, cursor, opcode)?;
        let displacement = crate::codec_bytes::u32_at(bytes, *cursor).ok_or_else(invalid)? as i32;
        *cursor = cursor.checked_add(4).ok_or_else(invalid)?;
        if address
            .checked_add(*cursor as u64)
            .and_then(|v| v.checked_add_signed(i64::from(displacement)))
            != Some(expected)
        {
            return Err(invalid());
        }
        Ok(())
    }

    #[cfg(test)]
    mod tests {
        use super::*;
        use crate::entries::hosted_entry_storage::HostedEntryStorage;

        #[test]
        fn stack_switch_replay_rejects_changed_backing_call_restore_and_completion() {
            let mut symbols = arena::Arena::new();
            let scratch = symbols.insert(native_object::SymbolPlan::default());
            let stack_top = symbols.insert(native_object::SymbolPlan::default());
            let storage = HostedEntryStorage {
                scratch,
                stack_top,
                private_ram: Vec::new(),
                observation_headers: Vec::new(),
            };
            let address = 0x10000u64;
            let entry = 0x8000u64;
            let bss = 0x30000u64;
            let partitions = HostedEntryPartitions {
                saved_continuation_offset: 0,
                stack_offset: 16,
                stack_byte_count: 9 * 1024 * 1024,
                allocation_offset: 16 + 9 * 1024 * 1024,
                end_offset: 16 + 9 * 1024 * 1024,
            };
            for target in [
                target::NativeTarget::windows_x64(),
                target::NativeTarget::linux_x64(),
                target::NativeTarget::macos_x64(),
            ] {
                use entry_planning::hosted_entry::plan_hosted_entry;
                use machine_code::hosted_entry::{EntrySymbol, HostedEntryMode};
                use native_encoding::hosted_entry::encode_hosted_entry;
                let plan = plan_hosted_entry(target, HostedEntryMode::OwnedStack, &[]).unwrap();
                let encoded = encode_hosted_entry(plan).unwrap();
                let mut bytes = encoded.bytes;
                let mut pointers = Vec::new();
                for fixup in encoded.fixups {
                    match fixup.destination {
                        EntrySymbol::Body => {
                            let delta = i32::try_from(
                                entry as i128 - address as i128 - fixup.offset as i128 - 4,
                            )
                            .unwrap();
                            bytes[fixup.offset..fixup.offset + 4]
                                .copy_from_slice(&delta.to_le_bytes());
                        }
                        EntrySymbol::Scratch => pointers.push((fixup.offset, storage.scratch)),
                        EntrySymbol::StackTop => pointers.push((fixup.offset, storage.stack_top)),
                        _ => panic!("unexpected unit entry relocation"),
                    }
                }
                for (field, symbol) in pointers {
                    let destination = if symbol == scratch {
                        bss
                    } else {
                        bss + partitions.allocation_offset
                    };
                    let displacement =
                        i32::try_from(destination as i128 - (address + field as u64 + 4) as i128)
                            .unwrap();
                    bytes[field..field + 4].copy_from_slice(&displacement.to_le_bytes());
                }
                validate_x86_64(target, &bytes, address, entry, bss, partitions).unwrap();
                for bit in 0..bytes.len() * 8 {
                    let mut changed = bytes.clone();
                    changed[bit / 8] ^= 1 << (bit % 8);
                    assert!(
                        validate_x86_64(target, &changed, address, entry, bss, partitions).is_err(),
                        "{target:?} bit {bit}"
                    );
                }
                assert!(
                    validate_x86_64(target, &bytes, address, entry, bss + 16, partitions).is_err()
                );
                assert!(
                    validate_x86_64(target, &bytes, address, entry + 4, bss, partitions).is_err()
                );
                assert!(
                    validate_x86_64(
                        target,
                        &bytes[..bytes.len() - 1],
                        address,
                        entry,
                        bss,
                        partitions
                    )
                    .is_err()
                );
            }
        }
    }
}

use diagnostics::Diagnostic;
use native_object::{
    ObjectPlan, ObjectSymbolHandle, SectionKind, SymbolKind, SymbolPlan, SymbolSection,
};

#[derive(Clone, PartialEq, Eq)]
pub(crate) struct EntryShim {
    pub(crate) surface: EntrySurface,
    pub(crate) symbol: ObjectSymbolHandle,
    pub(crate) offset: usize,
    pub(crate) stack: Option<owned_stack::HostedUnitStackPlan>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum EntrySurface {
    Physical,
    ProvisionedUnit,
    DarwinReceiver,
    LinuxReceiver,
    LinuxArm64Receiver,
    WindowsReceiver,
    DarwinUnit,
    DarwinX86_64Unit,
    WindowsUnit,
    WindowsArm64Unit,
    LinuxUnit,
    LinuxArm64Unit,
}

impl EntrySurface {
    pub(crate) const fn shim(self, symbol: ObjectSymbolHandle, offset: usize) -> EntryShim {
        EntryShim {
            surface: self,
            symbol,
            offset,
            stack: None,
        }
    }
}

impl EntryShim {
    pub(crate) const fn symbol_offset(&self) -> (ObjectSymbolHandle, usize) {
        (self.symbol, self.offset)
    }
    pub(crate) fn with_stack(
        mut self,
        demand: crate::StackDemand,
        partitions: crate::entries::hosted_entry_storage::HostedEntryPartitions,
    ) -> Self {
        self.surface = EntrySurface::ProvisionedUnit;
        self.stack = Some(owned_stack::HostedUnitStackPlan { demand, partitions });
        self
    }
}

pub(crate) struct PreparedEntry {
    pub object: ObjectPlan,
    pub text: Vec<u8>,
    pub relocations: native_object::RelocationPlan,
    pub shim: EntryShim,
}

pub(crate) struct PreparedParts<'a> {
    pub object: &'a ObjectPlan,
    pub text_bytes: &'a [u8],
    pub relocations: &'a native_object::RelocationPlan,
    pub entry_shim: Option<&'a EntryShim>,
}

pub(crate) fn prepared_parts<'a>(
    artifact: &'a crate::ObjectArtifact,
    prepared_entry: Option<&'a PreparedEntry>,
) -> PreparedParts<'a> {
    prepared_entry.map_or(
        PreparedParts {
            object: artifact.object(),
            text_bytes: artifact.text_bytes(),
            relocations: artifact.relocations(),
            entry_shim: None,
        },
        |prepared| PreparedParts {
            object: &prepared.object,
            text_bytes: prepared.text.as_slice(),
            relocations: &prepared.relocations,
            entry_shim: Some(&prepared.shim),
        },
    )
}

pub(crate) struct UnitEntryForm {
    pub(crate) name: &'static str,
    pub(crate) surface: EntrySurface,
    header_check: fn(&image::EmittedImageOutput, usize, &[u8]) -> bool,
    header_error: &'static str,
}

pub(crate) fn unit_entry_form(target: target::NativeTarget) -> Option<UnitEntryForm> {
    Some(if target == target::NativeTarget::macos_arm64() {
        UnitEntryForm {
            name: "omega_darwin_unit_entry",
            surface: EntrySurface::DarwinUnit,
            header_check: |output, offset, _expected| {
                main_points_to(&output.bytes, offset, target::NativeTarget::macos_arm64())
            },
            header_error: "Mach-O LC_MAIN does not select the exact Unit entry adapter",
        }
    } else if target == target::NativeTarget::macos_x64() {
        UnitEntryForm {
            name: "omega_darwin_x86_64_unit_entry",
            surface: EntrySurface::DarwinX86_64Unit,
            header_check: |output, offset, _expected| {
                main_points_to(&output.bytes, offset, target::NativeTarget::macos_x64())
            },
            header_error: "Mach-O LC_MAIN does not select the exact Darwin x86-64 Unit entry adapter",
        }
    } else if target == target::NativeTarget::windows_x64() {
        UnitEntryForm {
            name: "omega_windows_unit_entry",
            surface: EntrySurface::WindowsUnit,
            header_check: |output, offset, expected| {
                pe_entry_points_to(
                    &output.bytes,
                    target::NativeTarget::windows_x64(),
                    offset,
                    expected,
                )
            },
            header_error: "PE AddressOfEntryPoint does not select the exact Unit entry adapter",
        }
    } else if target == target::NativeTarget::windows_arm64() {
        UnitEntryForm {
            name: "omega_windows_arm64_unit_entry",
            surface: EntrySurface::WindowsArm64Unit,
            header_check: |output, offset, expected| {
                pe_entry_points_to(
                    &output.bytes,
                    target::NativeTarget::windows_arm64(),
                    offset,
                    expected,
                )
            },
            header_error: "PE AddressOfEntryPoint does not select the exact Windows ARM64 Unit entry adapter",
        }
    } else if target == target::NativeTarget::linux_x64() {
        UnitEntryForm {
            name: "omega_linux_x86_64_unit_entry",
            surface: EntrySurface::LinuxUnit,
            header_check: |output, offset, expected| {
                elf_entry_points_to(
                    &output.bytes,
                    62,
                    output.final_image_layout.text_address,
                    offset,
                    expected,
                )
            },
            header_error: "ELF e_entry does not select the exact Linux x86-64 Unit entry adapter",
        }
    } else if target == target::NativeTarget::linux_arm64() {
        UnitEntryForm {
            name: "omega_linux_arm64_unit_entry",
            surface: EntrySurface::LinuxArm64Unit,
            header_check: |output, offset, expected| {
                elf_entry_points_to(
                    &output.bytes,
                    183,
                    output.final_image_layout.text_address,
                    offset,
                    expected,
                )
            },
            header_error: "ELF e_entry does not select the exact Linux ARM64 Unit entry adapter",
        }
    } else {
        return None;
    })
}

pub(crate) fn prepare(
    artifact: &crate::ObjectArtifact,
) -> Result<Option<PreparedEntry>, Diagnostic> {
    crate::object_artifact::installed_stack::require_installed_root_provision(artifact)
        .map_err(|error| Diagnostic::error(error.to_string()))?;
    if artifact.physical_entry_binding().is_some() {
        return crate::entries::physical_entry::prepare(artifact).map(Some);
    }
    crate::hosted_program::prepare(artifact)
}

pub(crate) fn install_entry_shim(
    object: &mut ObjectPlan,
    text: &mut Vec<u8>,
    bytes: &[u8],
    name: &str,
    missing_text_section: &dyn Fn() -> Diagnostic,
) -> Result<(ObjectSymbolHandle, usize), Diagnostic> {
    let offset = text.len();
    text.extend_from_slice(bytes);
    let section = object
        .layout
        .sections
        .iter()
        .find(|(_, row)| row.kind == SectionKind::Text)
        .map(|(handle, _)| handle)
        .ok_or_else(missing_text_section)?;
    object.layout.sections.get_mut(section).size = text.len();
    let symbol = object.layout.symbols.insert(SymbolPlan {
        name: name.into(),
        section: SymbolSection::Section(SectionKind::Text),
        offset,
        size: bytes.len(),
        kind: SymbolKind::Function,
    });
    object.layout.entry_symbol = symbol;
    Ok((symbol, offset))
}

pub(crate) fn unique_region(
    object: &ObjectPlan,
    symbol: ObjectSymbolHandle,
    offset: usize,
    byte_count: usize,
    output: &image::EmittedImageOutput,
) -> bool {
    let name = native_object::object_symbol_name(object, symbol);
    output
        .executable_regions
        .regions
        .iter()
        .filter(|region| {
            region.origin == image::FinalExecutableRegionOrigin::CompilerFunction
                && region.symbol == name
                && region.section_offset == offset
                && region.byte_count == byte_count
        })
        .count()
        == 1
}

pub(crate) fn validate_unit_shim(
    shim: &EntryShim,
    artifact: &crate::ObjectArtifact,
    object: &ObjectPlan,
    text: &[u8],
    relocations: &native_object::RelocationPlan,
    output: &image::EmittedImageOutput,
) -> Result<(), Diagnostic> {
    let form = unit_entry_form(artifact.target)
        .ok_or_else(|| Diagnostic::error("Unit entry has no mechanics row"))?;
    if shim.surface == EntrySurface::ProvisionedUnit {
        owned_stack::validate(&form, artifact, object, text, shim, output)
    } else {
        loader_stack::validate(&form, artifact, object, text, relocations, shim, output)
    }
}

pub(crate) fn pe_entry_points_to(
    bytes: &[u8],
    target: target::NativeTarget,
    shim_offset: usize,
    expected_shim: &[u8],
) -> bool {
    fn word16(bytes: &[u8], offset: usize) -> Option<u16> {
        crate::codec_bytes::u16_at(bytes, offset)
    }
    fn word32(bytes: &[u8], offset: usize) -> Option<u32> {
        crate::codec_bytes::u32_at(bytes, offset)
    }
    let expected_machine = match (target.object_format, target.architecture) {
        (target::ObjectFormat::Coff, target::Architecture::X86_64) => 0x8664,
        (target::ObjectFormat::Coff, target::Architecture::Aarch64) => 0xaa64,
        _ => return false,
    };
    if bytes.get(0..2) != Some(b"MZ") {
        return false;
    }
    let Some(pe) = word32(bytes, 0x3c).and_then(|pe| usize::try_from(pe).ok()) else {
        return false;
    };
    let Some(signature_end) = pe.checked_add(4) else {
        return false;
    };
    if bytes.get(pe..signature_end) != Some(b"PE\0\0") {
        return false;
    }
    let Some(coff) = pe.checked_add(4) else {
        return false;
    };
    if word16(bytes, coff) != Some(expected_machine) {
        return false;
    }
    let Some(sections) = word16(bytes, coff + 2) else {
        return false;
    };
    let Some(optional_size) = word16(bytes, coff + 16) else {
        return false;
    };
    let Some(optional) = coff.checked_add(20) else {
        return false;
    };
    if word16(bytes, optional) != Some(0x20b) {
        return false;
    }
    let Some(entry_rva) = word32(bytes, optional + 16) else {
        return false;
    };
    let Some(first_section) = optional.checked_add(usize::from(optional_size)) else {
        return false;
    };
    let mut text = None;
    for index in 0..usize::from(sections) {
        let Some(header) = first_section
            .checked_add(index.saturating_mul(40))
            .filter(|header| header.checked_add(40).is_some_and(|end| end <= bytes.len()))
        else {
            return false;
        };
        if bytes.get(header..header + 8) != Some(b".text\0\0\0") {
            continue;
        }
        if text.is_some() {
            return false;
        }
        let Some(virtual_address) = word32(bytes, header + 12) else {
            return false;
        };
        let Some(raw_size) = word32(bytes, header + 16) else {
            return false;
        };
        let Some(raw_pointer) = word32(bytes, header + 20) else {
            return false;
        };
        text = Some((virtual_address, raw_size, raw_pointer));
    }
    let Some((virtual_address, raw_size, raw_pointer)) = text else {
        return false;
    };
    if u64::from(entry_rva) != u64::from(virtual_address).saturating_add(shim_offset as u64) {
        return false;
    }
    let Some(raw_start) = (raw_pointer as usize).checked_add(shim_offset) else {
        return false;
    };
    let Some(raw_end) = raw_start.checked_add(expected_shim.len()) else {
        return false;
    };
    if raw_end - (raw_pointer as usize) > raw_size as usize {
        return false;
    }
    bytes.get(raw_start..raw_end) == Some(expected_shim)
}

pub(crate) fn elf_entry_points_to(
    bytes: &[u8],
    machine: u16,
    text_address: u64,
    shim_offset: usize,
    expected_shim: &[u8],
) -> bool {
    fn word16(bytes: &[u8], offset: usize) -> Option<u16> {
        crate::codec_bytes::u16_at(bytes, offset)
    }
    fn word64(bytes: &[u8], offset: usize) -> Option<u64> {
        crate::codec_bytes::u64_at(bytes, offset)
    }
    if bytes.get(0..4) != Some(&[0x7f, b'E', b'L', b'F'])
        || bytes.get(4) != Some(&2)
        || bytes.get(5) != Some(&1)
        || word16(bytes, 16) != Some(2)
        || word16(bytes, 18) != Some(machine)
    {
        return false;
    }
    let Some(entry) = word64(bytes, 24) else {
        return false;
    };
    if entry != text_address.saturating_add(shim_offset as u64) {
        return false;
    }
    let Some(program_headers) = word64(bytes, 32).and_then(|v| usize::try_from(v).ok()) else {
        return false;
    };
    let Some(header_size) = word16(bytes, 54).map(usize::from) else {
        return false;
    };
    let Some(header_count) = word16(bytes, 56).map(usize::from) else {
        return false;
    };
    let shim_file_offset = (0..header_count).find_map(|index| {
        let header = program_headers.checked_add(index.checked_mul(header_size)?)?;
        let kind = bytes
            .get(header..header.checked_add(4)?)
            .and_then(|v| TryInto::<[u8; 4]>::try_into(v).ok())
            .map(u32::from_le_bytes)?;
        let flags = bytes
            .get(header + 4..header.checked_add(8)?)
            .and_then(|v| TryInto::<[u8; 4]>::try_into(v).ok())
            .map(u32::from_le_bytes)?;
        let segment_offset = word64(bytes, header + 8)?;
        let segment_address = word64(bytes, header + 16)?;
        let segment_file_size = word64(bytes, header + 32)?;
        if kind != 1 || flags & 1 == 0 {
            return None;
        }
        if entry < segment_address || entry >= segment_address.checked_add(segment_file_size)? {
            return None;
        }
        let file_offset = segment_offset.checked_add(entry.checked_sub(segment_address)?)?;
        usize::try_from(file_offset).ok()
    });
    let Some(shim_file_offset) = shim_file_offset else {
        return false;
    };
    let Some(shim_file_end) = shim_file_offset.checked_add(expected_shim.len()) else {
        return false;
    };
    bytes.get(shim_file_offset..shim_file_end) == Some(expected_shim)
}

pub(crate) fn main_points_to(
    bytes: &[u8],
    shim_offset: usize,
    target: target::NativeTarget,
) -> bool {
    fn word(bytes: &[u8], offset: usize) -> Option<u32> {
        crate::codec_bytes::u32_at(bytes, offset)
    }
    let cpu_type = if target == target::NativeTarget::macos_arm64() {
        0x0100_000c
    } else if target == target::NativeTarget::macos_x64() {
        0x0100_0007
    } else {
        return false;
    };
    if word(bytes, 0) != Some(0xfeed_facf) || word(bytes, 4) != Some(cpu_type) {
        return false;
    }
    let Some(count) = word(bytes, 16) else {
        return false;
    };
    let Some(commands_end) = word(bytes, 20)
        .and_then(|size| 32usize.checked_add(size as usize))
        .filter(|end| *end <= bytes.len())
    else {
        return false;
    };
    let mut cursor = 32usize;
    let mut entry = None;
    let mut text = None;
    for _ in 0..count {
        let Some(command) = word(bytes, cursor) else {
            return false;
        };
        let Some(size) = word(bytes, cursor + 4).and_then(|size| usize::try_from(size).ok()) else {
            return false;
        };
        let Some(end) = cursor
            .checked_add(size)
            .filter(|end| size >= 8 && size.is_multiple_of(8) && *end <= commands_end)
        else {
            return false;
        };
        if command == 0x8000_0028 {
            if entry.is_some() || size != 24 {
                return false;
            }
            entry = crate::codec_bytes::u64_at(bytes, cursor + 8);
        }
        if command == 0x19 {
            if size < 72 {
                return false;
            }
            let Some(sections) = word(bytes, cursor + 64) else {
                return false;
            };
            if (sections as usize)
                .checked_mul(80)
                .and_then(|size| size.checked_add(72))
                != Some(size)
            {
                return false;
            }
            for section in 0..sections as usize {
                let Some(section) = section
                    .checked_mul(80)
                    .and_then(|delta| cursor.checked_add(72)?.checked_add(delta))
                    .filter(|section| {
                        section
                            .checked_add(80)
                            .is_some_and(|end_section| end_section <= end)
                    })
                else {
                    return false;
                };
                if bytes.get(section..section + 16) == Some(b"__text\0\0\0\0\0\0\0\0\0\0") {
                    if text.is_some() {
                        return false;
                    }
                    text = word(bytes, section + 48).map(u64::from);
                }
            }
        }
        cursor = end;
    }
    cursor == commands_end
        && entry.is_some()
        && entry == text.and_then(|text| text.checked_add(shim_offset as u64))
}

#[cfg(test)]
mod tests {
    fn placed_hosted_code(
        target: target::NativeTarget,
        mode: machine_code::hosted_entry::HostedEntryMode,
        address: u64,
        entry: u64,
        scratch: u64,
        stack_top: u64,
    ) -> Vec<u8> {
        use entry_planning::hosted_entry::plan_hosted_entry;
        use machine_code::hosted_entry::{EntryFixupKind, EntrySymbol};
        use native_encoding::hosted_entry::encode_hosted_entry;
        let code = encode_hosted_entry(plan_hosted_entry(target, mode, &[]).unwrap()).unwrap();
        let mut bytes = code.bytes;
        for fixup in code.fixups {
            let destination = match fixup.destination {
                EntrySymbol::Body => entry,
                EntrySymbol::Scratch => scratch,
                EntrySymbol::StackTop => stack_top,
                _ => panic!("unexpected unit entry address"),
            };
            let origin = address + fixup.offset as u64;
            let field = &mut bytes[fixup.offset..fixup.offset + 4];
            let mut word = u32::from_le_bytes(field.try_into().unwrap());
            match fixup.kind {
                EntryFixupKind::X86Relative32 => {
                    word = i32::try_from(destination as i128 - origin as i128 - 4).unwrap() as u32
                }
                EntryFixupKind::Aarch64Branch26 => {
                    word |= ((destination as i128 - origin as i128) / 4) as u32 & 0x03ff_ffff
                }
                EntryFixupKind::Aarch64Page21 => {
                    let pages = ((destination & !4095) as i128 - (origin & !4095) as i128) / 4096;
                    let value = pages as u32 & 0x1f_ffff;
                    word |= (value & 3) << 29 | (value >> 2) << 5;
                }
                EntryFixupKind::Aarch64PageOffset12 => word |= (destination as u32 & 4095) << 10,
            }
            field.copy_from_slice(&word.to_le_bytes());
        }
        bytes
    }

    #[test]
    fn planned_loader_entries_preserve_all_hosted_target_encodings() {
        use machine_code::hosted_entry::HostedEntryMode;
        for target in [
            target::NativeTarget::linux_x64(),
            target::NativeTarget::linux_arm64(),
            target::NativeTarget::macos_x64(),
            target::NativeTarget::macos_arm64(),
            target::NativeTarget::windows_x64(),
            target::NativeTarget::windows_arm64(),
        ] {
            for (address, entry) in [(0x4000, 0x1000), (0x2000, 0x7800)] {
                let bytes =
                    placed_hosted_code(target, HostedEntryMode::LoaderStack, address, entry, 0, 0);
                assert!(
                    crate::hosted_loader::matches_entry(
                        target,
                        address as usize,
                        entry as usize,
                        &bytes
                    ),
                    "{target:?}"
                );
                assert!(!crate::hosted_loader::matches_entry(
                    target,
                    address as usize,
                    entry as usize + 4,
                    &bytes
                ));
                for index in 0..bytes.len() {
                    let mut modified = bytes.clone();
                    modified[index] ^= 1;
                    assert!(
                        !crate::hosted_loader::matches_entry(
                            target,
                            address as usize,
                            entry as usize,
                            &modified
                        ),
                        "{target:?} changed byte at {index}"
                    );
                }
            }
        }
    }

    #[test]
    fn planned_aarch64_owned_entries_pass_independent_byte_and_address_checks() {
        use machine_code::hosted_entry::HostedEntryMode;
        let partitions = crate::entries::hosted_entry_storage::HostedEntryPartitions {
            saved_continuation_offset: 0,
            stack_offset: 16,
            stack_byte_count: 9 * 1024 * 1024,
            allocation_offset: 16 + 9 * 1024 * 1024,
            end_offset: 16 + 9 * 1024 * 1024,
        };
        for target in [
            target::NativeTarget::linux_arm64(),
            target::NativeTarget::macos_arm64(),
            target::NativeTarget::windows_arm64(),
        ] {
            for address in [0x1000, 0x1ffc] {
                let entry = 0x6000;
                let bss = 0x30000;
                let bytes = placed_hosted_code(
                    target,
                    HostedEntryMode::OwnedStack,
                    address,
                    entry,
                    bss,
                    bss + partitions.allocation_offset,
                );
                let validate = |bytes: &[u8], destination| {
                    crate::entries::hosted_receiver::instructions::validate_aarch64(
                        target,
                        bytes,
                        address,
                        destination,
                        bss,
                        partitions,
                        &[],
                    )
                };
                validate(&bytes, entry).unwrap();
                assert!(validate(&bytes, entry + 4).is_err());
                for bit in 0..bytes.len() * 8 {
                    let mut corrupt = bytes.clone();
                    corrupt[bit / 8] ^= 1 << (bit % 8);
                    assert!(validate(&corrupt, entry).is_err(), "{target:?} bit {bit}");
                }
            }
        }
    }

    use super::{elf_entry_points_to, main_points_to, pe_entry_points_to};
    #[test]
    fn darwin_main_requires_exact_adapter_offset_and_target_header() {
        let mut bytes = vec![0u8; 208];
        for (offset, word) in [
            (0, 0xfeed_facfu32),
            (4, 0x0100_000c),
            (16, 2),
            (20, 176),
            (32, 0x19),
            (36, 152),
            (96, 1),
            (152, 4096),
            (184, 0x8000_0028),
            (188, 24),
        ] {
            bytes[offset..offset + 4].copy_from_slice(&word.to_le_bytes());
        }
        bytes[104..120].copy_from_slice(b"__text\0\0\0\0\0\0\0\0\0\0");
        bytes[192..192 + 8].copy_from_slice(&4160u64.to_le_bytes());
        let arm64 = target::NativeTarget::macos_arm64();
        assert!(main_points_to(&bytes, 64, arm64));
        assert!(!main_points_to(&bytes, 68, arm64));
        assert!(!main_points_to(
            &bytes,
            64,
            target::NativeTarget::macos_x64()
        ));
        assert!(!main_points_to(
            &bytes,
            64,
            target::NativeTarget::linux_x64()
        ));
        let mut intel = bytes.clone();
        intel[4..4 + 4].copy_from_slice(&0x0100_0007u32.to_le_bytes());
        assert!(main_points_to(
            &intel,
            64,
            target::NativeTarget::macos_x64()
        ));
        assert!(!main_points_to(&intel, 64, arm64));
        for offset in [0, 4, 16, 20, 36, 96, 104, 152, 184, 188, 192] {
            let mut hostile = bytes.clone();
            hostile[offset] ^= 1;
            assert!(!main_points_to(&hostile, 64, arm64), "offset {offset}");
        }
        assert!(!main_points_to(&bytes[..207], 64, arm64));
    }
    #[test]
    fn windows_pe_entry_selects_the_exact_adapter_bytes() {
        let shim = vec![0x90; 16];
        for (target, machine) in [
            (target::NativeTarget::windows_x64(), 0x8664u16),
            (target::NativeTarget::windows_arm64(), 0xaa64u16),
        ] {
            let other_target = if target == target::NativeTarget::windows_x64() {
                target::NativeTarget::windows_arm64()
            } else {
                target::NativeTarget::windows_x64()
            };
            let mut bytes = vec![0u8; 0x400];
            bytes[0..2].copy_from_slice(b"MZ");
            bytes[0x3c..0x3c + 4].copy_from_slice(&0x80u32.to_le_bytes());
            bytes[0x80..0x84].copy_from_slice(b"PE\0\0");
            let coff = 0x84;
            bytes[coff..coff + 2].copy_from_slice(&machine.to_le_bytes());
            bytes[coff + 2..coff + 2 + 2].copy_from_slice(&1u16.to_le_bytes());
            bytes[coff + 16..coff + 16 + 2].copy_from_slice(&240u16.to_le_bytes());
            let optional = coff + 20;
            bytes[optional..optional + 2].copy_from_slice(&0x20bu16.to_le_bytes());
            bytes[optional + 16..optional + 16 + 4].copy_from_slice(&0x1020u32.to_le_bytes());
            let header = optional + 240;
            bytes[header..header + 8].copy_from_slice(b".text\0\0\0");
            bytes[header + 12..header + 12 + 4].copy_from_slice(&0x1000u32.to_le_bytes());
            bytes[header + 16..header + 16 + 4].copy_from_slice(&0x200u32.to_le_bytes());
            bytes[header + 20..header + 20 + 4].copy_from_slice(&0x200u32.to_le_bytes());
            bytes[0x220..0x230].copy_from_slice(&shim);
            assert!(pe_entry_points_to(&bytes, target, 0x20, &shim));
            assert!(!pe_entry_points_to(&bytes, other_target, 0x20, &shim));
            assert!(!pe_entry_points_to(
                &bytes,
                target::NativeTarget::linux_arm64(),
                0x20,
                &shim
            ));
            assert!(!pe_entry_points_to(&bytes, target, 0x24, &shim));
            assert!(!pe_entry_points_to(&bytes, target, 0x20, &[0x91; 16]));
            for offset in [
                0,
                0x3c,
                0x80,
                coff,
                coff + 16,
                optional,
                optional + 16,
                header,
                header + 12,
                header + 20,
                0x220,
            ] {
                let mut hostile = bytes.clone();
                hostile[offset] ^= 1;
                assert!(
                    !pe_entry_points_to(&hostile, target, 0x20, &shim),
                    "{target:?} offset {offset:#x}"
                );
            }
            assert!(!pe_entry_points_to(&bytes[..0x22f], target, 0x20, &shim));
        }
    }
    #[test]
    fn linux_elf_entry_selects_the_exact_adapter_bytes() {
        let shim = vec![0x90; 19];
        let text_address = 0x401000u64;
        let mut bytes = vec![0u8; 0x2000];
        bytes[0..4].copy_from_slice(&[0x7f, b'E', b'L', b'F']);
        bytes[4] = 2;
        bytes[5] = 1;
        bytes[16..16 + 2].copy_from_slice(&2u16.to_le_bytes());
        bytes[18..18 + 2].copy_from_slice(&62u16.to_le_bytes());
        bytes[24..32].copy_from_slice(&(text_address + 0x140).to_le_bytes());
        bytes[32..32 + 8].copy_from_slice(&64u64.to_le_bytes());
        bytes[54..54 + 2].copy_from_slice(&56u16.to_le_bytes());
        bytes[56..56 + 2].copy_from_slice(&2u16.to_le_bytes());
        bytes[64..64 + 4].copy_from_slice(&1u32.to_le_bytes());
        bytes[68..68 + 4].copy_from_slice(&5u32.to_le_bytes());
        bytes[72..72 + 8].copy_from_slice(&0u64.to_le_bytes());
        bytes[80..80 + 8].copy_from_slice(&0x400000u64.to_le_bytes());
        bytes[96..96 + 8].copy_from_slice(&0x1200u64.to_le_bytes());
        bytes[120..120 + 4].copy_from_slice(&1u32.to_le_bytes());
        bytes[124..124 + 4].copy_from_slice(&6u32.to_le_bytes());
        bytes[128..128 + 8].copy_from_slice(&0x2000u64.to_le_bytes());
        bytes[136..136 + 8].copy_from_slice(&0x402000u64.to_le_bytes());
        bytes[152..152 + 8].copy_from_slice(&0x100u64.to_le_bytes());
        bytes[0x1140..0x1140 + 19].copy_from_slice(&shim);
        assert!(elf_entry_points_to(&bytes, 62, text_address, 0x140, &shim));
        assert!(!elf_entry_points_to(&bytes, 62, text_address, 0x144, &shim));
        assert!(!elf_entry_points_to(
            &bytes,
            183,
            text_address,
            0x140,
            &shim
        ));
        assert!(!elf_entry_points_to(
            &bytes,
            62,
            text_address,
            0x140,
            &[0x91; 19]
        ));
        for offset in [0, 4, 16, 18, 24, 64, 68, 0x1140] {
            let mut hostile = bytes.clone();
            hostile[offset] ^= 1;
            assert!(
                !elf_entry_points_to(&hostile, 62, text_address, 0x140, &shim),
                "offset {offset:#x}"
            );
        }
        assert!(!elf_entry_points_to(
            &bytes[..0x1140 + 18],
            62,
            text_address,
            0x140,
            &shim
        ));
    }
}
