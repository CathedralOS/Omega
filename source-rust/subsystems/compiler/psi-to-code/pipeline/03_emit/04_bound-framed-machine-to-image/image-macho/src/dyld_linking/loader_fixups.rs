// Replays `LC_DYLD_INFO_ONLY` rebase and bind opcode streams from finished
// Mach-O bytes and checks them against exact `ObjectPlan` pointer obligations.

use diagnostics::Diagnostic;
use native_object::{
    ObjectPlan, RelocationKind, RelocationPlan, SectionKind, SymbolKind, SymbolSection,
};

use crate::dyld_linking::loader_mapping::{region, wide, word};

#[derive(Clone, Copy)]
pub struct MachoRebasePointer {
    pub data_offset: usize,     // 8-byte-aligned offset inside `__DATA`.
    pub preferred_address: u64, // Unslid virtual address expected in `.data` before dyld rebasing.
}

#[derive(Clone, Copy)]
pub struct MachoImportPointer<'inputs> {
    pub data_offset: usize, // 8-byte-aligned GOT slot offset inside `__DATA` (zero-initialized on disk).
    pub install_name: &'inputs [u8], // Expected `LC_LOAD_DYLIB` install name resolved by the bind ordinal.
    pub symbol: &'inputs [u8],       // Expected NUL-terminated dyld bind symbol bytes.
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ImportLocatorSlot {
    Empty,
    Unique(usize),
    Multiple,
}

fn build_normalized_import_index(
    imports: &[native_object::NormalizedImportPlan],
) -> Vec<ImportLocatorSlot> {
    let mut max_slot = 0usize;
    for import in imports {
        let slot = import.symbol.arena_index() as usize;
        if slot >= max_slot {
            max_slot = slot + 1;
        }
    }
    let mut index = vec![ImportLocatorSlot::Empty; max_slot];
    for (ordinal, import) in imports.iter().enumerate() {
        let slot = import.symbol.arena_index() as usize;
        index[slot] = match index[slot] {
            ImportLocatorSlot::Empty => ImportLocatorSlot::Unique(ordinal),
            ImportLocatorSlot::Unique(_) | ImportLocatorSlot::Multiple => {
                ImportLocatorSlot::Multiple
            }
        };
    }
    index
}

fn find_unique_normalized_import<'a>(
    imports: &'a [native_object::NormalizedImportPlan],
    index: &[ImportLocatorSlot],
    handle: native_object::ObjectSymbolHandle,
) -> Option<&'a native_object::NormalizedImportPlan> {
    match index
        .get(handle.arena_index() as usize)
        .copied()
        .unwrap_or(ImportLocatorSlot::Empty)
    {
        ImportLocatorSlot::Empty => None,
        ImportLocatorSlot::Unique(ordinal) => {
            let candidate = &imports[ordinal];
            (candidate.symbol == handle).then_some(candidate)
        }
        ImportLocatorSlot::Multiple => {
            let mut matches = imports.iter().filter(|import| import.symbol == handle);
            let found = matches.next()?;
            matches.next().is_none().then_some(found)
        }
    }
}

pub fn validate_macho_object_fixups(
    object: &ObjectPlan,
    relocations: &RelocationPlan,
    object_text_bytes: usize,
    object_data_bytes: usize,
    output: &image::EmittedImageOutput,
) -> Result<(), Diagnostic> {
    let isa = crate::isa::macho_isa_for(object.target)?;
    if relocations.target != object.target {
        return Err(invalid());
    }
    if relocations.record_count() == 0 {
        if object_data_bytes != output.final_data_bytes.len() {
            return Err(invalid());
        }
        return validate_macho_loader_fixups_for_segment(
            &output.bytes,
            &output.final_data_bytes,
            &[],
            &[],
            2,
        );
    }
    let layout = output.final_image_layout;
    let mut import_ordinals: Vec<usize> = Vec::new();
    let mut any_referenced_import = false;
    for (_, relocation) in relocations.records() {
        let handle = relocation.symbol_handle;
        if object.layout.symbols.is_valid(handle)
            && object.layout.symbols.get(handle).kind == SymbolKind::Import
        {
            let slot = handle.arena_index() as usize;
            if import_ordinals.len() <= slot {
                import_ordinals.resize(slot + 1, usize::MAX);
            }
            import_ordinals[slot] = usize::MAX - 1;
            any_referenced_import = true;
        }
    }
    let mut referenced_import_handles = Vec::new();
    if any_referenced_import {
        for (handle, symbol) in object.layout.symbols.iter() {
            if symbol.kind == SymbolKind::Import {
                let slot = handle.arena_index() as usize;
                if slot < import_ordinals.len() && import_ordinals[slot] == usize::MAX - 1 {
                    let ordinal = referenced_import_handles.len();
                    referenced_import_handles.push(handle);
                    import_ordinals[slot] = ordinal;
                }
            }
        }
    }
    let mut rebases = Vec::new();
    for (_, relocation) in relocations.records() {
        if relocation.kind != RelocationKind::Absolute64 {
            continue;
        }
        if relocation.section != SectionKind::Data
            || relocation.byte_width != 8
            || relocation
                .offset
                .checked_add(8)
                .is_none_or(|end| end > object_data_bytes)
            || !object.layout.symbols.is_valid(relocation.symbol_handle)
        {
            return Err(invalid());
        }
        let symbol = object.layout.symbols.get(relocation.symbol_handle);
        let (base, offset) = if symbol.kind == SymbolKind::Import {
            let ordinal = import_ordinals
                .get(relocation.symbol_handle.arena_index() as usize)
                .copied()
                .filter(|&ord| ord < referenced_import_handles.len())
                .ok_or_else(invalid)?;
            let offset = ordinal
                .checked_mul(isa.import_thunk_size())
                .and_then(|offset| object_text_bytes.checked_add(offset))
                .ok_or_else(invalid)?;
            (layout.text_address, offset)
        } else {
            let base = match symbol.section {
                SymbolSection::Section(SectionKind::Text) => layout.text_address,
                SymbolSection::Section(SectionKind::Data) => layout.data_address,
                SymbolSection::Section(SectionKind::Bss) => layout.bss_address,
                SymbolSection::None => return Err(invalid()),
            };
            (base, symbol.offset)
        };
        let preferred_address = base
            .checked_add(offset as u64)
            .and_then(|address| address.checked_add_signed(relocation.addend))
            .ok_or_else(invalid)?;
        rebases.push(MachoRebasePointer {
            data_offset: relocation.offset,
            preferred_address,
        });
    }
    if !rebases.is_sorted_by_key(|pointer| pointer.data_offset) {
        rebases.sort_unstable_by_key(|pointer| pointer.data_offset);
    }
    if referenced_import_handles.is_empty() {
        if object_data_bytes != output.final_data_bytes.len() {
            return Err(invalid());
        }
        return validate_macho_loader_fixups_for_segment(
            &output.bytes,
            &output.final_data_bytes,
            &rebases,
            &[],
            2,
        );
    }
    let normalized_imports = &object.layout.normalized_imports;
    let locator_index = build_normalized_import_index(normalized_imports);
    let mut imported_locations = Vec::with_capacity(referenced_import_handles.len());
    let mut data_end = object_data_bytes;
    for handle in referenced_import_handles {
        let import = find_unique_normalized_import(normalized_imports, &locator_index, handle)
            .ok_or_else(invalid)?;
        if import.locator.target().native_target() != isa.native_target()
            || import.locator.target().macho_platform().is_none()
        {
            return Err(invalid());
        }
        let (install_name, bind_symbol) = match &import.locator {
            target::NormalizedImportLocator::Foreign(locator) => {
                let target::ForeignLocatorCandidate::MachODylibSymbol {
                    install_name,
                    symbol,
                } = locator.locator()
                else {
                    return Err(invalid());
                };
                (
                    std::borrow::Cow::Borrowed(install_name.as_slice()),
                    std::borrow::Cow::Borrowed(symbol.as_slice()),
                )
            }
            target::NormalizedImportLocator::Component(component) => (
                std::borrow::Cow::Owned(
                    format!("@loader_path/{}", component.image_filename()).into_bytes(),
                ),
                std::borrow::Cow::Owned(component.export_symbol().into_bytes()),
            ),
        };
        let data_offset = data_end.checked_add(7).ok_or_else(invalid)? & !7;
        data_end = data_offset.checked_add(8).ok_or_else(invalid)?;
        imported_locations.push((data_offset, install_name, bind_symbol));
    }
    if data_end != output.final_data_bytes.len() {
        return Err(invalid());
    }
    let imports: Vec<_> = imported_locations
        .iter()
        .map(|(data_offset, install_name, symbol)| MachoImportPointer {
            data_offset: *data_offset,
            install_name: install_name.as_ref(),
            symbol: symbol.as_ref(),
        })
        .collect();
    validate_macho_loader_fixups_for_segment(
        &output.bytes,
        &output.final_data_bytes,
        &rebases,
        &imports,
        2,
    )
}

fn invalid() -> Diagnostic {
    Diagnostic::error("Mach-O loader fixups differ from the exact object pointer obligations")
        .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed)
}

struct Stream<'image> {
    remaining: &'image [u8],
}

impl<'image> Stream<'image> {
    fn byte(&mut self) -> Result<u8, Diagnostic> {
        let (byte, remaining) = self.remaining.split_first().ok_or_else(invalid)?;
        self.remaining = remaining;
        Ok(*byte)
    }

    fn require(&mut self, expected: u8) -> Result<(), Diagnostic> {
        if self.byte()? != expected {
            return Err(invalid());
        }
        Ok(())
    }

    fn unsigned(&mut self) -> Result<usize, Diagnostic> {
        let mut value = 0u64;
        for shift in (0..64).step_by(7) {
            let byte = self.byte()?;
            let payload = u64::from(byte & 0x7f);
            if payload > (u64::MAX >> shift) {
                return Err(invalid());
            }
            value |= payload << shift;
            if byte & 0x80 == 0 {
                // Reject overlong ULEB128 encodings (trailing zero payload byte after a continuation).
                if shift != 0 && payload == 0 {
                    return Err(invalid());
                }
                return usize::try_from(value).map_err(|_| invalid());
            }
        }
        Err(invalid())
    }

    fn terminated_bytes(&mut self) -> Result<&'image [u8], Diagnostic> {
        let length = self
            .remaining
            .iter()
            .position(|byte| *byte == 0)
            .ok_or_else(invalid)?;
        let value = &self.remaining[..length];
        self.remaining = &self.remaining[length + 1..];
        Ok(value)
    }

    fn finish(mut self, has_operations: bool) -> Result<(), Diagnostic> {
        if has_operations {
            self.require(0)?;
            if self.remaining.len() >= 8 || self.remaining.iter().any(|byte| *byte != 0) {
                return Err(invalid());
            }
            return Ok(());
        }
        if !self.remaining.is_empty() {
            return Err(invalid());
        }
        Ok(())
    }
}

pub(crate) fn validate_macho_loader_fixups_for_segment(
    bytes: &[u8],
    final_data: &[u8],
    rebases: &[MachoRebasePointer],
    imports: &[MachoImportPointer<'_>],
    expected_data_segment: u8,
) -> Result<(), Diagnostic> {
    if expected_data_segment > 0xf {
        return Err(invalid());
    }

    let commands = region(bytes, 32, word(bytes, 20)? as usize)?;
    let mut cursor = 0usize;
    let mut segment_count = 0usize;
    let mut data_segment = None;
    let mut linkedit = None;
    let mut signature = None;
    let mut dyld_info = None;
    let mut dylibs: Vec<&[u8]> = Vec::new();
    for _ in 0..word(bytes, 16)? {
        let command_size = word(commands, cursor.checked_add(4).ok_or_else(invalid)?)? as usize;
        if command_size < 8 || !command_size.is_multiple_of(8) {
            return Err(invalid());
        }
        let command = region(commands, cursor, command_size)?;
        match word(command, 0)? {
            0x19 => {
                let name = region(command, 8, 16)?;
                if name == b"__DATA\0\0\0\0\0\0\0\0\0\0"
                    && data_segment.replace(segment_count).is_some()
                {
                    return Err(invalid());
                }
                if name == b"__LINKEDIT\0\0\0\0\0\0"
                    && linkedit
                        .replace((wide(command, 40)?, wide(command, 48)?))
                        .is_some()
                {
                    return Err(invalid());
                }
                segment_count += 1;
            }
            0xc => {
                if command_size < 32 || word(command, 8)? != 24 {
                    return Err(invalid());
                }
                let mut path = Stream {
                    remaining: region(command, 24, command_size - 24)?,
                };
                dylibs.push(path.terminated_bytes()?);
            }
            0x8000_0022 => {
                if command_size != 48 || dyld_info.replace(command).is_some() {
                    return Err(invalid());
                }
            }
            0x1d => {
                if command_size != 16 || signature.is_some() {
                    return Err(invalid());
                }
                signature = Some(word(command, 8)? as usize);
            }
            0x2 | 0xb | 0xd | 0xe | 0x1b | 0x32 | 0x8000_0028 | 0x8000_0033 => {}
            _ => return Err(invalid()),
        }
        cursor = cursor.checked_add(command_size).ok_or_else(invalid)?;
    }
    if cursor != commands.len() {
        return Err(invalid());
    }
    let Some(info) = dyld_info else {
        return if rebases.is_empty() && imports.is_empty() {
            Ok(())
        } else {
            Err(invalid())
        };
    };
    if info[24..].iter().any(|byte| *byte != 0)
        || data_segment != Some(usize::from(expected_data_segment))
    {
        return Err(invalid());
    }
    let (linkedit_offset, linkedit_size) = linkedit.ok_or_else(invalid)?;
    let linkedit_end = linkedit_offset
        .checked_add(linkedit_size)
        .ok_or_else(invalid)?;
    let rebase_offset = word(info, 8)? as usize;
    let rebase_size = word(info, 12)? as usize;
    let bind_offset = word(info, 16)? as usize;
    let bind_size = word(info, 20)? as usize;
    let fixup_end = bind_offset.checked_add(bind_size).ok_or_else(invalid)?;
    let rebase_end = rebase_offset.checked_add(rebase_size).ok_or_else(invalid)?;
    if rebase_offset as u64 != linkedit_offset
        || rebase_end > bind_offset
        || bind_offset - rebase_end >= 8
        || !bind_offset.is_multiple_of(8)
        || region(bytes, rebase_end, bind_offset - rebase_end)?
            .iter()
            .any(|byte| *byte != 0)
        || fixup_end > signature.ok_or_else(invalid)?
        || fixup_end as u64 > linkedit_end
    {
        return Err(invalid());
    }
    let mut rebase_stream = Stream {
        remaining: region(bytes, rebase_offset, rebase_size)?,
    };
    if !rebases.is_empty() {
        rebase_stream.require(0x11)?; // SET_TYPE POINTER.
    }
    let mut previous_end = 0usize;
    for pointer in rebases {
        validate_slot(final_data, pointer.data_offset, previous_end)?;
        rebase_stream.require(0x20 | expected_data_segment)?; // :MachoSegmentIndex
        if rebase_stream.unsigned()? != pointer.data_offset
            || wide(final_data, pointer.data_offset)? != pointer.preferred_address
        {
            return Err(invalid());
        }
        rebase_stream.require(0x51)?; // DO_REBASE once, eight-byte pointer.
        previous_end = pointer.data_offset + 8;
    }
    rebase_stream.finish(!rebases.is_empty())?;

    let mut bind_stream = Stream {
        remaining: region(bytes, bind_offset, bind_size)?,
    };
    for pointer in imports {
        validate_slot(final_data, pointer.data_offset, previous_end)?;
        let opcode_byte = bind_stream.byte()?;
        let dylib_ordinal = match opcode_byte & 0xf0 {
            0x10 => {
                let immediate = usize::from(opcode_byte & 0x0f);
                if immediate == 0 {
                    return Err(invalid());
                }
                immediate
            }
            0x20 => {
                if (opcode_byte & 0x0f) != 0 {
                    return Err(invalid());
                }
                let decoded = bind_stream.unsigned()?;
                if decoded <= 0x0f {
                    return Err(invalid());
                }
                decoded
            }
            _ => return Err(invalid()),
        };
        let dylib_index = dylib_ordinal.checked_sub(1).ok_or_else(invalid)?;
        let install_name = dylibs.get(dylib_index).copied().ok_or_else(invalid)?;
        bind_stream.require(0x40)?; // SET_SYMBOL, no weak/special flags.
        if install_name != pointer.install_name
            || bind_stream.terminated_bytes()? != pointer.symbol
            || pointer.symbol.is_empty()
            || wide(final_data, pointer.data_offset)? != 0
        {
            return Err(invalid());
        }
        bind_stream.require(0x51)?; // SET_TYPE POINTER.
        bind_stream.require(0x70 | expected_data_segment)?; // Exact __DATA index.
        if bind_stream.unsigned()? != pointer.data_offset {
            return Err(invalid());
        }
        bind_stream.require(0x90)?; // DO_BIND once, eight-byte pointer.
        previous_end = pointer.data_offset + 8;
    }
    bind_stream.finish(!imports.is_empty())
}

fn validate_slot(bytes: &[u8], offset: usize, previous_end: usize) -> Result<(), Diagnostic> {
    if offset < previous_end || !offset.is_multiple_of(8) {
        return Err(invalid());
    }
    region(bytes, offset, 8)?;
    Ok(())
}

#[cfg(test)]
mod tests;
