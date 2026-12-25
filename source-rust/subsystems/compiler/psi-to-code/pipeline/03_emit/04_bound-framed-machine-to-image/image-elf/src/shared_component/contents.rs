// Low-level `ET_DYN` ELF64 layout, PIC PLT stub emission, `R_*_RELATIVE` data relocation encoding, and container header validation for `shared_component`.

use diagnostics::Diagnostic;
use image::{
    FinalImage, FinalImageLayout, FinalImageSection, FinalImageSymbol, FinalImageSymbolHandle,
    SharedLibraryExport, final_image_symbol_address, validate_shared_library_exports,
};
use native_object::{RelocationKind, SymbolKind};
use target::{Architecture, NativeTarget};

use super::ElfComponentExport;
use crate::image_elf::bytes::name_at;
use crate::image_elf::constants::elf_page_size;
use crate::image_elf::dynamic_tables::{
    ElfDynamicSymbol, build_sysv_hash, derive_shared_import_contents,
};
use crate::image_elf::imports::canonical_referenced_imports;

const HEADER: usize = 64 + 5 * 56;
const SECTION_COUNT: usize = 14;

#[derive(Clone, Copy, Default)]
struct Section {
    name: u32,
    kind: u32,
    flags: u64,
    address: u64,
    offset: u64,
    size: u64,
    link: u32,
    information: u32,
    alignment: u64,
    entry_size: u64,
}

pub(super) fn emit(
    image: &FinalImage,
    exports: &[ElfComponentExport],
) -> Result<(Vec<u8>, Vec<u8>), Diagnostic> {
    if exports.is_empty() {
        return Err(invalid("shared component has no selected exports"));
    }
    let mut entries = Vec::with_capacity(exports.len());
    let check_duplicates = exports.len() > 1;
    let mut names: Vec<&[u8]> = if check_duplicates {
        Vec::with_capacity(exports.len())
    } else {
        Vec::new()
    };
    let mut commitments: Vec<&[u8; 32]> = if check_duplicates {
        Vec::with_capacity(exports.len())
    } else {
        Vec::new()
    };
    for export in exports {
        if export.name.is_empty()
            || export.name.contains(&0)
            || export.slot_commitment == [0; 32]
            || !image.symbol_table.symbols.is_valid(export.symbol)
        {
            return Err(invalid(
                "shared component has absent, duplicate or invalid export custody",
            ));
        }
        let symbol = image.symbol_table.symbols.get(export.symbol);
        if symbol.kind != SymbolKind::Function
            || symbol.section != FinalImageSection::Text
            || symbol.size == 0
            || symbol
                .offset
                .checked_add(symbol.size)
                .is_none_or(|end| end > image.memory.text.len())
        {
            return Err(invalid(
                "component export is not a complete emitted text function",
            ));
        }
        if check_duplicates {
            names.push(export.name.as_slice());
            commitments.push(&export.slot_commitment);
        }
        entries.push((export.symbol, export.name.as_slice()));
    }
    if check_duplicates {
        if !names.is_sorted() {
            names.sort_unstable();
        }
        if !commitments.is_sorted() {
            commitments.sort_unstable();
        }
        if names.windows(2).any(|pair| pair[0] == pair[1])
            || commitments.windows(2).any(|pair| pair[0] == pair[1])
        {
            return Err(invalid(
                "shared component has absent, duplicate or invalid export custody",
            ));
        }
    }
    emit_shared_entries(image, None, &entries)
}

pub(super) fn emit_foreign(
    image: &FinalImage,
    soname: &[u8],
    exports: &[SharedLibraryExport],
) -> Result<(Vec<u8>, Vec<u8>), Diagnostic> {
    if soname.is_empty() || soname.contains(&0) {
        return Err(invalid(
            "foreign shared library name must be non-empty and NUL-free",
        ));
    }
    validate_shared_library_exports(image, exports, false).map_err(invalid)?;
    let entries: Vec<(FinalImageSymbolHandle, &[u8])> = exports
        .iter()
        .map(|export| (export.symbol, export.name.as_slice()))
        .collect();
    emit_shared_entries(image, Some(soname), &entries)
}

struct DataRelativeReloc {
    data_offset: usize,
    symbol_handle: FinalImageSymbolHandle,
    addend: i64,
}

fn emit_shared_entries(
    image: &FinalImage,
    soname: Option<&[u8]>,
    exports: &[(FinalImageSymbolHandle, &[u8])],
) -> Result<(Vec<u8>, Vec<u8>), Diagnostic> {
    let machine = if image.target == NativeTarget::linux_x64() {
        62
    } else if image.target == NativeTarget::linux_arm64() {
        183
    } else {
        return Err(invalid(
            "shared components require an exact Linux x86-64 or AArch64 target",
        ));
    };
    let mut data_relatives = Vec::new();
    for (_, row) in image.relocation_table.relocations.iter() {
        if row.kind != RelocationKind::Absolute64 {
            continue;
        }
        if row.section != FinalImageSection::Data
            || row.byte_width != 8
            || !row.offset.is_multiple_of(8)
            || row
                .offset
                .checked_add(8)
                .is_none_or(|end| end > image.memory.data.len())
            || !image.symbol_table.symbols.is_valid(row.symbol_handle)
        {
            return Err(invalid(
                "component absolute pointers require 8-byte aligned initialized-data relative relocation custody",
            ));
        }
        let target_sym = image.symbol_table.symbols.get(row.symbol_handle);
        if matches!(target_sym.kind, SymbolKind::Import)
            || matches!(target_sym.section, FinalImageSection::None)
        {
            return Err(invalid(
                "component relative relocation must target an internal image symbol",
            ));
        }
        data_relatives.push(DataRelativeReloc {
            data_offset: row.offset,
            symbol_handle: row.symbol_handle,
            addend: row.addend,
        });
    }
    if data_relatives.len() > 1 {
        if !data_relatives.is_sorted_by_key(|reloc| reloc.data_offset) {
            data_relatives.sort_unstable_by_key(|reloc| reloc.data_offset);
        }
        if data_relatives
            .windows(2)
            .any(|pair| pair[0].data_offset.saturating_add(8) > pair[1].data_offset)
        {
            return Err(invalid(
                "component relative relocations overlap or duplicate a data slot",
            ));
        }
    }
    if !image.memory.bss_alignment.is_power_of_two() {
        return Err(invalid("component BSS alignment is invalid"));
    }
    let imports = canonical_referenced_imports(image)?;
    let mut tables = derive_shared_import_contents(&imports)?;
    let soname_offset = if let Some(name) = soname {
        let offset = u32::try_from(tables.dynstr.len())
            .map_err(|_| invalid("component symbol strings overflow"))?;
        tables.dynstr.extend_from_slice(name);
        tables.dynstr.push(0);
        Some(offset)
    } else {
        None
    };
    let mut exported_symbols = Vec::with_capacity(exports.len());
    for &(symbol_handle, export_name) in exports {
        let name = u32::try_from(tables.dynstr.len())
            .map_err(|_| invalid("component symbol strings overflow"))?;
        tables.dynstr.extend_from_slice(export_name);
        tables.dynstr.push(0);
        let symbol = image.symbol_table.symbols.get(symbol_handle);
        let (info, section_index) = match (symbol.kind, symbol.section) {
            (SymbolKind::Function, FinalImageSection::Text) => (0x12u8, 1u16),
            (SymbolKind::Object, FinalImageSection::Data) => (0x11u8, 2u16),
            _ => {
                return Err(invalid(
                    "shared export is not a complete text function or initialized data object",
                ));
            }
        };
        exported_symbols.push(tables.dynsym.len());
        tables.dynsym.push(ElfDynamicSymbol {
            name,
            info,
            // `STV_PROTECTED = 3` so internal references bind locally instead of allowing interposition.
            other: 3,
            section_index,
            value: symbol.offset as u64,
            size: symbol.size as u64,
        });
        tables.versym.push(1);
    }
    let names = tables
        .dynsym
        .iter()
        .skip(1)
        .map(|symbol| name_at(&tables.dynstr, symbol.name, "dynamic symbol string"))
        .collect::<Result<Vec<_>, _>>()?;
    tables.sysv_hash = build_sysv_hash(&names)?;
    let mut sections = [Section::default(); SECTION_COUNT];
    let mut output = vec![0; HEADER];
    let dynstr = append(&mut output, 1, &tables.dynstr)?;
    set_section(&mut sections, 4, 3, 2, dynstr, tables.dynstr.len(), 1);
    let dynsym_size = tables
        .dynsym
        .len()
        .checked_mul(24)
        .ok_or_else(|| invalid("symbol table overflow"))?;
    let dynsym = append_zeros(&mut output, 8, dynsym_size)?;
    set_section(&mut sections, 5, 11, 2, dynsym, dynsym_size, 8);
    sections[5].link = 4;
    sections[5].information = 1;
    sections[5].entry_size = 24;
    let hash_offset = align(output.len(), 8)?;
    let hash_word_count = 2usize
        .saturating_add(tables.sysv_hash.buckets.len())
        .saturating_add(tables.sysv_hash.chains.len());
    output.reserve(
        hash_offset
            .saturating_sub(output.len())
            .saturating_add(hash_word_count.saturating_mul(4)),
    );
    output.resize(hash_offset, 0);
    for value in [tables.sysv_hash.bucket_count, tables.sysv_hash.chain_count]
        .into_iter()
        .chain(tables.sysv_hash.buckets.iter().copied())
        .chain(tables.sysv_hash.chains.iter().copied())
    {
        output.extend_from_slice(&value.to_le_bytes());
    }
    let hash_len = output.len() - hash_offset;
    set_section(&mut sections, 6, 5, 2, hash_offset, hash_len, 8);
    sections[6].link = 5;
    sections[6].entry_size = 4;
    let version_offset = align(output.len(), 2)?;
    output.reserve(
        version_offset
            .saturating_sub(output.len())
            .saturating_add(tables.versym.len().saturating_mul(2)),
    );
    output.resize(version_offset, 0);
    for value in &tables.versym {
        output.extend_from_slice(&value.to_le_bytes());
    }
    let version_len = output.len() - version_offset;
    macro_rules! sec {
        ($a:expr => $b:expr => $c:expr => $d:expr => $e:expr => $f:expr => $g:expr) => {
            set_section($a, $b, $c, $d, $e, $f, $g)
        };
    }

    sec!(&mut sections => 7 => 0x6fff_ffff => 2 => version_offset => version_len => 2);
    sections[7].link = 5;
    sections[7].entry_size = 2;
    let need_offset = align(output.len(), 8)?;
    output.resize(need_offset, 0);
    for need in &tables.verneed {
        output.extend_from_slice(&need.version.to_le_bytes());
        output.extend_from_slice(&need.count.to_le_bytes());
        output.extend_from_slice(&need.file.to_le_bytes());
        output.extend_from_slice(&need.auxiliary_offset.to_le_bytes());
        output.extend_from_slice(&need.next_offset.to_le_bytes());
        for auxiliary in &need.auxiliaries {
            output.extend_from_slice(&auxiliary.hash.to_le_bytes());
            output.extend_from_slice(&auxiliary.flags.to_le_bytes());
            output.extend_from_slice(&auxiliary.other.to_le_bytes());
            output.extend_from_slice(&auxiliary.name.to_le_bytes());
            output.extend_from_slice(&auxiliary.next_offset.to_le_bytes());
        }
    }
    let need_len = output.len() - need_offset;
    sec!(&mut sections => 8 => 0x6fff_fffe => 2 => need_offset => need_len => 8);
    sections[8].link = 4;
    sections[8].information = tables.verneed.len() as u32;
    let relocation_size = imports
        .len()
        .checked_mul(24)
        .ok_or_else(|| invalid("component relocation table overflow"))?;
    let relocation_offset = append_zeros(&mut output, 8, relocation_size)?;
    sec!(&mut sections => 9 => 4 => 2 => relocation_offset => relocation_size => 8);
    sections[9].link = 5;
    sections[9].information = 10;
    sections[9].entry_size = 24;
    let rela_dyn_size = data_relatives
        .len()
        .checked_mul(24)
        .ok_or_else(|| invalid("component data relocation table overflow"))?;
    let rela_dyn_offset = append_zeros(&mut output, 8, rela_dyn_size)?;
    sec!(&mut sections => 12 => 4 => 2 => rela_dyn_offset => rela_dyn_size => 8);
    sections[12].link = 5;
    sections[12].entry_size = 24;
    let read_only_end = output.len();
    let page = elf_page_size(image.target.architecture) as usize;
    let text_offset = align(output.len(), page)?;
    let procedure_offset = align(image.memory.text.len(), 16)?;
    let text_size = procedure_offset
        .checked_add(
            imports
                .len()
                .checked_mul(16)
                .ok_or_else(|| invalid("component linkage size overflow"))?,
        )
        .ok_or_else(|| invalid("component text size overflow"))?;
    let data_offset = align(
        text_offset
            .checked_add(text_size)
            .ok_or_else(|| invalid("component load extent overflow"))?,
        page,
    )?;
    let got_offset = align(
        data_offset
            .checked_add(image.memory.data.len())
            .ok_or_else(|| invalid("component data extent overflow"))?,
        8,
    )?;
    // :GotPltHeaderLayout
    let got_size = imports
        .len()
        .checked_add(3)
        .and_then(|count| count.checked_mul(8))
        .ok_or_else(|| invalid("component GOT size overflow"))?;
    let dynamic_offset = got_offset
        .checked_add(got_size)
        .ok_or_else(|| invalid("component dynamic extent overflow"))?;
    let mut dynamic = Vec::with_capacity(tables.needed.len() + 19);
    dynamic.extend(
        tables
            .needed
            .iter()
            .map(|offset| (1u64, u64::from(*offset))),
    );
    if let Some(soname_offset) = soname_offset {
        dynamic.push((14, u64::from(soname_offset)));
    }
    dynamic.extend([
        (4, hash_offset as u64),
        (5, dynstr as u64),
        (6, dynsym as u64),
        (10, tables.dynstr.len() as u64),
        (11, 24),
        (3, got_offset as u64),
        (30, 8),          // DT_FLAGS = DF_BIND_NOW
        (0x6fff_fffb, 1), // DT_FLAGS_1 = DF_1_NOW
    ]);
    if !data_relatives.is_empty() {
        dynamic.extend([
            (7, rela_dyn_offset as u64),
            (8, rela_dyn_size as u64),
            (9, 24),
        ]);
    }
    if !imports.is_empty() {
        dynamic.extend([
            (23, relocation_offset as u64),
            (2, relocation_size as u64),
            (20, 7),
        ]);
    }
    // The loader indexes its version records when DT_VERSYM is present.
    // Unversioned component imports have no records to index.
    if !tables.verneed.is_empty() {
        dynamic.extend([
            (0x6fff_fff0, version_offset as u64),
            (0x6fff_fffe, need_offset as u64),
            (0x6fff_ffff, tables.verneed.len() as u64),
        ]);
    }
    dynamic.push((0, 0));
    let dynamic_size = dynamic
        .len()
        .checked_mul(16)
        .ok_or_else(|| invalid("component dynamic table overflow"))?;
    let initialized_end = dynamic_offset
        .checked_add(dynamic_size)
        .ok_or_else(|| invalid("component initialized extent overflow"))?;
    let bss_offset = align(initialized_end, image.memory.bss_alignment)?;
    let memory_end = bss_offset
        .checked_add(image.memory.bss_size)
        .ok_or_else(|| invalid("component BSS extent overflow"))?;
    let layout = FinalImageLayout {
        text_address: text_offset as u64,
        data_address: data_offset as u64,
        bss_address: bss_offset as u64,
    };
    let mut relocated = image.clone();
    relocated.memory.text.resize(text_size, 0);
    let mut import_remap: Vec<Option<(FinalImageSymbolHandle, FinalImageSymbolHandle)>> =
        if imports.is_empty() {
            Vec::new()
        } else {
            vec![None; relocated.symbol_table.symbols.len()]
        };
    for (index, import) in imports.iter().enumerate() {
        let procedure = procedure_offset + index * 16;
        let got = got_offset + (index + 3) * 8;
        emit_procedure(
            &mut relocated.memory.text[procedure..procedure + 16],
            image.target.architecture,
            text_offset + procedure,
            got,
        )?;
        let symbol = relocated.symbol_table.symbols.insert(FinalImageSymbol {
            name: format!("__omega_component_import_{index}").into(),
            section: FinalImageSection::Text,
            offset: procedure,
            size: 16,
            kind: SymbolKind::Function,
        });
        let slot = import.symbol_handle.arena_index() as usize;
        if slot >= import_remap.len() {
            import_remap.resize(slot + 1, None);
        }
        import_remap[slot] = Some((import.symbol_handle, symbol));
    }
    if !import_remap.is_empty() {
        let updates: Vec<_> = relocated
            .relocation_table
            .relocations
            .iter()
            .filter_map(|(handle, row)| {
                let (expected, replacement) =
                    (*import_remap.get(row.symbol_handle.arena_index() as usize)?)?;
                (expected == row.symbol_handle).then_some((handle, replacement))
            })
            .collect();
        for (handle, replacement) in updates {
            relocated
                .relocation_table
                .relocations
                .get_mut(handle)
                .symbol_handle = replacement;
        }
    }
    image::apply_relocations(&mut relocated, &layout, "shared ELF component")?;
    // @Volatile: `SHARED_SECTION_NAME_OFFSETS` below indexes directly into this NUL-delimited byte string.
    const SHARED_SECTION_NAMES: &[u8] = b"\0.text\0.data\0.bss\0.dynstr\0.dynsym\0.hash\0.gnu.version\0.gnu.version_r\0.rela.plt\0.got.plt\0.dynamic\0.rela.dyn\0.shstrtab\0";
    let predicted_shstrtab_end = initialized_end
        .checked_add(SHARED_SECTION_NAMES.len())
        .ok_or_else(|| invalid("component section names extent overflow"))?;
    let predicted_section_offset = align(predicted_shstrtab_end, 8)?;
    let predicted_total_bytes = predicted_section_offset
        .checked_add(SECTION_COUNT * 64)
        .ok_or_else(|| invalid("component section table extent overflow"))?;
    if predicted_total_bytes > output.capacity() {
        output.reserve_exact(predicted_total_bytes - output.len());
    }
    output.resize(initialized_end, 0);
    put64(&mut output, got_offset, dynamic_offset as u64);
    output[text_offset..text_offset + text_size].copy_from_slice(&relocated.memory.text);
    output[data_offset..data_offset + relocated.memory.data.len()]
        .copy_from_slice(&relocated.memory.data);
    for symbol in &mut tables.dynsym {
        if symbol.section_index == 1 {
            symbol.value = symbol
                .value
                .checked_add(text_offset as u64)
                .ok_or_else(|| invalid("component export address overflow"))?;
        } else if symbol.section_index == 2 {
            symbol.value = symbol
                .value
                .checked_add(data_offset as u64)
                .ok_or_else(|| invalid("component data export address overflow"))?;
        }
    }
    let relative_kind = match image.target.architecture {
        Architecture::X86_64 => 8u64,
        Architecture::Aarch64 => 1027u64,
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => {
            return Err(invalid("ELF shared components require x86-64 or AArch64"));
        }
    };
    for (index, reloc) in data_relatives.iter().enumerate() {
        let entry_offset = rela_dyn_offset + index * 24;
        let target_address =
            final_image_symbol_address(&relocated, reloc.symbol_handle, &layout)
                .ok_or_else(|| invalid("component relative relocation target symbol missing"))?;
        let addend = target_address
            .checked_add_signed(reloc.addend)
            .ok_or_else(|| invalid("component relative relocation addend overflows"))?;
        put64(
            &mut output,
            entry_offset,
            (data_offset + reloc.data_offset) as u64,
        );
        put64(&mut output, entry_offset + 8, relative_kind);
        put64(&mut output, entry_offset + 16, addend);
    }
    for (index, symbol) in tables.dynsym.iter().enumerate() {
        let offset = dynsym + index * 24;
        put32(&mut output, offset, symbol.name);
        output[offset + 4] = symbol.info;
        output[offset + 5] = symbol.other;
        put16(&mut output, offset + 6, symbol.section_index);
        put64(&mut output, offset + 8, symbol.value);
        put64(&mut output, offset + 16, symbol.size);
    }
    let jump_slot_kind = match image.target.architecture {
        Architecture::X86_64 => 7u64,
        Architecture::Aarch64 => 1026u64,
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => {
            return Err(invalid("ELF shared components require x86-64 or AArch64"));
        }
    };
    for (index, binding) in tables.bindings.iter().enumerate() {
        let offset = relocation_offset + index * 24;
        put64(
            &mut output,
            offset,
            (got_offset + (binding.request_index + 3) * 8) as u64,
        );
        put64(
            &mut output,
            offset + 8,
            (u64::from(binding.dynamic_symbol_index) << 32) | jump_slot_kind,
        );
        put64(&mut output, offset + 16, 0);
    }
    for (index, (tag, value)) in dynamic.iter().enumerate() {
        put64(&mut output, dynamic_offset + index * 16, *tag);
        put64(&mut output, dynamic_offset + index * 16 + 8, *value);
    }
    set_section(&mut sections, 1, 1, 6, text_offset, text_size, 16);
    sec!(&mut sections => 2 => 1 => 3 => data_offset => image.memory.data.len() => 16);
    set_section(
        &mut sections,
        3,
        8,
        3,
        bss_offset,
        image.memory.bss_size,
        image.memory.bss_alignment,
    );
    set_section(&mut sections, 10, 1, 3, got_offset, got_size, 8);
    sections[10].entry_size = 8;
    set_section(&mut sections, 11, 6, 3, dynamic_offset, dynamic_size, 8);
    sections[11].link = 4;
    sections[11].entry_size = 16;
    const SHARED_SECTION_NAME_OFFSETS: [u32; 13] =
        [1, 7, 13, 18, 26, 34, 40, 53, 68, 78, 87, 96, 106];
    for (index, &name_offset) in SHARED_SECTION_NAME_OFFSETS.iter().enumerate() {
        sections[index + 1].name = name_offset;
    }
    let names_offset = append(&mut output, 1, SHARED_SECTION_NAMES)?;
    sec!(&mut sections => 13 => 3 => 0 => names_offset => SHARED_SECTION_NAMES.len() => 1);
    sections[13].address = 0;
    let section_offset = align(output.len(), 8)?;
    output.resize(section_offset + SECTION_COUNT * 64, 0);
    for (index, section) in sections.iter().enumerate() {
        encode_section(
            &mut output[section_offset + index * 64..section_offset + (index + 1) * 64],
            section,
        );
    }
    encode_header(&mut output, machine, section_offset as u64);
    encode_program(
        &mut output[64..120],
        1,
        4,
        0,
        read_only_end as u64,
        read_only_end as u64,
        page as u64,
    );
    encode_program(
        &mut output[120..176],
        1,
        5,
        text_offset as u64,
        text_size as u64,
        text_size as u64,
        page as u64,
    );
    encode_program(
        &mut output[176..232],
        1,
        6,
        data_offset as u64,
        (initialized_end - data_offset) as u64,
        (memory_end - data_offset) as u64,
        page as u64,
    );
    encode_program(
        &mut output[232..288],
        2,
        6,
        dynamic_offset as u64,
        dynamic_size as u64,
        dynamic_size as u64,
        8,
    );
    // `PT_GNU_STACK` (`0x6474_e551`) with `PF_R | PF_W` (6) requests a non-executable stack.
    encode_program(&mut output[288..344], 0x6474_e551, 6, 0, 0, 0, 16);
    validate_header(&output, machine, page as u64, section_offset)?;
    for index in exported_symbols {
        let symbol = tables.dynsym[index];
        let (segment_start, segment_end) = if symbol.section_index == 1 {
            (text_offset as u64, (text_offset + text_size) as u64)
        } else {
            (
                data_offset as u64,
                (data_offset + image.memory.data.len()) as u64,
            )
        };
        if symbol.value < segment_start
            || symbol
                .value
                .checked_add(symbol.size)
                .is_none_or(|end| end > segment_end)
        {
            return Err(invalid("component export escaped its load segment"));
        }
    }
    Ok((output, relocated.memory.text))
}

fn invalid(reason: &str) -> Diagnostic {
    Diagnostic::error(format!("ELF shared component: {reason}"))
        .with_refusal_kind(diagnostics::NativeRefusalKind::ElfImageEmissionFailed)
}
fn align(value: usize, alignment: usize) -> Result<usize, Diagnostic> {
    if !alignment.is_power_of_two() {
        return Err(invalid("invalid section alignment"));
    }
    value
        .checked_add(alignment - 1)
        .map(|value| value & !(alignment - 1))
        .ok_or_else(|| invalid("section alignment overflow"))
}
fn append(output: &mut Vec<u8>, alignment: usize, bytes: &[u8]) -> Result<usize, Diagnostic> {
    let offset = align(output.len(), alignment)?;
    offset
        .checked_add(bytes.len())
        .ok_or_else(|| invalid("section extent overflow"))?;
    output.resize(offset, 0);
    output.extend_from_slice(bytes);
    Ok(offset)
}
fn append_zeros(output: &mut Vec<u8>, alignment: usize, len: usize) -> Result<usize, Diagnostic> {
    let offset = align(output.len(), alignment)?;
    let end = offset
        .checked_add(len)
        .ok_or_else(|| invalid("section extent overflow"))?;
    output.resize(end, 0);
    Ok(offset)
}
fn set_section(
    sections: &mut [Section],
    index: usize,
    kind: u32,
    flags: u64,
    offset: usize,
    size: usize,
    alignment: usize,
) {
    sections[index].kind = kind;
    sections[index].flags = flags;
    sections[index].address = offset as u64;
    sections[index].offset = offset as u64;
    sections[index].size = size as u64;
    sections[index].alignment = alignment as u64;
}
fn put16(bytes: &mut [u8], offset: usize, value: u16) {
    bytes[offset..offset + 2].copy_from_slice(&value.to_le_bytes());
}
fn put32(bytes: &mut [u8], offset: usize, value: u32) {
    bytes[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}
fn put64(bytes: &mut [u8], offset: usize, value: u64) {
    bytes[offset..offset + 8].copy_from_slice(&value.to_le_bytes());
}
fn encode_header(bytes: &mut [u8], machine: u16, section_offset: u64) {
    bytes[..16].copy_from_slice(&[0x7f, b'E', b'L', b'F', 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
    put16(bytes, 16, 3);
    put16(bytes, 18, machine);
    put32(bytes, 20, 1);
    put64(bytes, 24, 0);
    put64(bytes, 32, 64);
    put64(bytes, 40, section_offset);
    put32(bytes, 48, 0);
    put16(bytes, 52, 64);
    put16(bytes, 54, 56);
    put16(bytes, 56, 5);
    put16(bytes, 58, 64);
    put16(bytes, 60, SECTION_COUNT as u16);
    put16(bytes, 62, 13);
}
fn encode_program(
    bytes: &mut [u8],
    kind: u32,
    flags: u32,
    offset: u64,
    file_size: u64,
    memory_size: u64,
    alignment: u64,
) {
    put32(bytes, 0, kind);
    put32(bytes, 4, flags);
    put64(bytes, 8, offset);
    put64(bytes, 16, offset);
    put64(bytes, 24, offset);
    put64(bytes, 32, file_size);
    put64(bytes, 40, memory_size);
    put64(bytes, 48, alignment);
}
fn encode_section(bytes: &mut [u8], section: &Section) {
    put32(bytes, 0, section.name);
    put32(bytes, 4, section.kind);
    put64(bytes, 8, section.flags);
    put64(bytes, 16, section.address);
    put64(bytes, 24, section.offset);
    put64(bytes, 32, section.size);
    put32(bytes, 40, section.link);
    put32(bytes, 44, section.information);
    put64(bytes, 48, section.alignment);
    put64(bytes, 56, section.entry_size);
}
fn emit_procedure(
    bytes: &mut [u8],
    architecture: Architecture,
    address: usize,
    got: usize,
) -> Result<(), Diagnostic> {
    match architecture {
        Architecture::X86_64 => {
            let displacement = i64::try_from(got)
                .ok()
                .and_then(|got| {
                    i64::try_from(address)
                        .ok()
                        .and_then(|address| got.checked_sub(address + 6))
                })
                .and_then(|value| i32::try_from(value).ok())
                .ok_or_else(|| invalid("component procedure/GOT displacement exceeds rel32"))?;
            bytes.fill(0x90);
            bytes[..2].copy_from_slice(&[0xff, 0x25]);
            bytes[2..6].copy_from_slice(&displacement.to_le_bytes());
        }
        Architecture::Aarch64 => {
            if address & 3 != 0 || got & 7 != 0 {
                return Err(invalid("component procedure or GOT slot is unaligned"));
            }
            let pages = i64::try_from(got >> 12)
                .ok()
                .zip(i64::try_from(address >> 12).ok())
                .and_then(|(got, address)| got.checked_sub(address))
                .filter(|value| (-(1 << 20)..(1 << 20)).contains(value))
                .ok_or_else(|| invalid("component procedure/GOT page displacement exceeds ADRP"))?;
            let immediate = (pages as u32) & 0x1f_ffff;
            let adrp = 0x9000_0010 | ((immediate & 3) << 29) | ((immediate >> 2) << 5);
            let load = 0xf940_0211 | (((got as u32 & 0xfff) >> 3) << 10);
            for (index, instruction) in [adrp, load, 0xd61f_0220, 0xd503_201f]
                .into_iter()
                .enumerate()
            {
                put32(bytes, index * 4, instruction);
            }
        }
        Architecture::Riscv64
        | Architecture::Alpha
        | Architecture::Wasm32
        | Architecture::Wasm64 => {
            return Err(invalid("ELF shared components require x86-64 or AArch64"));
        }
    }
    Ok(())
}
fn validate_header(
    bytes: &[u8],
    machine: u16,
    page_size: u64,
    section_offset: usize,
) -> Result<(), Diagnostic> {
    if bytes.len() < HEADER
        || !page_size.is_power_of_two()
        || section_offset
            .checked_add(SECTION_COUNT * 64)
            .is_none_or(|end| end > bytes.len())
    {
        return Err(invalid(
            "shared ELF header or section table exceeds image bounds",
        ));
    }
    let read16 = |offset| {
        u16::from_le_bytes(
            bytes[offset..offset + 2]
                .try_into()
                .expect("bounded ELF16 field"),
        )
    };
    let read32 = |offset| {
        u32::from_le_bytes(
            bytes[offset..offset + 4]
                .try_into()
                .expect("bounded ELF32 field"),
        )
    };
    let read64 = |offset| {
        u64::from_le_bytes(
            bytes[offset..offset + 8]
                .try_into()
                .expect("bounded ELF64 field"),
        )
    };
    if bytes.get(..7) != Some(&[0x7f, b'E', b'L', b'F', 2, 1, 1])
        || read16(16) != 3
        || read16(18) != machine
        || read32(20) != 1
        || read64(24) != 0
        || read64(32) != 64
        || read64(40) != section_offset as u64
        || read16(52) != 64
        || read16(54) != 56
        || read16(56) != 5
        || read16(58) != 64
        || read16(60) != SECTION_COUNT as u16
        || read16(62) != 13
    {
        return Err(invalid(
            "shared ELF header does not retain its exact container role",
        ));
    }
    let mut last_load_end = 0;
    for index in 0..5 {
        let offset = 64 + index * 56;
        let kind = read32(offset);
        let flags = read32(offset + 4);
        let file_offset = read64(offset + 8);
        let address = read64(offset + 16);
        let physical_address = read64(offset + 24);
        let file_size = read64(offset + 32);
        let memory_size = read64(offset + 40);
        let alignment = read64(offset + 48);
        if kind == 3
            || file_offset != address
            || physical_address != address
            || file_size > memory_size
            || flags & 3 == 3
            || (kind == 0x6474_e551 && flags & 1 != 0)
            || file_offset
                .checked_add(file_size)
                .is_none_or(|end| end > bytes.len() as u64)
        {
            return Err(invalid("component load permissions or extent are invalid"));
        }
        if kind == 1 {
            if flags & 4 == 0 || alignment != page_size || address < last_load_end {
                return Err(invalid("component load geometry overlaps"));
            }
            last_load_end = address
                .checked_add(memory_size)
                .ok_or_else(|| invalid("component load memory extent overflows"))?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{
        HEADER, SECTION_COUNT, emit_procedure, encode_header, encode_program, put16, put32, put64,
        validate_header,
    };
    use target::Architecture;

    fn valid_shared_image() -> (Vec<u8>, usize) {
        let section_offset = 0x3000usize;
        let mut bytes = vec![0u8; section_offset + SECTION_COUNT * 64];
        encode_header(&mut bytes, 62, section_offset as u64);
        encode_program(&mut bytes[64..120], 1, 4, 0, 0x1000, 0x1000, 0x1000);
        encode_program(&mut bytes[120..176], 1, 5, 0x1000, 0x1000, 0x1000, 0x1000);
        encode_program(&mut bytes[176..232], 1, 6, 0x2000, 0x1000, 0x1000, 0x1000);
        encode_program(&mut bytes[232..288], 2, 6, 0x2000, 0x80, 0x80, 8);
        encode_program(&mut bytes[288..344], 0x6474_e551, 6, 0, 0, 0, 16);
        (bytes, section_offset)
    }

    #[test]
    fn emit_procedure_checks_aarch64_procedure_and_got_alignment() {
        let mut out = [0u8; 16];
        assert!(emit_procedure(&mut out, Architecture::Aarch64, 0x1000, 0x2008).is_ok());
        assert!(emit_procedure(&mut out, Architecture::Aarch64, 0x1002, 0x2008).is_err());
        assert!(emit_procedure(&mut out, Architecture::Aarch64, 0x1000, 0x2004).is_err());
    }

    #[test]
    fn validate_header_rejects_malformed_bounds_fields_and_phdrs() {
        let (base, section_offset) = valid_shared_image();
        assert!(validate_header(&base, 62, 0x1000, section_offset).is_ok());

        // Truncated below HEADER and out-of-bounds section table.
        assert!(validate_header(&base[..HEADER - 1], 62, 0x1000, section_offset).is_err());
        assert!(validate_header(&base, 62, 0x1000, base.len() - 8).is_err());
        assert!(validate_header(&base, 62, 0x1001, section_offset).is_err());

        // Mutated e_version, e_ehsize, e_phentsize, e_shentsize.
        let mut bad = base.clone();
        put32(&mut bad, 20, 2);
        assert!(validate_header(&bad, 62, 0x1000, section_offset).is_err());

        for (offset, value) in [(52usize, 60u16), (54, 52), (58, 60)] {
            let mut bad = base.clone();
            put16(&mut bad, offset, value);
            assert!(validate_header(&bad, 62, 0x1000, section_offset).is_err());
        }

        // Mismatched p_paddr != p_vaddr on first PT_LOAD.
        let mut bad = base.clone();
        put64(&mut bad, 64 + 24, 0x1000);
        assert!(validate_header(&bad, 62, 0x1000, section_offset).is_err());

        // Executable PT_GNU_STACK (PF_R | PF_W | PF_X or PF_X).
        let mut bad = base.clone();
        put32(&mut bad, 288 + 4, 5);
        assert!(validate_header(&bad, 62, 0x1000, section_offset).is_err());

        // Unreadable PT_LOAD (missing PF_R).
        let mut bad = base.clone();
        put32(&mut bad, 64 + 4, 0);
        assert!(validate_header(&bad, 62, 0x1000, section_offset).is_err());
    }
}
