// Emits Windows shared-component and foreign shared-library DLLs (`IMAGE_FILE_DLL`) with sorted PE export directories in `.rdata`.

use diagnostics::Diagnostic;
use image::{
    FinalImage, FinalImageSection, FinalImageSymbolHandle, SharedLibraryExport,
    validate_shared_library_exports,
};
use native_object::SymbolKind;

use crate::bytes::{write_u16_at, write_u32_at};
use crate::constants::TEXT_RVA;
use crate::{PeImageKind, emit_pe};

const COMPONENT_DIRECTORY_NAME: &[u8] = b"omega-component.dll\0";

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PeComponentExport {
    pub symbol: FinalImageSymbolHandle, // Must name a non-empty `.text` function in `image`.
    pub name: Vec<u8>,                  // Non-empty, NUL-free export name bytes.
    pub slot_commitment: [u8; 32],      // Non-zero, unique custody digest across the export roster.
}

#[derive(Debug)]
pub struct PeSharedComponentImage {
    image: FinalImage,
    exports: Vec<PeComponentExport>,
    contents: image::ImageBytes,
    final_text_bytes: image::ImageBytes,
}

impl PeSharedComponentImage {
    pub const fn image(&self) -> &FinalImage {
        &self.image
    }
    pub fn exports(&self) -> &[PeComponentExport] {
        &self.exports
    }
    pub fn final_text_bytes(&self) -> &[u8] {
        &self.final_text_bytes
    }
    pub fn contents(&self) -> &[u8] {
        &self.contents
    }
}

#[derive(Debug)]
pub struct PeSharedComponentEmissionError {
    image: FinalImage,
    exports: Vec<PeComponentExport>,
    diagnostic: Diagnostic,
}

image::rejection_carrier!(
    PeSharedComponentEmissionError;
    image: FinalImage,
    exports: Vec<PeComponentExport>,
);

pub fn emit_pe_shared_component(
    mut image: FinalImage,
    exports: Vec<PeComponentExport>,
) -> Result<PeSharedComponentImage, Box<PeSharedComponentEmissionError>> {
    if ![
        target::NativeTarget::windows_x64(),
        target::NativeTarget::windows_arm64(),
    ]
    .contains(&image.target)
    {
        return Err(failure(
            image,
            exports,
            "shared component requires a Windows x86-64 or ARM64 PE container",
        ));
    }
    match image.with_temporary_import_thunks(|image| {
        emit_pe(image, 3, PeImageKind::SharedComponent { exports: &exports })
    }) {
        Ok(output) => Ok(PeSharedComponentImage {
            image,
            exports,
            contents: output.bytes,
            final_text_bytes: output.final_text_bytes,
        }),
        Err(diagnostic) => Err(Box::new(PeSharedComponentEmissionError {
            image,
            exports,
            diagnostic,
        })),
    }
}

#[derive(Debug)]
pub struct PeForeignSharedLibraryImage {
    image: FinalImage,
    library_name: Vec<u8>,
    exports: Vec<SharedLibraryExport>,
    contents: image::ImageBytes,
    final_text_bytes: image::ImageBytes,
}

impl PeForeignSharedLibraryImage {
    pub fn into_output(self) -> image::SharedLibraryOutput {
        image::SharedLibraryOutput {
            image: self.image,
            bytes: self.contents,
            final_text_bytes: self.final_text_bytes,
        }
    }

    pub const fn image(&self) -> &FinalImage {
        &self.image
    }
    pub fn library_name(&self) -> &[u8] {
        &self.library_name
    }
    pub fn exports(&self) -> &[SharedLibraryExport] {
        &self.exports
    }
    pub fn final_text_bytes(&self) -> &[u8] {
        &self.final_text_bytes
    }
    pub fn contents(&self) -> &[u8] {
        &self.contents
    }
}

#[derive(Debug)]
pub struct PeForeignSharedLibraryEmissionError {
    image: FinalImage,
    library_name: Vec<u8>,
    exports: Vec<SharedLibraryExport>,
    diagnostic: Diagnostic,
}

image::rejection_carrier!(
    PeForeignSharedLibraryEmissionError;
    image: FinalImage,
    library_name: Vec<u8>,
    exports: Vec<SharedLibraryExport>,
);

pub fn emit_pe_foreign_shared_library(
    mut image: FinalImage,
    library_name: Vec<u8>,
    exports: Vec<SharedLibraryExport>,
) -> Result<PeForeignSharedLibraryImage, Box<PeForeignSharedLibraryEmissionError>> {
    if ![
        target::NativeTarget::windows_x64(),
        target::NativeTarget::windows_arm64(),
    ]
    .contains(&image.target)
    {
        return Err(foreign_failure(
            image,
            library_name,
            exports,
            "foreign shared library requires a Windows x86-64 or ARM64 PE container",
        ));
    }
    if library_name.is_empty() || library_name.contains(&0) {
        return Err(foreign_failure(
            image,
            library_name,
            exports,
            "foreign shared library name must be non-empty and NUL-free",
        ));
    }
    if let Err(reason) = validate_shared_library_exports(&image, &exports, true) {
        return Err(foreign_failure(image, library_name, exports, reason));
    }
    match image.with_temporary_import_thunks(|image| {
        emit_pe(
            image,
            3,
            PeImageKind::ForeignSharedLibrary {
                library_name: &library_name,
                exports: &exports,
            },
        )
    }) {
        Ok(output) => Ok(PeForeignSharedLibraryImage {
            image,
            library_name,
            exports,
            contents: output.bytes,
            final_text_bytes: output.final_text_bytes,
        }),
        Err(diagnostic) => Err(Box::new(PeForeignSharedLibraryEmissionError {
            image,
            library_name,
            exports,
            diagnostic,
        })),
    }
}

pub(crate) fn foreign_export_directory_bytes(
    image: &FinalImage,
    dll_name: &[u8],
    exports: &[SharedLibraryExport],
    directory_rva: u32,
) -> Result<(Vec<u8>, Vec<(usize, u32)>), Diagnostic> {
    if dll_name.is_empty() || dll_name.contains(&0) {
        return Err(Diagnostic::error(
            "foreign shared library name must be non-empty and NUL-free",
        )
        .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed));
    }
    validate_shared_library_exports(image, exports, true).map_err(|reason| {
        Diagnostic::error(reason)
            .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed)
    })?;

    // Assign deterministic ordinals: explicit ordinals stay fixed; unnamed/named
    // entries without an explicit ordinal fill sequentially from 1 upward.
    // Windows `GetProcAddress` binary-searches the Export Name Pointer Table,
    // so named exports must be emitted in ascending lexicographic byte order.
    let mut named_order: Vec<usize> = exports
        .iter()
        .enumerate()
        .filter(|(_, export)| !export.name.is_empty())
        .map(|(index, _)| index)
        .collect();
    if !named_order.is_sorted_by(|&left, &right| exports[left].name <= exports[right].name) {
        named_order.sort_unstable_by(|&left, &right| exports[left].name.cmp(&exports[right].name));
    }

    let mut ordinals = vec![0u16; exports.len()];
    let mut explicit_ordinals = Vec::<u16>::new();
    for (index, export) in exports.iter().enumerate() {
        if let Some(ordinal) = export.ordinal {
            ordinals[index] = ordinal;
            explicit_ordinals.push(ordinal);
        }
    }
    if !explicit_ordinals.is_sorted() {
        explicit_ordinals.sort_unstable();
    }
    let mut explicit_cursor = 0usize;
    let mut next_ordinal: u32 = 1;
    for &index in &named_order {
        if ordinals[index] != 0 {
            continue;
        }
        while let Some(&taken) = explicit_ordinals.get(explicit_cursor) {
            let taken = u32::from(taken);
            if taken < next_ordinal {
                explicit_cursor += 1;
            } else if taken == next_ordinal {
                explicit_cursor += 1;
                next_ordinal += 1;
            } else {
                break;
            }
        }
        let ordinal = u16::try_from(next_ordinal).map_err(|_| {
            Diagnostic::error("PE export ordinal space exhausted")
                .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed)
        })?;
        ordinals[index] = ordinal;
        next_ordinal += 1;
    }

    let (ordinal_base, max_ordinal) = ordinals
        .iter()
        .copied()
        .fold((u16::MAX, 0u16), |(min_ord, max_ord), ord| {
            (min_ord.min(ord), max_ord.max(ord))
        });
    let function_slots = usize::from(max_ordinal - ordinal_base) + 1;
    let function_count = u32::try_from(function_slots).map_err(|_| {
        Diagnostic::error("PE export function table overflows")
            .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed)
    })?;
    let name_count = u32::try_from(named_order.len()).map_err(|_| {
        Diagnostic::error("PE export name table overflows")
            .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed)
    })?;

    let functions_at = 40usize;
    let names_at = functions_at + function_slots * 4;
    let ordinals_at = names_at + named_order.len() * 4;
    let strings_at = ordinals_at + named_order.len() * 2;
    let total_name_bytes: usize = named_order
        .iter()
        .map(|&index| exports[index].name.len() + 1)
        .sum();
    let mut bytes = Vec::with_capacity(strings_at + total_name_bytes + dll_name.len() + 1);
    bytes.resize(strings_at, 0);

    let mut name_offsets = Vec::with_capacity(named_order.len());
    for &index in &named_order {
        name_offsets.push(bytes.len());
        bytes.extend_from_slice(&exports[index].name);
        bytes.push(0);
    }
    let dll_name_at = bytes.len();
    bytes.extend_from_slice(dll_name);
    bytes.push(0);

    let functions_rva = directory_rva_of(directory_rva, functions_at)?;
    let names_rva = if named_order.is_empty() {
        0
    } else {
        directory_rva_of(directory_rva, names_at)?
    };
    let ordinals_rva = if named_order.is_empty() {
        0
    } else {
        directory_rva_of(directory_rva, ordinals_at)?
    };
    let dll_name_rva = directory_rva_of(directory_rva, dll_name_at)?;

    write_u32_at(&mut bytes, 0, 0);
    write_u32_at(&mut bytes, 4, 0);
    write_u16_at(&mut bytes, 8, 0);
    write_u16_at(&mut bytes, 10, 0);
    write_u32_at(&mut bytes, 12, dll_name_rva);
    write_u32_at(&mut bytes, 16, u32::from(ordinal_base));
    write_u32_at(&mut bytes, 20, function_count);
    write_u32_at(&mut bytes, 24, name_count);
    write_u32_at(&mut bytes, 28, functions_rva);
    write_u32_at(&mut bytes, 32, names_rva);
    write_u32_at(&mut bytes, 36, ordinals_rva);

    let mut data_patches = Vec::new();
    for (index, export) in exports.iter().enumerate() {
        let eat_slot = usize::from(ordinals[index] - ordinal_base);
        let eat_offset = functions_at + eat_slot * 4;
        let symbol = image.symbol_table.symbols.get(export.symbol);
        let symbol_offset = u32::try_from(symbol.offset).map_err(|_| {
            Diagnostic::error("PE export offset exceeds a 32-bit RVA")
                .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed)
        })?;
        match symbol.section {
            FinalImageSection::Text => {
                let rva = TEXT_RVA.checked_add(symbol_offset).ok_or_else(|| {
                    Diagnostic::error("PE text export RVA overflows")
                        .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed)
                })?;
                write_u32_at(&mut bytes, eat_offset, rva);
            }
            FinalImageSection::Data => {
                // `.data` RVA depends on the final `.rdata` size, so defer
                // patching this EAT slot until `plan_pe_sections` fixes it.
                data_patches.push((eat_offset, symbol_offset));
            }
            FinalImageSection::Bss | FinalImageSection::None => {
                return Err(Diagnostic::error(
                    "PE export must reside in .text or initialized .data",
                )
                .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed));
            }
        }
    }
    for (sorted, &index) in named_order.iter().enumerate() {
        let name_rva = directory_rva_of(directory_rva, name_offsets[sorted])?;
        write_u32_at(&mut bytes, names_at + sorted * 4, name_rva);
        write_u16_at(
            &mut bytes,
            ordinals_at + sorted * 2,
            ordinals[index] - ordinal_base,
        );
    }
    directory_rva_of(directory_rva, bytes.len())?;
    Ok((bytes, data_patches))
}

fn foreign_failure(
    image: FinalImage,
    library_name: Vec<u8>,
    exports: Vec<SharedLibraryExport>,
    message: &str,
) -> Box<PeForeignSharedLibraryEmissionError> {
    Box::new(PeForeignSharedLibraryEmissionError {
        image,
        library_name,
        exports,
        diagnostic: Diagnostic::error(message)
            .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed),
    })
}

pub(crate) fn export_directory_bytes(
    image: &FinalImage,
    exports: &[PeComponentExport],
    directory_rva: u32,
) -> Result<Vec<u8>, Diagnostic> {
    if exports.is_empty() {
        return Err(
            Diagnostic::error("shared component has no selected exports")
                .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed),
        );
    }
    if exports.len() > usize::from(u16::MAX) {
        return Err(Diagnostic::error(
            "shared component export count exceeds 16-bit PE ordinal table",
        )
        .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed));
    }
    enum ExportOrder {
        Identity(usize),
        Sorted(Vec<usize>),
    }
    impl ExportOrder {
        fn len(&self) -> usize {
            match self {
                Self::Identity(len) => *len,
                Self::Sorted(indices) => indices.len(),
            }
        }
        fn index_at(&self, position: usize) -> usize {
            match self {
                Self::Identity(_) => position,
                Self::Sorted(indices) => indices[position],
            }
        }
    }
    let order = if exports.windows(2).all(|pair| pair[0].name <= pair[1].name) {
        ExportOrder::Identity(exports.len())
    } else {
        let mut indices: Vec<usize> = (0..exports.len()).collect();
        indices.sort_unstable_by(|&left, &right| exports[left].name.cmp(&exports[right].name));
        ExportOrder::Sorted(indices)
    };
    let has_duplicate_commitment = if exports.len() <= 1
        || exports
            .windows(2)
            .all(|pair| pair[0].slot_commitment < pair[1].slot_commitment)
    {
        false
    } else {
        let mut sorted: Vec<&[u8; 32]> = exports
            .iter()
            .map(|export| &export.slot_commitment)
            .collect();
        if !sorted.is_sorted() {
            sorted.sort_unstable();
        }
        sorted.windows(2).any(|pair| pair[0] == pair[1])
    };
    if has_duplicate_commitment {
        return Err(Diagnostic::error(
            "shared component has absent, duplicate or invalid export custody",
        )
        .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed));
    }
    for position in 0..order.len() {
        let index = order.index_at(position);
        let export = &exports[index];
        if export.name.is_empty()
            || export.name.contains(&0)
            || export.slot_commitment == [0; 32]
            || (position > 0 && exports[order.index_at(position - 1)].name == export.name)
            || !image.symbol_table.symbols.is_valid(export.symbol)
        {
            return Err(Diagnostic::error(
                "shared component has absent, duplicate or invalid export custody",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed));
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
            return Err(Diagnostic::error(
                "component export is not a complete emitted text function",
            )
            .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed));
        }
    }

    let count = u32::try_from(exports.len()).map_err(|_| {
        Diagnostic::error("shared component export count overflows")
            .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed)
    })?;
    let functions_at = 40usize;
    let names_at = functions_at + exports.len() * 4;
    let ordinals_at = names_at + exports.len() * 4;
    let strings_at = ordinals_at + exports.len() * 2;
    let total_name_bytes: usize = exports.iter().map(|export| export.name.len() + 1).sum();
    let mut bytes =
        Vec::with_capacity(strings_at + total_name_bytes + COMPONENT_DIRECTORY_NAME.len());
    bytes.resize(strings_at, 0);

    for sorted in 0..order.len() {
        let index = order.index_at(sorted);
        let name_offset = bytes.len();
        bytes.extend_from_slice(&exports[index].name);
        bytes.push(0);
        let symbol = image.symbol_table.symbols.get(exports[index].symbol);
        let function_rva = TEXT_RVA
            .checked_add(u32::try_from(symbol.offset).map_err(|_| {
                Diagnostic::error("component export offset exceeds a PE RVA")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed)
            })?)
            .ok_or_else(|| {
                Diagnostic::error("component export RVA overflows")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed)
            })?;
        write_u32_at(&mut bytes, functions_at + sorted * 4, function_rva);
        let name_rva = directory_rva_of(directory_rva, name_offset)?;
        write_u32_at(&mut bytes, names_at + sorted * 4, name_rva);
        write_u16_at(
            &mut bytes,
            ordinals_at + sorted * 2,
            u16::try_from(sorted).map_err(|_| {
                Diagnostic::error("shared component export ordinal overflows 16-bit PE table")
                    .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed)
            })?,
        );
    }
    let dll_name_at = bytes.len();
    bytes.extend_from_slice(COMPONENT_DIRECTORY_NAME);

    let functions_rva = directory_rva_of(directory_rva, functions_at)?;
    let names_rva = directory_rva_of(directory_rva, names_at)?;
    let ordinals_rva = directory_rva_of(directory_rva, ordinals_at)?;
    let dll_name_rva = directory_rva_of(directory_rva, dll_name_at)?;

    write_u32_at(&mut bytes, 0, 0);
    write_u32_at(&mut bytes, 4, 0);
    write_u16_at(&mut bytes, 8, 0);
    write_u16_at(&mut bytes, 10, 0);
    write_u32_at(&mut bytes, 12, dll_name_rva);
    write_u32_at(&mut bytes, 16, 1);
    write_u32_at(&mut bytes, 20, count);
    write_u32_at(&mut bytes, 24, count);
    write_u32_at(&mut bytes, 28, functions_rva);
    write_u32_at(&mut bytes, 32, names_rva);
    write_u32_at(&mut bytes, 36, ordinals_rva);
    directory_rva_of(directory_rva, bytes.len())?;
    Ok(bytes)
}

pub(crate) fn directory_rva_of(directory_rva: u32, offset: usize) -> Result<u32, Diagnostic> {
    directory_rva
        .checked_add(u32::try_from(offset).map_err(|_| {
            Diagnostic::error("PE export directory offset exceeds a 32-bit RVA")
                .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed)
        })?)
        .ok_or_else(|| {
            Diagnostic::error("PE export directory RVA overflows")
                .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed)
        })
}

fn failure(
    image: FinalImage,
    exports: Vec<PeComponentExport>,
    message: &str,
) -> Box<PeSharedComponentEmissionError> {
    Box::new(PeSharedComponentEmissionError {
        image,
        exports,
        diagnostic: Diagnostic::error(message)
            .with_refusal_kind(diagnostics::NativeRefusalKind::PeImageEmissionFailed),
    })
}

#[cfg(test)]
mod tests {
    use super::{PeComponentExport, emit_pe_shared_component};
    use arena::Handle;
    use image::{FinalImage, FinalImageSection, FinalImageSymbol};
    use native_object::SymbolKind;

    #[test]
    fn emitted_component_names_its_export() {
        for (target, machine) in [
            (target::NativeTarget::windows_x64(), 0x8664),
            (target::NativeTarget::windows_arm64(), 0xaa64),
        ] {
            let (image, symbol) = answer_image(target);
            let exported = emit_pe_shared_component(image, vec![answer_export(symbol)])
                .expect("windows component emits");
            let bytes = exported.contents();
            assert_eq!(&bytes[0..2], b"MZ");
            assert!(
                bytes
                    .windows(b"answer\0".len())
                    .any(|window| window == b"answer\0")
            );
            assert!(
                bytes
                    .windows(b"omega-component.dll\0".len())
                    .any(|window| window == b"omega-component.dll\0")
            );
            let pe = u32::from_le_bytes(bytes[0x3c..0x40].try_into().unwrap()) as usize;
            let encoded_machine = u16::from_le_bytes(bytes[pe + 4..pe + 6].try_into().unwrap());
            assert_eq!(encoded_machine, machine);
            let characteristics = u16::from_le_bytes(bytes[pe + 22..pe + 24].try_into().unwrap());
            assert_eq!(characteristics & 0x2000, 0x2000);
            let entry = u32::from_le_bytes(bytes[pe + 24 + 16..pe + 24 + 20].try_into().unwrap());
            assert_eq!(entry, 0);
        }
    }

    #[cfg(windows)]
    #[test]
    fn loaded_component_returns_its_authored_value() {
        let (image, symbol) = answer_image(target::NativeTarget::host());
        let exported = emit_pe_shared_component(image, vec![answer_export(symbol)])
            .expect("windows component emits");
        let path =
            std::env::temp_dir().join(format!("omega_component_answer_{}.dll", std::process::id()));
        std::fs::write(&path, exported.contents()).unwrap();
        let value = call_answer(&path).expect("component export loaded");
        let _ = std::fs::remove_file(&path);
        assert_eq!(value, 42);
    }

    fn answer_export(symbol: image::FinalImageSymbolHandle) -> PeComponentExport {
        PeComponentExport {
            symbol,
            name: b"answer".to_vec(),
            slot_commitment: [9; 32],
        }
    }

    fn answer_image(target: target::NativeTarget) -> (FinalImage, image::FinalImageSymbolHandle) {
        let text = match target.architecture {
            // mov eax, 42 followed by ret
            target::Architecture::X86_64 => vec![0xb8, 42, 0, 0, 0, 0xc3],
            // mov w0, #42 followed by ret
            target::Architecture::Aarch64 => vec![0x40, 0x05, 0x80, 0x52, 0xc0, 0x03, 0x5f, 0xd6],
            target::Architecture::Riscv64
            | target::Architecture::Alpha
            | target::Architecture::Wasm32
            | target::Architecture::Wasm64 => {
                unreachable!("PE tests only cover x86-64 and AArch64")
            }
        };
        let size = text.len();
        let mut image = FinalImage::with_capacity(
            target,
            image::FinalImageMemory {
                text,
                ..Default::default()
            },
            Handle::invalid(),
            1,
            0,
            0,
        );
        let symbol = image.symbol_table.symbols.insert(FinalImageSymbol {
            name: "answer".into(),
            section: FinalImageSection::Text,
            offset: 0,
            size,
            kind: SymbolKind::Function,
        });
        image.symbol_table.entry_symbol = symbol;
        (image, symbol)
    }

    #[cfg(windows)]
    fn call_answer(path: &std::path::Path) -> Result<u32, String> {
        unsafe extern "system" {
            fn LoadLibraryA(name: *const u8) -> *mut core::ffi::c_void;
            fn GetProcAddress(
                module: *mut core::ffi::c_void,
                name: *const u8,
            ) -> *mut core::ffi::c_void;
            fn FreeLibrary(module: *mut core::ffi::c_void) -> i32;
        }
        let mut file = path.to_string_lossy().into_owned().into_bytes();
        file.push(0);
        unsafe {
            let module = LoadLibraryA(file.as_ptr());
            if module.is_null() {
                return Err("LoadLibrary failed".into());
            }
            let answer = GetProcAddress(module, c"answer".as_ptr().cast());
            if answer.is_null() {
                FreeLibrary(module);
                return Err("GetProcAddress failed".into());
            }
            let function: extern "C" fn() -> u32 = std::mem::transmute(answer);
            let value = function();
            FreeLibrary(module);
            Ok(value)
        }
    }

    fn plugin_descriptor_image(
        target: target::NativeTarget,
    ) -> (
        FinalImage,
        image::FinalImageSymbolHandle,
        image::FinalImageSymbolHandle,
        image::FinalImageSymbolHandle,
    ) {
        use image::FinalImageRelocation;
        use native_object::RelocationKind;

        let (text, callback_size, get_factory_offset, get_factory_size) = match target.architecture
        {
            target::Architecture::X86_64 => {
                // callback_fn: mov eax, 77; ret (6 bytes)
                // get_factory: lea rax, [rip + disp32]; ret (8 bytes; disp32 at offset 9, next rip at 13)
                let bytes = vec![0xb8, 77, 0, 0, 0, 0xc3, 0x48, 0x8d, 0x05, 0, 0, 0, 0, 0xc3];
                (bytes, 6usize, 6usize, 8usize)
            }
            target::Architecture::Aarch64 => {
                // callback_fn: mov w0, #77; ret (8 bytes)
                // get_factory: adrp x0, page; add x0, x0, pageoff; ret (12 bytes)
                let bytes = vec![
                    0xa0, 0x09, 0x80, 0x52, 0xc0, 0x03, 0x5f, 0xd6, 0x00, 0x00, 0x00, 0x90, 0x00,
                    0x00, 0x00, 0x91, 0xc0, 0x03, 0x5f, 0xd6,
                ];
                (bytes, 8usize, 8usize, 12usize)
            }
            target::Architecture::Riscv64
            | target::Architecture::Alpha
            | target::Architecture::Wasm32
            | target::Architecture::Wasm64 => {
                unreachable!("PE tests only cover x86-64 and AArch64")
            }
        };
        let mut data = vec![0u8; 32];
        data[8..16].copy_from_slice(&0x1122_3344_5566_7788u64.to_le_bytes());

        let mut image = FinalImage::with_capacity(
            target,
            image::FinalImageMemory {
                text,
                data,
                ..Default::default()
            },
            Handle::invalid(),
            4,
            0,
            5,
        );
        let callback_sym = image.symbol_table.symbols.insert(FinalImageSymbol {
            name: "callback_fn".into(),
            section: FinalImageSection::Text,
            offset: 0,
            size: callback_size,
            kind: SymbolKind::Function,
        });
        let get_factory_sym = image.symbol_table.symbols.insert(FinalImageSymbol {
            name: "get_factory".into(),
            section: FinalImageSection::Text,
            offset: get_factory_offset,
            size: get_factory_size,
            kind: SymbolKind::Function,
        });
        let vtable_sym = image.symbol_table.symbols.insert(FinalImageSymbol {
            name: "vtable".into(),
            section: FinalImageSection::Data,
            offset: 0,
            size: 16,
            kind: SymbolKind::Object,
        });
        let factory_sym = image.symbol_table.symbols.insert(FinalImageSymbol {
            name: "factory_table".into(),
            section: FinalImageSection::Data,
            offset: 16,
            size: 16,
            kind: SymbolKind::Object,
        });
        image.symbol_table.entry_symbol = get_factory_sym;

        // .data -> .text: vtable[0] = callback_fn
        image
            .relocation_table
            .relocations
            .insert(FinalImageRelocation {
                section: FinalImageSection::Data,
                offset: 0,
                symbol_handle: callback_sym,
                kind: RelocationKind::Absolute64,
                addend: 0,
                byte_width: 8,
            });
        // .data -> .data: factory_table[0] = &vtable
        image
            .relocation_table
            .relocations
            .insert(FinalImageRelocation {
                section: FinalImageSection::Data,
                offset: 16,
                symbol_handle: vtable_sym,
                kind: RelocationKind::Absolute64,
                addend: 0,
                byte_width: 8,
            });
        // .data -> .text: factory_table[1] = callback_fn
        image
            .relocation_table
            .relocations
            .insert(FinalImageRelocation {
                section: FinalImageSection::Data,
                offset: 24,
                symbol_handle: callback_sym,
                kind: RelocationKind::Absolute64,
                addend: 0,
                byte_width: 8,
            });
        // .text -> .data: get_factory() returns &factory_table
        match target.architecture {
            target::Architecture::X86_64 => {
                image
                    .relocation_table
                    .relocations
                    .insert(FinalImageRelocation {
                        section: FinalImageSection::Text,
                        offset: 9,
                        symbol_handle: factory_sym,
                        kind: RelocationKind::X86_64Relative32,
                        addend: 0,
                        byte_width: 4,
                    });
            }
            target::Architecture::Aarch64 => {
                image
                    .relocation_table
                    .relocations
                    .insert(FinalImageRelocation {
                        section: FinalImageSection::Text,
                        offset: 8,
                        symbol_handle: factory_sym,
                        kind: RelocationKind::Aarch64Page21,
                        addend: 0,
                        byte_width: 4,
                    });
                image
                    .relocation_table
                    .relocations
                    .insert(FinalImageRelocation {
                        section: FinalImageSection::Text,
                        offset: 12,
                        symbol_handle: factory_sym,
                        kind: RelocationKind::Aarch64PageOffset12,
                        addend: 0,
                        byte_width: 4,
                    });
            }
            target::Architecture::Riscv64
            | target::Architecture::Alpha
            | target::Architecture::Wasm32
            | target::Architecture::Wasm64 => {
                unreachable!("PE tests only cover x86-64 and AArch64")
            }
        }
        (image, callback_sym, get_factory_sym, factory_sym)
    }

    #[test]
    fn foreign_shared_library_exports_text_and_relocated_data_tables() {
        use super::emit_pe_foreign_shared_library;
        use image::SharedLibraryExport;

        for target in [
            target::NativeTarget::windows_x64(),
            target::NativeTarget::windows_arm64(),
        ] {
            let (image, callback_sym, get_factory_sym, factory_sym) =
                plugin_descriptor_image(target);
            let exported = emit_pe_foreign_shared_library(
                image,
                b"plugin.dll".to_vec(),
                vec![
                    SharedLibraryExport {
                        symbol: get_factory_sym,
                        name: b"get_factory".to_vec(),
                        ordinal: None,
                    },
                    SharedLibraryExport {
                        symbol: factory_sym,
                        name: b"factory_table".to_vec(),
                        ordinal: None,
                    },
                    SharedLibraryExport {
                        symbol: callback_sym,
                        name: Vec::new(),
                        ordinal: Some(7),
                    },
                ],
            )
            .expect("foreign PE DLL emits");
            let bytes = exported.contents();
            assert_eq!(&bytes[0..2], b"MZ");
            assert!(
                bytes
                    .windows(b"plugin.dll\0".len())
                    .any(|w| w == b"plugin.dll\0")
            );
            assert!(
                bytes
                    .windows(b"factory_table\0".len())
                    .any(|w| w == b"factory_table\0")
            );
            assert!(
                bytes
                    .windows(b"get_factory\0".len())
                    .any(|w| w == b"get_factory\0")
            );
            let pe = u32::from_le_bytes(bytes[0x3c..0x40].try_into().unwrap()) as usize;
            let reloc_dir_size = u32::from_le_bytes(
                bytes[pe + 24 + 112 + 40 + 4..pe + 24 + 112 + 40 + 8]
                    .try_into()
                    .unwrap(),
            );
            assert!(
                reloc_dir_size > 0,
                "base relocations emitted for .data pointers"
            );
        }
    }

    #[cfg(all(windows, any(target_arch = "x86_64", target_arch = "aarch64")))]
    #[test]
    fn loaded_foreign_dll_resolves_relocated_data_and_callbacks() {
        use super::emit_pe_foreign_shared_library;
        use image::SharedLibraryExport;

        unsafe extern "system" {
            fn LoadLibraryA(name: *const u8) -> *mut core::ffi::c_void;
            fn GetProcAddress(
                module: *mut core::ffi::c_void,
                name: *const u8,
            ) -> *mut core::ffi::c_void;
            fn FreeLibrary(module: *mut core::ffi::c_void) -> i32;
        }

        let (image, callback_sym, get_factory_sym, factory_sym) =
            plugin_descriptor_image(target::NativeTarget::host());
        let exported = emit_pe_foreign_shared_library(
            image,
            b"plugin_test.dll".to_vec(),
            vec![
                SharedLibraryExport {
                    symbol: get_factory_sym,
                    name: b"get_factory".to_vec(),
                    ordinal: None,
                },
                SharedLibraryExport {
                    symbol: factory_sym,
                    name: b"factory_table".to_vec(),
                    ordinal: None,
                },
                SharedLibraryExport {
                    symbol: callback_sym,
                    name: Vec::new(),
                    ordinal: Some(7),
                },
            ],
        )
        .expect("foreign PE DLL emits");
        let path =
            std::env::temp_dir().join(format!("omega_foreign_plugin_{}.dll", std::process::id()));
        std::fs::write(&path, exported.contents()).unwrap();
        let mut file = path.to_string_lossy().into_owned().into_bytes();
        file.push(0);
        unsafe {
            let module = LoadLibraryA(file.as_ptr());
            assert!(!module.is_null(), "LoadLibraryA failed");
            let factory_ptr =
                GetProcAddress(module, c"factory_table".as_ptr().cast()) as *const u64;
            assert!(!factory_ptr.is_null(), "factory_table export missing");
            let get_factory = GetProcAddress(module, c"get_factory".as_ptr().cast());
            assert!(!get_factory.is_null(), "get_factory export missing");
            let get_factory_fn: extern "C" fn() -> *const u64 = std::mem::transmute(get_factory);
            assert_eq!(get_factory_fn(), factory_ptr);

            let vtable_ptr = *factory_ptr as *const u64;
            let direct_cb: extern "C" fn() -> u32 = std::mem::transmute(*factory_ptr.add(1));
            assert_eq!(direct_cb(), 77);

            let vtable_cb: extern "C" fn() -> u32 = std::mem::transmute(*vtable_ptr);
            assert_eq!(vtable_cb(), 77);
            assert_eq!(*vtable_ptr.add(1), 0x1122_3344_5566_7788);

            let ord_cb_ptr = GetProcAddress(module, 7usize as *const u8);
            assert!(!ord_cb_ptr.is_null(), "ordinal 7 export missing");
            let ord_cb: extern "C" fn() -> u32 = std::mem::transmute(ord_cb_ptr);
            assert_eq!(ord_cb(), 77);

            FreeLibrary(module);
        }
        let _ = std::fs::remove_file(&path);
    }

    #[test]
    fn foreign_shared_library_rejects_bss_and_duplicate_exports() {
        use super::emit_pe_foreign_shared_library;
        use image::SharedLibraryExport;

        for target in [
            target::NativeTarget::windows_x64(),
            target::NativeTarget::windows_arm64(),
        ] {
            let text = match target.architecture {
                target::Architecture::X86_64 => vec![0xc3],
                target::Architecture::Aarch64 => vec![0xc0, 0x03, 0x5f, 0xd6],
                target::Architecture::Riscv64
                | target::Architecture::Alpha
                | target::Architecture::Wasm32
                | target::Architecture::Wasm64 => {
                    unreachable!("PE tests only cover x86-64 and AArch64")
                }
            };
            let text_len = text.len();
            let mut image = FinalImage::with_capacity(
                target,
                image::FinalImageMemory {
                    text,
                    bss_size: 16,
                    bss_alignment: 8,
                    ..Default::default()
                },
                Handle::invalid(),
                2,
                0,
                0,
            );
            let fn_sym = image.symbol_table.symbols.insert(FinalImageSymbol {
                name: "f".into(),
                section: FinalImageSection::Text,
                offset: 0,
                size: text_len,
                kind: SymbolKind::Function,
            });
            let bss_sym = image.symbol_table.symbols.insert(FinalImageSymbol {
                name: "g".into(),
                section: FinalImageSection::Bss,
                offset: 0,
                size: 16,
                kind: SymbolKind::Object,
            });
            image.symbol_table.entry_symbol = fn_sym;

            assert!(
                emit_pe_foreign_shared_library(
                    image.clone(),
                    b"bad.dll".to_vec(),
                    vec![SharedLibraryExport {
                        symbol: bss_sym,
                        name: b"g".to_vec(),
                        ordinal: None,
                    }],
                )
                .is_err()
            );
            assert!(
                emit_pe_foreign_shared_library(
                    image.clone(),
                    b"bad.dll".to_vec(),
                    vec![
                        SharedLibraryExport {
                            symbol: fn_sym,
                            name: b"dup".to_vec(),
                            ordinal: None,
                        },
                        SharedLibraryExport {
                            symbol: fn_sym,
                            name: b"dup".to_vec(),
                            ordinal: None,
                        },
                    ],
                )
                .is_err()
            );
            assert!(
                emit_pe_foreign_shared_library(
                    image,
                    b"bad.dll".to_vec(),
                    vec![SharedLibraryExport {
                        symbol: fn_sym,
                        name: Vec::new(),
                        ordinal: Some(0),
                    }],
                )
                .is_err()
            );
        }
    }

    #[test]
    fn foreign_export_directory_rejects_ordinal_exhaustion_at_u16_max() {
        use super::foreign_export_directory_bytes;
        use image::SharedLibraryExport;

        let (image, symbol) = answer_image(target::NativeTarget::windows_x64());
        let mut exports: Vec<SharedLibraryExport> = (1u16..=u16::MAX - 1)
            .map(|ordinal| SharedLibraryExport {
                symbol,
                name: Vec::new(),
                ordinal: Some(ordinal),
            })
            .collect();
        // Positive twin: one auto-assigned named export fills slot 65535.
        exports.push(SharedLibraryExport {
            symbol,
            name: b"last".to_vec(),
            ordinal: None,
        });
        let (bytes, patches) =
            foreign_export_directory_bytes(&image, b"full.dll", &exports, 0x2000)
                .expect("65535th ordinal fits in u16");
        assert!(patches.is_empty());
        let ordinal_base = u32::from_le_bytes(bytes[16..20].try_into().unwrap());
        let function_count = u32::from_le_bytes(bytes[20..24].try_into().unwrap());
        let name_count = u32::from_le_bytes(bytes[24..28].try_into().unwrap());
        assert_eq!(ordinal_base, 1);
        assert_eq!(function_count, u32::from(u16::MAX));
        assert_eq!(name_count, 1);
        let ordinals_at = 40 + usize::from(u16::MAX) * 4 + 4;
        let last_unbiased =
            u16::from_le_bytes(bytes[ordinals_at..ordinals_at + 2].try_into().unwrap());
        assert_eq!(last_unbiased, u16::MAX - 1);

        // Negative twin: a second auto-assigned named export exhausts the 16-bit
        // PE ordinal space instead of silently reusing ordinal 65535.
        exports.push(SharedLibraryExport {
            symbol,
            name: b"overflow".to_vec(),
            ordinal: None,
        });
        let error = foreign_export_directory_bytes(&image, b"full.dll", &exports, 0x2000)
            .expect_err("65536th export must fail instead of duplicating ordinal 65535");
        assert!(
            error.message.contains("PE export ordinal space exhausted"),
            "unexpected diagnostic: {}",
            error.message
        );
    }

    #[test]
    fn export_directory_bytes_rejects_export_count_above_u16_max() {
        use super::export_directory_bytes;

        let (image, symbol) = answer_image(target::NativeTarget::windows_x64());
        let exports = vec![answer_export(symbol); usize::from(u16::MAX) + 1];
        let error = export_directory_bytes(&image, &exports, 0x2000)
            .expect_err("more than u16::MAX component exports must be rejected");
        assert!(
            error.message.contains("16-bit PE ordinal table"),
            "unexpected diagnostic: {}",
            error.message
        );
    }
}
