/*
We emit Windows shared-component DLLs (`IMAGE_FILE_DLL`) by appending a
sorted PE export directory (`IMAGE_EXPORT_DIRECTORY`) after the `.rdata` import
table while retaining the source `FinalImage` and export roster on both success
and rejection.
*/

use diagnostics::Diagnostic;
use image::{FinalImage, FinalImageSection, FinalImageSymbolHandle};
use native_object::SymbolKind;

use crate::bytes::{write_u16_at, write_u32_at};
use crate::constants::TEXT_RVA;
use crate::{PeImageKind, emit_pe};

const COMPONENT_DIRECTORY_NAME: &[u8] = b"omega-component.dll\0";

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PeComponentExport {
    pub symbol: FinalImageSymbolHandle,
    pub name: Vec<u8>,
    pub slot_commitment: [u8; 32],
}

#[derive(Debug)]
pub struct PeSharedComponentImage {
    image: FinalImage,
    exports: Vec<PeComponentExport>,
    contents: Vec<u8>,
    final_text_bytes: Vec<u8>,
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
    image: FinalImage,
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
    match emit_pe(
        image.clone(),
        3,
        PeImageKind::SharedComponent {
            exports: exports.clone(),
        },
    ) {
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
    let mut order: Vec<usize> = (0..exports.len()).collect();
    order.sort_by(|&left, &right| exports[left].name.cmp(&exports[right].name));
    for (position, &index) in order.iter().enumerate() {
        let export = &exports[index];
        if export.name.is_empty()
            || export.name.contains(&0)
            || export.slot_commitment == [0; 32]
            || order[..position]
                .iter()
                .any(|&prior| exports[prior].name == export.name)
            || exports
                .iter()
                .filter(|prior| prior.slot_commitment == export.slot_commitment)
                .count()
                != 1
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
    let mut bytes = Vec::with_capacity(strings_at + COMPONENT_DIRECTORY_NAME.len());
    bytes.resize(strings_at, 0);
    let mut name_offsets = Vec::with_capacity(exports.len());
    for &index in &order {
        name_offsets.push(bytes.len());
        bytes.extend_from_slice(&exports[index].name);
        bytes.push(0);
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

    for (sorted, &index) in order.iter().enumerate() {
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
        let name_rva = directory_rva_of(directory_rva, name_offsets[sorted])?;
        write_u32_at(&mut bytes, names_at + sorted * 4, name_rva);
        write_u16_at(
            &mut bytes,
            ordinals_at + sorted * 2,
            u16::try_from(sorted).expect("export count fits"),
        );
    }
    directory_rva_of(directory_rva, bytes.len())?;
    Ok(bytes)
}

pub(crate) fn export_directory_bytes_raw(
    dll_name: &[u8],
    entries: &[(Vec<u8>, u32)],
    directory_rva: u32,
) -> Result<(Vec<u8>, Option<usize>), Diagnostic> {
    if entries.is_empty() {
        return Err(Diagnostic::error("plugin DLL has no exports"));
    }
    let mut order: Vec<usize> = (0..entries.len()).collect();
    order.sort_by(|&left, &right| entries[left].0.cmp(&entries[right].0));
    let count = u32::try_from(entries.len())
        .map_err(|_| Diagnostic::error("plugin DLL export count overflows"))?;
    let functions_at = 40usize;
    let names_at = functions_at + entries.len() * 4;
    let ordinals_at = names_at + entries.len() * 4;
    let strings_at = ordinals_at + entries.len() * 2;
    let mut bytes = Vec::with_capacity(strings_at + dll_name.len() + 1);
    bytes.resize(strings_at, 0);
    let mut name_offsets = Vec::with_capacity(entries.len());
    for &index in &order {
        name_offsets.push(bytes.len());
        bytes.extend_from_slice(&entries[index].0);
        bytes.push(0);
    }
    let dll_name_at = bytes.len();
    bytes.extend_from_slice(dll_name);
    bytes.push(0);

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

    let mut omglob_patch_offset = None;
    for (sorted, &index) in order.iter().enumerate() {
        let entry_offset = functions_at + sorted * 4;
        if entries[index].0.as_slice() == b"__omega_globals" {
            omglob_patch_offset = Some(entry_offset);
        }
        write_u32_at(&mut bytes, entry_offset, entries[index].1);
        let name_rva = directory_rva_of(directory_rva, name_offsets[sorted])?;
        write_u32_at(&mut bytes, names_at + sorted * 4, name_rva);
        write_u16_at(
            &mut bytes,
            ordinals_at + sorted * 2,
            u16::try_from(sorted).expect("export count fits"),
        );
    }
    directory_rva_of(directory_rva, bytes.len())?;
    Ok((bytes, omglob_patch_offset))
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
}
