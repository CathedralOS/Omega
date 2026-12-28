// We emit separately loadable Mach-O `MH_DYLIB` shared components
// (`emit_macho_shared_component`) and foreign shared libraries
// (`emit_macho_foreign_shared_library`) with deterministic ULEB128 export
// tries (`LC_DYLD_EXPORTS_TRIE`) and `LC_ID_DYLIB` identities. For Omega
// shared components, we derive a content-addressed `@rpath/libomega-component-<hex>.dylib`
// install name and matching code-signature identifier from a domain-separated
// digest over the target profile and sorted `(name, slot_commitment)` pairs.
// On validation, `validate_export_trie` replays the emitted `LC_DYLD_EXPORTS_TRIE`
// interval inside `__LINKEDIT` and verifies every exported symbol resolves to
// its exact relocated offset.

// We intentionally emit only regular symbol exports pointing into emitted
// `.text` functions (or initialized `.data` objects for foreign shared
// libraries); BSS symbols, ordinal exports, re-exports, and resolver flags are
// refused. Both emission entry points return the caller's original `FinalImage`
// and export roster untouched inside the error carrier on rejection.

// Trie encoding and replay live in `exports.rs`; unit and round-trip tests
// live in `tests.rs`.

use ::wire::digest_encoder::DomainDigestEncoder;
use diagnostics::Diagnostic;
use image::{
    FinalImage, FinalImageSection, FinalImageSymbolHandle, SharedLibraryExport,
    validate_shared_library_exports,
};

use crate::dyld_linking::load_commands::MachoDylib;
use crate::emit_macho_container_contents;
use crate::isa::MachoIsa;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MachoComponentExport {
    pub symbol: FinalImageSymbolHandle, // Must name a non-empty `Function` in `.text`.
    pub name: Vec<u8>,                  // Non-empty, NUL-free exported Mach-O symbol bytes.
    pub slot_commitment: [u8; 32], // Non-zero, unique custody digest folded into the dylib install name.
}

#[derive(Debug)]
pub struct MachoSharedComponentImage {
    image: FinalImage,
    exports: Vec<MachoComponentExport>,
    contents: image::ImageBytes,
    final_text_bytes: image::ImageBytes,
}

impl MachoSharedComponentImage {
    pub const fn image(&self) -> &FinalImage {
        &self.image
    }
    pub fn exports(&self) -> &[MachoComponentExport] {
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
pub struct MachoSharedComponentEmissionError {
    image: FinalImage,
    exports: Vec<MachoComponentExport>,
    diagnostic: Diagnostic,
}

image::rejection_carrier!(
    MachoSharedComponentEmissionError;
    image: FinalImage,
    exports: Vec<MachoComponentExport>,
);

mod exports;

fn invalid(reason: &str) -> Diagnostic {
    Diagnostic::error(format!("Mach-O shared component: {reason}"))
        .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed)
}

#[derive(Debug)]
pub struct MachoForeignSharedLibraryImage {
    image: FinalImage,
    install_name: Vec<u8>,
    exports: Vec<SharedLibraryExport>,
    contents: image::ImageBytes,
    final_text_bytes: image::ImageBytes,
}

impl MachoForeignSharedLibraryImage {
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
    pub fn install_name(&self) -> &[u8] {
        &self.install_name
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
pub struct MachoForeignSharedLibraryEmissionError {
    image: FinalImage,
    install_name: Vec<u8>,
    exports: Vec<SharedLibraryExport>,
    diagnostic: Diagnostic,
}

image::rejection_carrier!(
    MachoForeignSharedLibraryEmissionError;
    image: FinalImage,
    install_name: Vec<u8>,
    exports: Vec<SharedLibraryExport>,
);

fn validate_component_exports(
    image: &FinalImage,
    exports: &[MachoComponentExport],
) -> Result<Vec<SharedLibraryExport>, Diagnostic> {
    let mut shared = Vec::with_capacity(exports.len());
    let mut names_strictly_increasing = true;
    let mut commitments_strictly_increasing = true;
    let mut prev: Option<&MachoComponentExport> = None;
    for export in exports {
        if export.name.is_empty()
            || export.name.contains(&0)
            || export.slot_commitment == [0; 32]
            || !image.symbol_table.symbols.is_valid(export.symbol)
        {
            return Err(invalid(
                "absent, duplicate or invalid selected export custody",
            ));
        }
        let symbol = image.symbol_table.symbols.get(export.symbol);
        if symbol.kind != native_object::SymbolKind::Function
            || symbol.section != FinalImageSection::Text
            || symbol.size == 0
            || symbol
                .offset
                .checked_add(symbol.size)
                .is_none_or(|end| end > image.memory.text.len())
        {
            return Err(invalid(
                "selected export is not a complete emitted text function",
            ));
        }
        if let Some(previous) = prev {
            match previous.name.cmp(&export.name) {
                std::cmp::Ordering::Less => {}
                std::cmp::Ordering::Equal => {
                    return Err(invalid(
                        "absent, duplicate or invalid selected export custody",
                    ));
                }
                std::cmp::Ordering::Greater => {
                    names_strictly_increasing = false;
                }
            }
            match previous.slot_commitment.cmp(&export.slot_commitment) {
                std::cmp::Ordering::Less => {}
                std::cmp::Ordering::Equal => {
                    return Err(invalid(
                        "absent, duplicate or invalid selected export custody",
                    ));
                }
                std::cmp::Ordering::Greater => {
                    commitments_strictly_increasing = false;
                }
            }
        }
        prev = Some(export);
        shared.push(SharedLibraryExport {
            symbol: export.symbol,
            name: export.name.clone(),
            ordinal: None,
        });
    }
    if !names_strictly_increasing {
        let mut names: Vec<&[u8]> = exports
            .iter()
            .map(|export| export.name.as_slice())
            .collect();
        names.sort_unstable();
        if names.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err(invalid(
                "absent, duplicate or invalid selected export custody",
            ));
        }
    }
    if !commitments_strictly_increasing {
        let mut commitments: Vec<&[u8; 32]> = exports
            .iter()
            .map(|export| &export.slot_commitment)
            .collect();
        commitments.sort_unstable();
        if commitments.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err(invalid(
                "absent, duplicate or invalid selected export custody",
            ));
        }
    }
    Ok(shared)
}

fn selected_addresses<'a>(
    image: &FinalImage,
    exports: &'a [SharedLibraryExport],
    text_offset: usize,
    data_offset: usize,
) -> Result<Vec<(&'a [u8], u64)>, Diagnostic> {
    validate_shared_library_exports(image, exports, false).map_err(invalid)?;
    let mut addresses = Vec::with_capacity(exports.len());
    for export in exports {
        let symbol = image.symbol_table.symbols.get(export.symbol);
        let section_offset = match symbol.section {
            FinalImageSection::Text => text_offset,
            FinalImageSection::Data => data_offset,
            FinalImageSection::Bss | FinalImageSection::None => {
                return Err(invalid(
                    "selected export is not a complete emitted text function or initialized data object",
                ));
            }
        };
        let address = section_offset
            .checked_add(symbol.offset)
            .and_then(|value| u64::try_from(value).ok())
            .ok_or_else(|| invalid("export address overflows"))?;
        addresses.push((export.name.as_slice(), address));
    }
    Ok(addresses)
}

pub(super) fn export_trie(
    image: &FinalImage,
    exports: &[SharedLibraryExport],
    text_offset: usize,
    data_offset: usize,
) -> Result<Vec<u8>, Diagnostic> {
    if exports.is_empty() {
        return Ok(Vec::new());
    }
    exports::encode(&selected_addresses(
        image,
        exports,
        text_offset,
        data_offset,
    )?)
}

pub fn emit_macho_shared_component(
    image: FinalImage,
    exports: Vec<MachoComponentExport>,
) -> Result<MachoSharedComponentImage, Box<MachoSharedComponentEmissionError>> {
    emit_macho_shared_component_for_platform(image, exports, target::MachoPlatform::Macos)
}

pub fn emit_macho_shared_component_for_platform(
    mut image: FinalImage,
    exports: Vec<MachoComponentExport>,
    platform: target::MachoPlatform,
) -> Result<MachoSharedComponentImage, Box<MachoSharedComponentEmissionError>> {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let result = (|| {
        if exports.is_empty() {
            return Err(invalid("no selected callable exports"));
        }
        let shared_exports = validate_component_exports(&image, &exports)?;
        let isa = MachoIsa::from_format(image.target.object_format, image.target.architecture)
            .ok_or_else(|| invalid("image requires an exact macOS ARM64 or x86-64 target"))?;
        if image.target != isa.native_target() {
            return Err(invalid("image target differs from its Mach-O ABI"));
        }
        let mut identity = DomainDigestEncoder::new(b"omega.macho-component-install-name.v1");
        identity.bytes(isa.target_profile(platform).target_name().as_bytes());
        if exports.is_sorted_by(|first, second| first.name <= second.name) {
            for export in &exports {
                identity.bytes(&export.name);
                identity.raw(&export.slot_commitment);
            }
        } else {
            let mut ordered: Vec<_> = exports.iter().collect();
            ordered.sort_unstable_by(|first, second| first.name.cmp(&second.name));
            for export in ordered {
                identity.bytes(&export.name);
                identity.raw(&export.slot_commitment);
            }
        }
        let digest = identity.finish();
        let mut label_bytes = [0u8; 80];
        label_bytes[..16].copy_from_slice(b"omega-component-");
        for (index, byte) in digest.into_iter().enumerate() {
            label_bytes[16 + index * 2] = HEX[usize::from(byte >> 4)];
            label_bytes[16 + index * 2 + 1] = HEX[usize::from(byte & 0x0f)];
        }
        let label = std::str::from_utf8(&label_bytes).expect("ASCII hex label");
        let mut install_bytes = Vec::with_capacity(10 + label_bytes.len() + 6);
        install_bytes.extend_from_slice(b"@rpath/lib");
        install_bytes.extend_from_slice(&label_bytes);
        install_bytes.extend_from_slice(b".dylib");
        let install_name = MachoDylib::from_install_name(install_bytes);
        image
            .with_temporary_import_thunks(|image| {
                emit_macho_container_contents(
                    image,
                    label,
                    isa,
                    platform,
                    crate::Container::Dylib(&install_name),
                    &shared_exports,
                )
            })
            .map(|emitted| (emitted.bytes, emitted.final_text_bytes))
    })();
    match result {
        Ok((contents, final_text_bytes)) => Ok(MachoSharedComponentImage {
            image,
            exports,
            contents,
            final_text_bytes,
        }),
        Err(diagnostic) => Err(Box::new(MachoSharedComponentEmissionError {
            image,
            exports,
            diagnostic,
        })),
    }
}

pub fn emit_macho_foreign_shared_library(
    image: FinalImage,
    install_name: Vec<u8>,
    exports: Vec<SharedLibraryExport>,
) -> Result<MachoForeignSharedLibraryImage, Box<MachoForeignSharedLibraryEmissionError>> {
    emit_macho_foreign_shared_library_for_platform(
        image,
        install_name,
        exports,
        target::MachoPlatform::Macos,
    )
}

pub fn emit_macho_foreign_shared_library_for_platform(
    mut image: FinalImage,
    install_name: Vec<u8>,
    exports: Vec<SharedLibraryExport>,
    platform: target::MachoPlatform,
) -> Result<MachoForeignSharedLibraryImage, Box<MachoForeignSharedLibraryEmissionError>> {
    let result = (|| {
        if install_name.is_empty() || install_name.contains(&0) {
            return Err(invalid("install name must be non-empty and NUL-free"));
        }
        validate_shared_library_exports(&image, &exports, false).map_err(invalid)?;
        let isa = MachoIsa::from_format(image.target.object_format, image.target.architecture)
            .ok_or_else(|| invalid("image requires an exact macOS ARM64 or x86-64 target"))?;
        if image.target != isa.native_target() {
            return Err(invalid("image target differs from its Mach-O ABI"));
        }
        let code_signature_id = String::from_utf8_lossy(&install_name);
        let identity = MachoDylib::from_install_name(install_name.clone());
        image
            .with_temporary_import_thunks(|image| {
                emit_macho_container_contents(
                    image,
                    &code_signature_id,
                    isa,
                    platform,
                    crate::Container::Dylib(&identity),
                    &exports,
                )
            })
            .map(|emitted| (emitted.bytes, emitted.final_text_bytes))
    })();
    match result {
        Ok((contents, final_text_bytes)) => Ok(MachoForeignSharedLibraryImage {
            image,
            install_name,
            exports,
            contents,
            final_text_bytes,
        }),
        Err(diagnostic) => Err(Box::new(MachoForeignSharedLibraryEmissionError {
            image,
            install_name,
            exports,
            diagnostic,
        })),
    }
}

pub(super) fn validate_export_trie(
    bytes: &[u8],
    image: &FinalImage,
    exports: &[SharedLibraryExport],
    text_offset: usize,
    data_offset: usize,
) -> Result<(), Diagnostic> {
    use crate::dyld_linking::loader_mapping::{region, wide, word};
    if word(bytes, 0)? != 0xfeed_facf || word(bytes, 12)? != 6 {
        return Err(invalid("export trie requires a 64-bit Mach-O MH_DYLIB"));
    }
    let commands = region(
        bytes,
        32,
        usize::try_from(word(bytes, 20)?).map_err(|_| invalid("command extent overflows"))?,
    )?;
    let mut cursor = 0usize;
    let mut selected = None;
    let mut seen_dyld_info = false;
    let mut fixup_end = None;
    let mut linkedit = None;
    let mut signature = None;
    for _ in 0..word(bytes, 16)? {
        let size = usize::try_from(word(
            commands,
            cursor
                .checked_add(4)
                .ok_or_else(|| invalid("command offset overflows"))?,
        )?)
        .map_err(|_| invalid("command size overflows"))?;
        if size < 8 || !size.is_multiple_of(8) {
            return Err(invalid("invalid command extent"));
        }
        let command = region(commands, cursor, size)?;
        match word(command, 0)? {
            0x8000_0033 => {
                if size != 16
                    || selected
                        .replace((word(command, 8)? as usize, word(command, 12)? as usize))
                        .is_some()
                {
                    return Err(invalid("duplicate or malformed export trie command"));
                }
            }
            0x8000_0022 => {
                if size != 48 || seen_dyld_info {
                    return Err(invalid("duplicate or malformed fixup command"));
                }
                seen_dyld_info = true;
                let rebase_off = word(command, 8)? as usize;
                let rebase_size = word(command, 12)? as usize;
                let bind_off = word(command, 16)? as usize;
                let bind_size = word(command, 20)? as usize;
                let rebase_end = if rebase_size > 0 {
                    rebase_off
                        .checked_add(rebase_size)
                        .ok_or_else(|| invalid("fixup extent overflows"))?
                } else {
                    0
                };
                let bind_end = if bind_size > 0 {
                    bind_off
                        .checked_add(bind_size)
                        .ok_or_else(|| invalid("fixup extent overflows"))?
                } else {
                    0
                };
                if rebase_size > 0 || bind_size > 0 {
                    fixup_end = Some(rebase_end.max(bind_end));
                }
            }
            0x19 if size >= 24 && region(command, 8, 16)? == b"__LINKEDIT\0\0\0\0\0\0" => {
                if size < 72 {
                    return Err(invalid("malformed linkedit segment"));
                }
                let linkedit_off = usize::try_from(wide(command, 40)?)
                    .map_err(|_| invalid("linkedit offset overflows"))?;
                let linkedit_size = usize::try_from(wide(command, 48)?)
                    .map_err(|_| invalid("linkedit size overflows"))?;
                let linkedit_end = linkedit_off
                    .checked_add(linkedit_size)
                    .filter(|&end| end <= bytes.len())
                    .ok_or_else(|| invalid("linkedit extent exceeds image"))?;
                if linkedit.replace((linkedit_off, linkedit_end)).is_some() {
                    return Err(invalid("duplicate linkedit segment"));
                }
            }
            0x1d => {
                if size != 16 {
                    return Err(invalid("malformed signature command"));
                }
                let code_signature_offset = word(command, 8)? as usize;
                let signature_size = word(command, 12)? as usize;
                if signature_size == 0
                    || code_signature_offset
                        .checked_add(signature_size)
                        .is_none_or(|end| end > bytes.len())
                {
                    return Err(invalid("signature extent is empty or exceeds image"));
                }
                if signature.replace(code_signature_offset).is_some() {
                    return Err(invalid("duplicate signature command"));
                }
            }
            0x19 if size >= 72 => {}
            0x2 | 0xb | 0xc | 0xd | 0xe | 0x1b | 0x32 | 0x8000_0028 => {}
            _ => return Err(invalid("unknown or malformed load command")),
        }
        cursor = cursor
            .checked_add(size)
            .ok_or_else(|| invalid("command offset overflows"))?;
    }
    if cursor != commands.len() {
        return Err(invalid("trailing load-command bytes"));
    }
    let (offset, count) = selected.ok_or_else(|| invalid("missing export trie"))?;
    let (linkedit_off, linkedit_end) =
        linkedit.ok_or_else(|| invalid("missing linkedit interval"))?;
    let start = fixup_end.unwrap_or(linkedit_off);
    let end = offset
        .checked_add(count)
        .ok_or_else(|| invalid("export extent overflows"))?;
    let signed_end = signature.ok_or_else(|| invalid("missing signature interval"))?;
    if count == 0
        || start < linkedit_off
        || signed_end > linkedit_end
        || offset < start
        || offset - start >= 8
        || !offset.is_multiple_of(8)
        || end > signed_end
        || region(bytes, start, offset - start)?
            .iter()
            .any(|byte| *byte != 0)
        || region(bytes, end, signed_end - end)?
            .iter()
            .any(|byte| *byte != 0)
    {
        return Err(invalid(
            "export trie differs from the exact closed linkedit interval",
        ));
    }
    exports::validate(
        region(bytes, offset, count)?,
        &selected_addresses(image, exports, text_offset, data_offset)?,
    )
}

#[cfg(test)]
mod tests;
