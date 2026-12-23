// We build and parse the ad-hoc Mach-O `CS_MAGIC_EMBEDDED_SIGNATURE` superblob
// (`LC_CODE_SIGNATURE`) over the finished container prefix up to `code_limit`.
// The superblob contains three big-endian blobs in fixed order:
// 1. `CodeDirectory` (v0x20400, `CS_ADHOC = 0x2`, SHA-256): header, NUL-terminated
//    signing identifier, 4-byte-aligned special slots (slot -2 = requirements
//    SHA-256, slot -1 = zeroed Info.plist slot), and one 32-byte SHA-256 digest
//    per ISA page (16 KiB on AArch64, 4 KiB on x86-64; trailing partial page
//    hashed at its exact byte length).
// 2. Empty `CS_MAGIC_REQUIREMENTS` blob (12 bytes).
// 3. Empty `CS_MAGIC_EMBEDDED_ENTITLEMENTS` blob (8 bytes), padded to 16 bytes.
//
// Scope boundary: we emit ad-hoc signatures only (no CMS/certificate chain or
// custom entitlements) and `code_signature_identifier` only parses 64-bit
// little-endian Mach-O (`MH_MAGIC_64`) images to recover the signing identifier
// while rejecting malformed load commands or out-of-bounds blob lengths.

use diagnostics::Diagnostic;
use wire::crypto::sha256::Sha256;

use crate::file_layout::layout::checked_align_to;
use crate::isa::MachoIsa;

fn code_signature_error(detail: &str) -> Diagnostic {
    Diagnostic::error(format!("Mach-O code signature: {detail}"))
        .with_refusal_kind(diagnostics::NativeRefusalKind::MachoImageEmissionFailed)
}

fn checked_u32(value: usize, label: &str) -> Result<u32, Diagnostic> {
    u32::try_from(value).map_err(|_| code_signature_error(&format!("{label} overflows u32")))
}

fn checked_u64(value: usize, label: &str) -> Result<u64, Diagnostic> {
    u64::try_from(value).map_err(|_| code_signature_error(&format!("{label} overflows u64")))
}

// Fixed size of a v0x20400 `CS_CodeDirectory` header (through `execSegFlags`):
// 9 u32s + 4 u8s + 4 u32s + 4 u64s = 88 bytes.
const CODE_DIRECTORY_HEADER_SIZE: usize = 9 * 4 + 4 + 4 * 4 + 4 * 8;

// Two negative special slots precede the page hashes: -2 (requirements) and -1 (Info.plist).
const SPECIAL_SLOT_COUNT: usize = 2;

// Precomputed SHA-256 of `requirements_blob()` (verified by unit test).
const EMPTY_REQUIREMENTS_SHA256: [u8; 32] = [
    0x98, 0x79, 0x20, 0x90, 0x4e, 0xab, 0x65, 0x0e, 0x75, 0x78, 0x8c, 0x05, 0x4a, 0xa0, 0xb0, 0x52,
    0x4e, 0x6a, 0x80, 0xbf, 0xc7, 0x1a, 0xa3, 0x2d, 0xf8, 0xd2, 0x37, 0xa6, 0x17, 0x43, 0xf9, 0x86,
];

// Precomputed SHA-256 of an all-zero 4 KiB Mach-O page (x86-64).
const ZERO_4K_PAGE_SHA256: [u8; 32] = [
    0xad, 0x7f, 0xac, 0xb2, 0x58, 0x6f, 0xc6, 0xe9, 0x66, 0xc0, 0x04, 0xd7, 0xd1, 0xd1, 0x6b, 0x02,
    0x4f, 0x58, 0x05, 0xff, 0x7c, 0xb4, 0x7c, 0x7a, 0x85, 0xda, 0xbd, 0x8b, 0x48, 0x89, 0x2c, 0xa7,
];

// Precomputed SHA-256 of an all-zero 16 KiB Mach-O page (AArch64).
const ZERO_16K_PAGE_SHA256: [u8; 32] = [
    0x4f, 0xe7, 0xb5, 0x9a, 0xf6, 0xde, 0x3b, 0x66, 0x5b, 0x67, 0x78, 0x8c, 0xc2, 0xf9, 0x98, 0x92,
    0xab, 0x82, 0x7e, 0xfa, 0xe3, 0xa4, 0x67, 0x34, 0x2b, 0x3b, 0xb4, 0xe3, 0xbc, 0x8e, 0x5b, 0xfe,
];

struct CodeSignatureLayout {
    page_count: usize,            // `ceil(code_limit / page_size)`.
    page_size: usize,             // 4096 (x86-64) or 16384 (AArch64).
    identifier_offset: usize,     // Offset from `CodeDirectory` start to NUL-terminated identifier.
    special_hash_offset: usize,   // 4-byte-aligned offset from `CodeDirectory` start to slot -2.
    hash_offset: usize,           // Offset from `CodeDirectory` start to code-page hash slot 0.
    code_directory_offset: usize, // Offset from `SuperBlob` start (36 bytes: 12-byte header + 3 * 8-byte index entries).
    code_directory_length: usize,
    requirements_offset: usize, // Offset from `SuperBlob` start to `requirements_blob()`.
    entitlements_offset: usize, // Offset from `SuperBlob` start to `empty_entitlements_blob()`.
    super_blob_length: usize,   // Unpadded logical `SuperBlob` length stored in the header.
}

impl CodeSignatureLayout {
    fn for_code_limit(
        code_limit: usize,
        identifier: &str,
        isa: MachoIsa,
    ) -> Result<Self, Diagnostic> {
        let page_size = usize::try_from(isa.page_size())
            .map_err(|_| code_signature_error("page size overflows usize"))?;
        let page_count = code_limit.div_ceil(page_size);
        let identifier_end = CODE_DIRECTORY_HEADER_SIZE
            .checked_add(identifier.len())
            .and_then(|v| v.checked_add(1))
            .ok_or_else(|| code_signature_error("identifier length overflows"))?;
        let special_hash_offset = checked_align_to(identifier_end, 4)
            .ok_or_else(|| code_signature_error("special hash offset overflows"))?;
        let hash_offset = special_hash_offset
            .checked_add(SPECIAL_SLOT_COUNT * 32)
            .ok_or_else(|| code_signature_error("hash offset overflows"))?;
        let code_directory_offset = super_blob_header_size();
        let page_hashes_len = page_count
            .checked_mul(32)
            .ok_or_else(|| code_signature_error("page hash table size overflows"))?;
        let code_directory_length = hash_offset
            .checked_add(page_hashes_len)
            .ok_or_else(|| code_signature_error("CodeDirectory length overflows"))?;
        let requirements_offset = code_directory_offset
            .checked_add(code_directory_length)
            .ok_or_else(|| code_signature_error("requirements offset overflows"))?;
        let entitlements_offset = requirements_offset
            .checked_add(requirements_blob().len())
            .ok_or_else(|| code_signature_error("entitlements offset overflows"))?;
        let super_blob_length = entitlements_offset
            .checked_add(empty_entitlements_blob().len())
            .ok_or_else(|| code_signature_error("SuperBlob length overflows"))?;
        let layout = Self {
            page_count,
            page_size,
            identifier_offset: CODE_DIRECTORY_HEADER_SIZE,
            special_hash_offset,
            hash_offset,
            code_directory_offset,
            code_directory_length,
            requirements_offset,
            entitlements_offset,
            super_blob_length,
        };
        let _ = layout.blob_length()?;
        checked_u32(code_limit, "code limit")?;
        checked_u32(layout.page_count, "page count")?;
        checked_u32(layout.hash_offset, "hash offset")?;
        checked_u32(layout.code_directory_length, "CodeDirectory length")?;
        checked_u32(layout.requirements_offset, "requirements offset")?;
        checked_u32(layout.entitlements_offset, "entitlements offset")?;
        checked_u32(layout.super_blob_length, "SuperBlob length")?;
        Ok(layout)
    }

    fn blob_length(&self) -> Result<usize, Diagnostic> {
        checked_align_to(self.super_blob_length, 16)
            .ok_or_else(|| code_signature_error("padded SuperBlob length overflows"))
    }
}

pub(super) fn code_signature_size(
    code_limit: usize,
    identifier: &str,
    isa: MachoIsa,
) -> Result<usize, Diagnostic> {
    CodeSignatureLayout::for_code_limit(code_limit, identifier, isa)?.blob_length()
}

pub(super) fn macho_ad_hoc_code_signature_for_container(
    code_bytes: &[u8],
    executable_segment_limit: usize,
    identifier: &str,
    isa: MachoIsa,
    main_binary: bool,
) -> Result<Vec<u8>, Diagnostic> {
    let code_limit = code_bytes.len();
    let layout = CodeSignatureLayout::for_code_limit(code_limit, identifier, isa)?;
    let blob_length = layout.blob_length()?;

    let mut bytes = Vec::with_capacity(blob_length);
    // SuperBlob header (12 bytes) + 3 BlobIndex entries (24 bytes):
    // slot 0 = CodeDirectory (0), slot 1 = Requirements (2), slot 2 = Entitlements (0x10000).
    let mut header = [0u8; 36 + CODE_DIRECTORY_HEADER_SIZE];
    header[0..4].copy_from_slice(&0xfade_0cc0u32.to_be_bytes());
    header[4..8]
        .copy_from_slice(&checked_u32(layout.super_blob_length, "SuperBlob size")?.to_be_bytes());
    header[8..12].copy_from_slice(&3u32.to_be_bytes());
    header[16..20].copy_from_slice(
        &checked_u32(layout.code_directory_offset, "CodeDirectory offset")?.to_be_bytes(),
    );
    header[20..24].copy_from_slice(&2u32.to_be_bytes());
    header[24..28].copy_from_slice(
        &checked_u32(layout.requirements_offset, "requirements offset")?.to_be_bytes(),
    );
    header[28..32].copy_from_slice(&0x1_0000u32.to_be_bytes());
    header[32..36].copy_from_slice(
        &checked_u32(layout.entitlements_offset, "entitlements offset")?.to_be_bytes(),
    );

    // CodeDirectory v0x20400 (`CS_MAGIC_CODEDIRECTORY = 0xfade0c02`),
    // `CS_ADHOC = 0x2`, SHA-256 (`hashSize = 32`, `hashType = 2`).
    let code_directory_start = 36usize;
    header[36..40].copy_from_slice(&0xfade_0c02u32.to_be_bytes());
    header[40..44].copy_from_slice(
        &checked_u32(layout.code_directory_length, "CodeDirectory size")?.to_be_bytes(),
    );
    header[44..48].copy_from_slice(&0x2_0400u32.to_be_bytes());
    header[48..52].copy_from_slice(&0x2u32.to_be_bytes());
    header[52..56].copy_from_slice(
        &checked_u32(layout.hash_offset, "CodeDirectory hash offset")?.to_be_bytes(),
    );
    header[56..60].copy_from_slice(
        &checked_u32(layout.identifier_offset, "CodeDirectory identifier offset")?.to_be_bytes(),
    );
    header[60..64].copy_from_slice(
        &checked_u32(SPECIAL_SLOT_COUNT, "CodeDirectory special slot count")?.to_be_bytes(),
    );
    header[64..68].copy_from_slice(
        &checked_u32(layout.page_count, "CodeDirectory page count")?.to_be_bytes(),
    );
    header[68..72]
        .copy_from_slice(&checked_u32(code_limit, "CodeDirectory code limit")?.to_be_bytes());
    header[72] = 32;
    header[73] = 2;
    header[75] = isa.code_signature_page_power();
    header[92..100]
        .copy_from_slice(&checked_u64(code_limit, "CodeDirectory code limit")?.to_be_bytes());
    header[108..116].copy_from_slice(
        &checked_u64(executable_segment_limit, "CodeDirectory exec segment limit")?.to_be_bytes(),
    );
    header[116..124].copy_from_slice(&u64::from(main_binary).to_be_bytes());
    bytes.extend_from_slice(&header);
    debug_assert_eq!(bytes.len(), code_directory_start + layout.identifier_offset);

    bytes.extend_from_slice(identifier.as_bytes());
    bytes.push(0);
    bytes.resize(code_directory_start + layout.special_hash_offset, 0);

    let requirements = requirements_blob();
    bytes.extend_from_slice(&EMPTY_REQUIREMENTS_SHA256);
    bytes.extend_from_slice(&[0u8; 32]);
    debug_assert_eq!(bytes.len(), code_directory_start + layout.hash_offset);

    let page_hashes_start = bytes.len();
    let page_hashes_len = layout.page_count * 32;
    bytes.resize(page_hashes_start + page_hashes_len, 0);
    let slots = &mut bytes[page_hashes_start..page_hashes_start + page_hashes_len];
    if worker_budget::current_workers() > 1 && layout.page_count >= 16 {
        use worker_budget::prelude::*;
        slots
            .par_chunks_mut(32)
            .zip(code_bytes.par_chunks(layout.page_size))
            .for_each(|(slot, page)| {
                slot.copy_from_slice(&sha256_macho_page(page));
            });
    } else {
        let (slot_arrays, _) = slots.as_chunks_mut::<32>();
        for (slot, page) in slot_arrays
            .iter_mut()
            .zip(code_bytes.chunks(layout.page_size))
        {
            *slot = sha256_macho_page(page);
        }
    }
    debug_assert_eq!(bytes.len(), layout.requirements_offset);

    bytes.extend_from_slice(requirements);
    debug_assert_eq!(bytes.len(), layout.entitlements_offset);
    bytes.extend_from_slice(empty_entitlements_blob());
    bytes.resize(blob_length, 0);
    Ok(bytes)
}

fn slice_is_all_zero(bytes: &[u8]) -> bool {
    let (chunks, remainder) = bytes.as_chunks::<8>();
    chunks.iter().all(|chunk| u64::from_ne_bytes(*chunk) == 0)
        && remainder.iter().all(|&byte| byte == 0)
}

// Mach-O segment alignment frequently produces full all-zero padding pages
// (especially 16 KiB pages on AArch64); checking for all-zero 8-byte words
// lets us return the precomputed digest and skip SHA-256 compression entirely.
fn sha256_macho_page(page: &[u8]) -> [u8; 32] {
    match page.len() {
        4096 if slice_is_all_zero(page) => ZERO_4K_PAGE_SHA256,
        16384 if slice_is_all_zero(page) => ZERO_16K_PAGE_SHA256,
        _ => Sha256::digest(page),
    }
}

fn super_blob_header_size() -> usize {
    12 + 3 * 8
}

fn requirements_blob() -> &'static [u8; 12] {
    b"\xfa\xde\x0c\x01\0\0\0\x0c\0\0\0\0"
}

fn empty_entitlements_blob() -> &'static [u8; 8] {
    b"\xfa\xde\x0b\x01\0\0\0\x08"
}

pub fn code_signature_identifier(bytes: &[u8]) -> Option<String> {
    fn little(bytes: &[u8], offset: usize) -> Option<u32> {
        crate::codec_bytes::u32_at(bytes, offset)
    }
    fn big(bytes: &[u8], offset: usize) -> Option<u32> {
        let end = offset.checked_add(4)?;
        Some(u32::from_be_bytes(bytes.get(offset..end)?.try_into().ok()?))
    }

    if little(bytes, 0)? != 0xfeed_facf {
        return None;
    }
    let command_count = little(bytes, 16)? as usize;
    let sizeofcmds = little(bytes, 20)? as usize;
    let commands_end = 32usize.checked_add(sizeofcmds)?;
    if commands_end > bytes.len() {
        return None;
    }
    let mut cursor = 32usize;
    let mut signature = None;
    for _ in 0..command_count {
        let command = little(bytes, cursor)?;
        let command_size = little(bytes, cursor.checked_add(4)?)? as usize;
        let end = cursor.checked_add(command_size)?;
        if command_size < 8 || !command_size.is_multiple_of(8) || end > commands_end {
            return None;
        }
        if command == 0x1d {
            if command_size < 16 {
                return None;
            }
            if signature
                .replace((
                    little(bytes, cursor + 8)? as usize,
                    little(bytes, cursor + 12)? as usize,
                ))
                .is_some()
            {
                return None;
            }
        }
        cursor = end;
    }
    if cursor != commands_end {
        return None;
    }
    let (offset, size) = signature?;
    let blob = bytes.get(offset..offset.checked_add(size)?)?;
    if big(blob, 0)? != 0xfade_0cc0 || big(blob, 8)? < 1 || big(blob, 12)? != 0 {
        return None;
    }
    let superblob_len = big(blob, 4)? as usize;
    if superblob_len < 20 || superblob_len > blob.len() {
        return None;
    }
    let blob = &blob[..superblob_len];
    let directory = blob.get(big(blob, 16)? as usize..)?;
    if big(directory, 0)? != 0xfade_0c02 {
        return None;
    }
    let directory_len = big(directory, 4)? as usize;
    if directory_len < 24 || directory_len > directory.len() {
        return None;
    }
    let directory = &directory[..directory_len];
    let identifier = directory.get(big(directory, 20)? as usize..)?;
    let end = identifier.iter().position(|byte| *byte == 0)?;
    std::str::from_utf8(&identifier[..end])
        .ok()
        .map(str::to_owned)
}

#[cfg(test)]
mod tests;
