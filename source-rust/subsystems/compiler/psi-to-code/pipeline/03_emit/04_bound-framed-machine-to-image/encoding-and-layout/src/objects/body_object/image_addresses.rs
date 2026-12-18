// Translates architecture-specific `ImageAddressFields` into `.text` relocation
// records (single 32-bit PC-relative on x86-64; ADRP page-21 plus ADD page-offset-12
// pair on AArch64).

use super::{Error, host};
use crate::{ObjectSymbolHandle, RelocationKind, RelocationOrigin, RelocationRecord, SectionKind};
use machine_code::ImageAddressFields;
pub(super) fn push_records(
    out: &mut Vec<RelocationRecord>,
    fields: ImageAddressFields,
    origin: RelocationOrigin,
    destination: ObjectSymbolHandle,
    addend: i64,
) -> Result<(), Error> {
    let record = |offset, kind| -> Result<RelocationRecord, Error> {
        Ok(RelocationRecord {
            origin,
            section: SectionKind::Text,
            offset: host(offset)?,
            byte_width: 4,
            symbol_handle: destination,
            addend,
            kind,
        })
    };
    match fields {
        ImageAddressFields::X86_64Relative32 { patch_offset } => {
            out.push(record(patch_offset, RelocationKind::X86_64Relative32)?);
        }
        ImageAddressFields::Aarch64PageAddress {
            page_patch_offset,
            page_offset_patch_offset,
        } => {
            out.push(record(page_patch_offset, RelocationKind::Aarch64Page21)?);
            out.push(record(
                page_offset_patch_offset,
                RelocationKind::Aarch64PageOffset12,
            )?);
        }
    }
    Ok(())
}
