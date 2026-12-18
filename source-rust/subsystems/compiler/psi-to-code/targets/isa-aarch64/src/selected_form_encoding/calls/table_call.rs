// Encodes and validates indirect AArch64 table-call forms that load a function
// pointer from `[base + u32_offset]` via scratch register `x17` and `blr x17`.

use super::super::{
    Aarch64SelectedFormEncodingError as Error, Aarch64SelectedFormFootprint as Footprint,
    ValidatedAarch64SelectedFormEncoding as Encoded, enc,
};
use register_model::{RegisterOperandAccess, RegisterViewId, views_with_access};
use selected_instructions::{MachineAlternativeKey, SelectedNormalizedForeignCall};
use target_aarch64::form_effects::table_call::table_address;

pub fn encode_aarch64_selected_table_call_form(
    record: &SelectedNormalizedForeignCall,
    alternative: MachineAlternativeKey,
    views: &[RegisterViewId],
    accesses: &[RegisterOperandAccess],
) -> Result<Encoded, Error> {
    let (base, offset) = table_address(record).ok_or(Error::EncodedFormMismatch)?;
    // Fixed 20-byte indirect call: load 32-bit offset into `x17`, add `base`,
    // dereference `[x17]`, and branch-with-link.
    let bytes = enc::words_to_bytes_20([
        enc::movz(17, offset as u16, 0),
        enc::movk(17, (offset >> 16) as u16, 1),
        enc::rrr(0x8b00_0000, 17, base, 17), // add x17, base, x17
        0xf940_0231,                         // ldr x17, [x17]
        0xd63f_0220,                         // blr x17
    ]);
    validate_aarch64_selected_table_call_form(record, alternative, views, accesses, &bytes)
}

pub fn validate_aarch64_selected_table_call_form(
    record: &SelectedNormalizedForeignCall,
    alternative: MachineAlternativeKey,
    views: &[RegisterViewId],
    accesses: &[RegisterOperandAccess],
    bytes: &[u8],
) -> Result<Encoded, Error> {
    let effects = target_aarch64::inspection::selected_table_call_effects(
        record,
        alternative,
        views,
        accesses,
        bytes,
    )
    .ok_or(Error::EncodedFormMismatch)?;
    Ok(Encoded {
        bytes: bytes.to_vec(),
        footprint: Footprint {
            register_reads: views_with_access(views, accesses, RegisterOperandAccess::Use),
            register_writes: views_with_access(views, accesses, RegisterOperandAccess::Def),
            writes_nzcv: true,
            encoded: effects,
        },
    })
}
