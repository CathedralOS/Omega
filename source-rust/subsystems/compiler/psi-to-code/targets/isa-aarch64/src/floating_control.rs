// AArch64 `FPCR` save and restore sequences around returning foreign calls,
// using caller-clobbered `x9` for the register value and `x16` for multi-step
// stack addressing past the 32,760-byte scaled 12-bit `ldr`/`str` reach.

use diagnostics::Diagnostic;

use crate::immediate_offset::{ADD_IMMEDIATE, append_page_step_bytes, page_step_word_count_for};

const SCRATCH_REGISTER: u32 = 9;
pub(crate) const SAVE_ADDRESS_REGISTER: u8 = 16;
const MRS_FPCR_X9: u32 = 0xd53b_4400 | SCRATCH_REGISTER;
const MRS_FPCR_X16: u32 = 0xd53b_4400 | (SAVE_ADDRESS_REGISTER as u32);
// Writing `FPCR` (`msr fpcr, x9`) is a serializing pipeline stall on AArch64
// cores even when the value did not change. We compare the live `FPCR` against
// the saved copy with `eor` + `cbz` (which leaves `NZCV` untouched) so the
// common unchanged path skips the `msr`.
const EOR_X16_X16_X9: u32 = 0xca00_0000
    | (SCRATCH_REGISTER << 16)
    | ((SAVE_ADDRESS_REGISTER as u32) << 5)
    | (SAVE_ADDRESS_REGISTER as u32);
const CBZ_X16_SKIP_MSR: u32 = 0xb400_0040 | (SAVE_ADDRESS_REGISTER as u32);
const MSR_FPCR_X9: u32 = 0xd51b_4400 | SCRATCH_REGISTER;
const STR_X9: u32 = 0xf900_0000 | SCRATCH_REGISTER;
const LDR_X9: u32 = 0xf940_0000 | SCRATCH_REGISTER;

const fn stack_access_word_count(address: u8, byte_offset: u32) -> usize {
    if byte_offset / 8 <= 0xfff {
        1
    } else {
        (page_step_word_count_for(address, 31, (byte_offset >> 12) as u64) as usize) + 1
    }
}

pub fn encode_save_fpcr_to_sp_displacement(byte_offset: u32) -> Result<Vec<u8>, Diagnostic> {
    if !byte_offset.is_multiple_of(8) {
        return Err(Diagnostic::error(format!(
            "AArch64 FPCR stack displacement `{byte_offset}` is not eight-byte aligned"
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSequenceEncodingFailed));
    }
    let mut bytes =
        Vec::with_capacity((1 + stack_access_word_count(SAVE_ADDRESS_REGISTER, byte_offset)) * 4);
    bytes.extend_from_slice(&MRS_FPCR_X9.to_le_bytes());
    append_stack_access_bytes(&mut bytes, STR_X9, SAVE_ADDRESS_REGISTER, byte_offset);
    Ok(bytes)
}

pub fn encode_restore_fpcr_from_sp_displacement(byte_offset: u32) -> Result<Vec<u8>, Diagnostic> {
    if !byte_offset.is_multiple_of(8) {
        return Err(Diagnostic::error(format!(
            "AArch64 FPCR stack displacement `{byte_offset}` is not eight-byte aligned"
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSequenceEncodingFailed));
    }
    let mut bytes =
        Vec::with_capacity((stack_access_word_count(SCRATCH_REGISTER as u8, byte_offset) + 4) * 4);
    append_stack_access_bytes(&mut bytes, LDR_X9, SCRATCH_REGISTER as u8, byte_offset);
    bytes.extend_from_slice(&MRS_FPCR_X16.to_le_bytes());
    bytes.extend_from_slice(&EOR_X16_X16_X9.to_le_bytes());
    bytes.extend_from_slice(&CBZ_X16_SKIP_MSR.to_le_bytes());
    bytes.extend_from_slice(&MSR_FPCR_X9.to_le_bytes());
    Ok(bytes)
}

fn append_stack_access_bytes(bytes: &mut Vec<u8>, access: u32, address: u8, byte_offset: u32) {
    if byte_offset / 8 <= 0xfff {
        let word = access | ((byte_offset / 8) << 10) | (31 << 5);
        bytes.extend_from_slice(&word.to_le_bytes());
        return;
    }
    append_page_step_bytes(
        bytes,
        ADD_IMMEDIATE,
        address,
        31,
        u64::from(byte_offset >> 12),
    );
    let word = access | (((byte_offset & 4095) / 8) << 10) | (u32::from(address) << 5);
    bytes.extend_from_slice(&word.to_le_bytes());
}

#[cfg(test)]
mod tests {
    use super::{encode_restore_fpcr_from_sp_displacement, encode_save_fpcr_to_sp_displacement};

    #[test]
    fn fpcr_save_and_restore_use_exact_system_register_and_stack_words() {
        assert_eq!(
            encode_save_fpcr_to_sp_displacement(24).unwrap(),
            [0x09, 0x44, 0x3b, 0xd5, 0xe9, 0x0f, 0x00, 0xf9]
        );
        assert_eq!(
            encode_restore_fpcr_from_sp_displacement(24).unwrap(),
            [
                0xe9, 0x0f, 0x40, 0xf9, 0x10, 0x44, 0x3b, 0xd5, 0x10, 0x02, 0x09, 0xca, 0x50, 0x00,
                0x00, 0xb4, 0x09, 0x44, 0x1b, 0xd5
            ]
        );
    }

    #[test]
    fn fpcr_stack_displacement_is_aligned_and_reaches_past_the_immediate() {
        assert!(encode_save_fpcr_to_sp_displacement(0).is_ok());
        assert!(encode_restore_fpcr_from_sp_displacement(32_760).is_ok());
        assert!(encode_save_fpcr_to_sp_displacement(4).is_err());
        let words = |bytes: Vec<u8>| {
            bytes
                .as_chunks::<4>()
                .0
                .iter()
                .map(|word| u32::from_le_bytes(*word))
                .collect::<Vec<_>>()
        };
        assert_eq!(
            words(encode_save_fpcr_to_sp_displacement(65_544).unwrap()),
            [0xd53b_4409, 0x9140_43f0, 0xf900_0609]
        );
        assert_eq!(
            words(encode_restore_fpcr_from_sp_displacement(65_544).unwrap()),
            [
                0x9140_43e9,
                0xf940_0529,
                0xd53b_4410,
                0xca09_0210,
                0xb400_0050,
                0xd51b_4409
            ]
        );
        assert_eq!(
            encode_restore_fpcr_from_sp_displacement(u32::MAX - 7)
                .unwrap()
                .len(),
            usize::from(target_aarch64::form_effects::MAX_FPCR_SEQUENCE_BYTES)
        );
    }
}
