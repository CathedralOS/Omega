// AArch64 `PSTATE.DIT` (`FEAT_DIT`) and speculation barrier (`FEAT_SB`)
// instruction encoders and stack-slot entry/restoration sequences.
//
// Mirrors `floating_control.rs`: uses caller-clobbered `x9` for the saved
// `DIT` system register value and `x16` for multi-step stack addressing past
// the 32,760-byte scaled 12-bit `ldr`/`str` reach. Unlike `FPCR`, restoring
// `PSTATE.DIT` writes back the exact saved register unconditionally (`msr DIT, x9`)
// with zero secret-dependent control flow.

use diagnostics::Diagnostic;

use crate::immediate_offset::{ADD_IMMEDIATE, append_page_step_bytes, page_step_word_count_for};

const SCRATCH_REGISTER: u32 = 9;
pub(crate) const SAVE_ADDRESS_REGISTER: u8 = 16;

/// `mrs Xt, DIT` base word (`op0=3, op1=3, CRn=4, CRm=2, op2=5`).
pub const MRS_DIT_BASE: u32 = 0xd53b_42a0;
/// `msr DIT, Xt` base word (`op0=3, op1=3, CRn=4, CRm=2, op2=5`).
pub const MSR_DIT_REG_BASE: u32 = 0xd51b_42a0;
/// `msr DIT, #1` (`PSTATE.DIT = 1`).
pub const MSR_DIT_IMM1: u32 = 0xd503_415f;
/// `msr DIT, #0` (`PSTATE.DIT = 0`, never emitted by automatic lowering;
/// retained for decoder and negative-verifier coverage).
pub const MSR_DIT_IMM0: u32 = 0xd503_405f;
/// `sb` (Speculation Barrier, `FEAT_SB`).
pub const SB_BARRIER: u32 = 0xd503_30ff;

const MRS_DIT_X9: u32 = MRS_DIT_BASE | SCRATCH_REGISTER;
const MSR_DIT_X9: u32 = MSR_DIT_REG_BASE | SCRATCH_REGISTER;
const STR_X9: u32 = 0xf900_0000 | SCRATCH_REGISTER;
const LDR_X9: u32 = 0xf940_0000 | SCRATCH_REGISTER;

/// Maximum byte width of `encode_enter_dit_to_sp_displacement` (including
/// worst-case multi-page `x16` stack addressing up to `u32::MAX - 7`).
pub const MAX_DIT_ENTER_SEQUENCE_BYTES: u16 = 32;
/// Maximum byte width of `encode_restore_dit_from_sp_displacement`.
pub const MAX_DIT_RESTORE_SEQUENCE_BYTES: u16 = 24;

/// Encode `mrs Xt, DIT` for general-purpose register `x0..=x30`.
pub fn encode_mrs_dit(rt: u8) -> Result<u32, Diagnostic> {
    if rt > 30 {
        return Err(Diagnostic::error(format!(
            "AArch64 `mrs Xt, DIT` destination register `x{rt}` is out of range (expected x0..=x30)"
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSequenceEncodingFailed));
    }
    Ok(MRS_DIT_BASE | u32::from(rt))
}

/// Encode `msr DIT, Xt` for general-purpose register `x0..=x30`.
pub fn encode_msr_dit_reg(rt: u8) -> Result<u32, Diagnostic> {
    if rt > 30 {
        return Err(Diagnostic::error(format!(
            "AArch64 `msr DIT, Xt` source register `x{rt}` is out of range (expected x0..=x30)"
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSequenceEncodingFailed));
    }
    Ok(MSR_DIT_REG_BASE | u32::from(rt))
}

const fn stack_access_word_count(address: u8, byte_offset: u32) -> usize {
    if byte_offset / 8 <= 0xfff {
        1
    } else {
        (page_step_word_count_for(address, 31, (byte_offset >> 12) as u64) as usize) + 1
    }
}

/// Encode `mrs x9, DIT; str x9, [sp, #byte_offset]; msr DIT, #1; sb`.
///
/// Preserves the exact incoming `PSTATE.DIT` value in the 8-byte aligned frame
/// slot at `[sp, #byte_offset]`, enables `PSTATE.DIT = 1`, and completes
/// synchronization with `sb`.
pub fn encode_enter_dit_to_sp_displacement(byte_offset: u32) -> Result<Vec<u8>, Diagnostic> {
    if !byte_offset.is_multiple_of(8) {
        return Err(Diagnostic::error(format!(
            "AArch64 DIT stack displacement `{byte_offset}` is not eight-byte aligned"
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSequenceEncodingFailed));
    }
    let mut bytes =
        Vec::with_capacity((3 + stack_access_word_count(SAVE_ADDRESS_REGISTER, byte_offset)) * 4);
    bytes.extend_from_slice(&MRS_DIT_X9.to_le_bytes());
    append_stack_access_bytes(&mut bytes, STR_X9, SAVE_ADDRESS_REGISTER, byte_offset);
    bytes.extend_from_slice(&MSR_DIT_IMM1.to_le_bytes());
    bytes.extend_from_slice(&SB_BARRIER.to_le_bytes());
    Ok(bytes)
}

/// Encode `ldr x9, [sp, #byte_offset]; msr DIT, x9`.
///
/// Unconditionally restores the exact saved incoming `PSTATE.DIT` value from
/// `[sp, #byte_offset]` without introducing any branches.
pub fn encode_restore_dit_from_sp_displacement(byte_offset: u32) -> Result<Vec<u8>, Diagnostic> {
    if !byte_offset.is_multiple_of(8) {
        return Err(Diagnostic::error(format!(
            "AArch64 DIT stack displacement `{byte_offset}` is not eight-byte aligned"
        ))
        .with_refusal_kind(diagnostics::NativeRefusalKind::TargetSequenceEncodingFailed));
    }
    let mut bytes =
        Vec::with_capacity((1 + stack_access_word_count(SCRATCH_REGISTER as u8, byte_offset)) * 4);
    append_stack_access_bytes(&mut bytes, LDR_X9, SCRATCH_REGISTER as u8, byte_offset);
    bytes.extend_from_slice(&MSR_DIT_X9.to_le_bytes());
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
    use super::{
        MAX_DIT_ENTER_SEQUENCE_BYTES, MAX_DIT_RESTORE_SEQUENCE_BYTES, MSR_DIT_IMM0, MSR_DIT_IMM1,
        SB_BARRIER, encode_enter_dit_to_sp_displacement, encode_mrs_dit, encode_msr_dit_reg,
        encode_restore_dit_from_sp_displacement,
    };

    fn words(bytes: Vec<u8>) -> Vec<u32> {
        bytes
            .as_chunks::<4>()
            .0
            .iter()
            .map(|word| u32::from_le_bytes(*word))
            .collect()
    }

    #[test]
    fn dit_register_and_barrier_words_match_arm_architecture_encodings() {
        assert_eq!(encode_mrs_dit(9).unwrap(), 0xd53b_42a9);
        assert_eq!(encode_msr_dit_reg(9).unwrap(), 0xd51b_42a9);
        assert_eq!(encode_mrs_dit(0).unwrap(), 0xd53b_42a0);
        assert_eq!(encode_msr_dit_reg(30).unwrap(), 0xd51b_42be);
        assert!(encode_mrs_dit(31).is_err());
        assert!(encode_msr_dit_reg(31).is_err());
        assert_eq!(MSR_DIT_IMM1, 0xd503_415f);
        assert_eq!(MSR_DIT_IMM0, 0xd503_405f);
        assert_eq!(SB_BARRIER, 0xd503_30ff);
    }

    #[test]
    fn dit_enter_and_restore_use_exact_words_and_reach_large_frames() {
        assert_eq!(
            words(encode_enter_dit_to_sp_displacement(24).unwrap()),
            [0xd53b_42a9, 0xf900_0fe9, 0xd503_415f, 0xd503_30ff]
        );
        assert_eq!(
            words(encode_restore_dit_from_sp_displacement(24).unwrap()),
            [0xf940_0fe9, 0xd51b_42a9]
        );
        assert!(encode_enter_dit_to_sp_displacement(0).is_ok());
        assert!(encode_restore_dit_from_sp_displacement(32_760).is_ok());
        assert!(encode_enter_dit_to_sp_displacement(4).is_err());
        assert!(encode_restore_dit_from_sp_displacement(4).is_err());

        // Large displacement past 32,760 bytes uses page-step addressing via x16/x9.
        assert_eq!(
            words(encode_enter_dit_to_sp_displacement(65_544).unwrap()),
            [
                0xd53b_42a9,
                0x9140_43f0,
                0xf900_0609,
                0xd503_415f,
                0xd503_30ff
            ]
        );
        assert_eq!(
            words(encode_restore_dit_from_sp_displacement(65_544).unwrap()),
            [0x9140_43e9, 0xf940_0529, 0xd51b_42a9]
        );
        assert!(
            encode_enter_dit_to_sp_displacement(u32::MAX - 7)
                .unwrap()
                .len()
                <= usize::from(MAX_DIT_ENTER_SEQUENCE_BYTES)
        );
        assert!(
            encode_restore_dit_from_sp_displacement(u32::MAX - 7)
                .unwrap()
                .len()
                <= usize::from(MAX_DIT_RESTORE_SEQUENCE_BYTES)
        );
    }

    #[test]
    fn dit_call_wrap_decoder_round_trips_small_and_large_slots_and_rejects_tampering() {
        for slot in [0u32, 24, 32_760, 32_768, 65_544, 0x0123_4560] {
            let restore = encode_restore_dit_from_sp_displacement(slot).unwrap();
            let reenter = encode_enter_dit_to_sp_displacement(slot).unwrap();
            assert_eq!(
                target_aarch64::inspection::timing_control_call_wrap_slot(&restore, &reenter),
                Some(slot),
                "expected canonical DIT wrap slot {slot} to decode"
            );
        }
        let restore_24 = encode_restore_dit_from_sp_displacement(24).unwrap();
        let reenter_32 = encode_enter_dit_to_sp_displacement(32).unwrap();
        assert_eq!(
            target_aarch64::inspection::timing_control_call_wrap_slot(&restore_24, &reenter_32),
            None,
            "mismatched restore/reenter stack slots must reject"
        );
        let mut bad_restore = restore_24;
        bad_restore[4..8].copy_from_slice(&MSR_DIT_IMM0.to_le_bytes());
        let reenter_24 = encode_enter_dit_to_sp_displacement(24).unwrap();
        assert_eq!(
            target_aarch64::inspection::timing_control_call_wrap_slot(&bad_restore, &reenter_24),
            None,
            "tampered msr DIT, #0 restore must reject"
        );
    }
}
