//! Independent linear-time single-pass `aarch64` instruction decoder.
//!
//! Fixed 4-byte little-endian instruction words; fails closed on misaligned slices,
//! `udf` (`0x0000_0000`), or unrecognized encodings.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

pub const AARCH64_REG_SP_OR_ZR: u8 = 31;
pub const AARCH64_REG_LR: u8 = 30;
pub const AARCH64_REG_FP: u8 = 29;

#[inline]
pub const fn xreg_bit(register: u8) -> u32 {
    if register < 31 { 1u32 << register } else { 0 }
}

#[inline]
pub const fn vreg_bit(register: u8) -> u32 {
    1u32 << (register & 31)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Aarch64DecodeError {
    TruncatedWord,
    UnknownEncoding(u32),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Aarch64InsnKind {
    Nop,
    Trap,
    StackAdjust { delta: i32 },
    StackProbeTouch,
    SaveCalleeRegs { gpr_mask: u32, vec_mask: u32 },
    RestoreCalleeRegs { gpr_mask: u32, vec_mask: u32 },
    Move,
    Alu,
    Load,
    Store,
    VectorOrFloat,
    BranchRel,
    CondBranchRel,
    BranchIndirect,
    CallRel,
    CallIndirect,
    Return,
    SystemOrBarrier,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Aarch64TimingStateOp {
    /// `mrs Xt, DIT` (`0xd53b_42a0 | rt`)
    ReadDit { rt: u8 },
    /// `msr DIT, #1` (`0xd503_415f`)
    EnableDitImm1,
    /// `msr DIT, #0` (`0xd503_405f`)
    ClearDitImm0,
    /// `msr DIT, Xt` (`0xd51b_42a0 | rt`)
    RestoreDit { rt: u8 },
    /// `sb` (`0xd503_30ff`)
    SpeculationBarrier,
}

/// Decodes AArch64 checked processor timing-state instructions (`FEAT_DIT` and `FEAT_SB`).
pub const fn decode_aarch64_timing_state_op(word: u32) -> Option<Aarch64TimingStateOp> {
    if word == 0xd503_415f {
        return Some(Aarch64TimingStateOp::EnableDitImm1);
    }
    if word == 0xd503_405f {
        return Some(Aarch64TimingStateOp::ClearDitImm0);
    }
    if word == 0xd503_30ff {
        return Some(Aarch64TimingStateOp::SpeculationBarrier);
    }
    if (word & 0xffff_ffe0) == 0xd53b_42a0 {
        let rt = (word & 31) as u8;
        if rt <= 30 {
            return Some(Aarch64TimingStateOp::ReadDit { rt });
        }
    }
    if (word & 0xffff_ffe0) == 0xd51b_42a0 {
        let rt = (word & 31) as u8;
        if rt <= 30 {
            return Some(Aarch64TimingStateOp::RestoreDit { rt });
        }
    }
    None
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DecodedAarch64Insn {
    pub kind: Aarch64InsnKind,
    pub gpr_reads: u32,
    pub gpr_writes: u32,
    pub vec_reads: u32,
    pub vec_writes: u32,
    pub stack_delta: i32,
    pub rel_branch_target: Option<i32>,
}

fn sign_extend(value: u32, bits: u32) -> i32 {
    let shift = 32 - bits;
    ((value << shift) as i32) >> shift
}

pub fn decode_aarch64_word(bytes: &[u8]) -> Result<DecodedAarch64Insn, Aarch64DecodeError> {
    let slice = bytes.get(0..4).ok_or(Aarch64DecodeError::TruncatedWord)?;
    let word = u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]);

    if word == 0 {
        return Err(Aarch64DecodeError::UnknownEncoding(word));
    }
    if word == 0xd503_201f {
        return Ok(DecodedAarch64Insn {
            kind: Aarch64InsnKind::Nop,
            gpr_reads: 0,
            gpr_writes: 0,
            vec_reads: 0,
            vec_writes: 0,
            stack_delta: 0,
            rel_branch_target: None,
        });
    }
    // `brk #imm16`
    if (word & 0xffe0_001f) == 0xd420_0000 {
        return Ok(DecodedAarch64Insn {
            kind: Aarch64InsnKind::Trap,
            gpr_reads: 0,
            gpr_writes: 0,
            vec_reads: 0,
            vec_writes: 0,
            stack_delta: 0,
            rel_branch_target: None,
        });
    }
    // `ldr xzr, [sp]` stack probe touch (`0xf940_03ff`)
    if word == 0xf940_03ff {
        return Ok(DecodedAarch64Insn {
            kind: Aarch64InsnKind::StackProbeTouch,
            gpr_reads: 0,
            gpr_writes: 0,
            vec_reads: 0,
            vec_writes: 0,
            stack_delta: 0,
            rel_branch_target: None,
        });
    }
    // `ret [xn]`
    if (word & 0xffff_fc1f) == 0xd65f_0000 {
        let rn = ((word >> 5) & 31) as u8;
        return Ok(DecodedAarch64Insn {
            kind: Aarch64InsnKind::Return,
            gpr_reads: xreg_bit(rn),
            gpr_writes: 0,
            vec_reads: 0,
            vec_writes: 0,
            stack_delta: 0,
            rel_branch_target: None,
        });
    }
    // `br xn` / `blr xn`
    if (word & 0xffff_fc1f) == 0xd61f_0000 {
        let rn = ((word >> 5) & 31) as u8;
        return Ok(DecodedAarch64Insn {
            kind: Aarch64InsnKind::BranchIndirect,
            gpr_reads: xreg_bit(rn),
            gpr_writes: 0,
            vec_reads: 0,
            vec_writes: 0,
            stack_delta: 0,
            rel_branch_target: None,
        });
    }
    if (word & 0xffff_fc1f) == 0xd63f_0000 {
        let rn = ((word >> 5) & 31) as u8;
        return Ok(DecodedAarch64Insn {
            kind: Aarch64InsnKind::CallIndirect,
            gpr_reads: xreg_bit(rn),
            gpr_writes: xreg_bit(AARCH64_REG_LR),
            vec_reads: 0,
            vec_writes: 0,
            stack_delta: 0,
            rel_branch_target: None,
        });
    }
    // `b imm26` / `bl imm26`
    if (word & 0x7c00_0000) == 0x1400_0000 {
        let is_link = (word & 0x8000_0000) != 0;
        let offset = sign_extend(word & 0x03ff_ffff, 26) * 4;
        return Ok(DecodedAarch64Insn {
            kind: if is_link {
                Aarch64InsnKind::CallRel
            } else {
                Aarch64InsnKind::BranchRel
            },
            gpr_reads: 0,
            gpr_writes: if is_link { xreg_bit(AARCH64_REG_LR) } else { 0 },
            vec_reads: 0,
            vec_writes: 0,
            stack_delta: 0,
            rel_branch_target: Some(offset),
        });
    }
    // `b.cond imm19`
    if (word & 0xff00_0010) == 0x5400_0000 {
        let offset = sign_extend((word >> 5) & 0x7ffff, 19) * 4;
        return Ok(DecodedAarch64Insn {
            kind: Aarch64InsnKind::CondBranchRel,
            gpr_reads: 0,
            gpr_writes: 0,
            vec_reads: 0,
            vec_writes: 0,
            stack_delta: 0,
            rel_branch_target: Some(offset),
        });
    }
    // `cbz` / `cbnz`
    if (word & 0x7e00_0000) == 0x3400_0000 {
        let rt = (word & 31) as u8;
        let offset = sign_extend((word >> 5) & 0x7ffff, 19) * 4;
        return Ok(DecodedAarch64Insn {
            kind: Aarch64InsnKind::CondBranchRel,
            gpr_reads: xreg_bit(rt),
            gpr_writes: 0,
            vec_reads: 0,
            vec_writes: 0,
            stack_delta: 0,
            rel_branch_target: Some(offset),
        });
    }
    // `tbz` / `tbnz`
    if (word & 0x7e00_0000) == 0x3600_0000 {
        let rt = (word & 31) as u8;
        let offset = sign_extend((word >> 5) & 0x3fff, 14) * 4;
        return Ok(DecodedAarch64Insn {
            kind: Aarch64InsnKind::CondBranchRel,
            gpr_reads: xreg_bit(rt),
            gpr_writes: 0,
            vec_reads: 0,
            vec_writes: 0,
            stack_delta: 0,
            rel_branch_target: Some(offset),
        });
    }
    // `add/sub (immediate)` 32/64-bit (`op0 = 100x` -> bits 28..24 = `10001`)
    if (word & 0x1f80_0000) == 0x1100_0000 {
        let is_sub = (word & 0x4000_0000) != 0;
        let sets_flags = (word & 0x2000_0000) != 0;
        let shift12 = ((word >> 22) & 1) != 0;
        let imm12 = ((word >> 10) & 0xfff) as i32;
        let imm = if shift12 { imm12 << 12 } else { imm12 };
        let rn = ((word >> 5) & 31) as u8;
        let rd = (word & 31) as u8;
        if !sets_flags && rn == AARCH64_REG_SP_OR_ZR && rd == AARCH64_REG_SP_OR_ZR {
            let delta = if is_sub { -imm } else { imm };
            return Ok(DecodedAarch64Insn {
                kind: Aarch64InsnKind::StackAdjust { delta },
                gpr_reads: 0,
                gpr_writes: 0,
                vec_reads: 0,
                vec_writes: 0,
                stack_delta: delta,
                rel_branch_target: None,
            });
        }
        return Ok(DecodedAarch64Insn {
            kind: Aarch64InsnKind::Alu,
            gpr_reads: xreg_bit(rn),
            gpr_writes: if sets_flags && rd == AARCH64_REG_SP_OR_ZR {
                0
            } else {
                xreg_bit(rd)
            },
            vec_reads: 0,
            vec_writes: 0,
            stack_delta: 0,
            rel_branch_target: None,
        });
    }
    // Signed-offset STP/LDP of 64-bit GPRs.
    if (word & 0xffc0_0000) == 0xa900_0000 || (word & 0xffc0_0000) == 0xa940_0000 {
        let is_load = (word & 0x0040_0000) != 0;
        let rn = ((word >> 5) & 31) as u8;
        let rt1 = (word & 31) as u8;
        let rt2 = ((word >> 10) & 31) as u8;
        let mask = xreg_bit(rt1) | xreg_bit(rt2);
        let kind = if rn == AARCH64_REG_SP_OR_ZR {
            if is_load {
                Aarch64InsnKind::RestoreCalleeRegs {
                    gpr_mask: mask,
                    vec_mask: 0,
                }
            } else {
                Aarch64InsnKind::SaveCalleeRegs {
                    gpr_mask: mask,
                    vec_mask: 0,
                }
            }
        } else if is_load {
            Aarch64InsnKind::Load
        } else {
            Aarch64InsnKind::Store
        };
        return Ok(DecodedAarch64Insn {
            kind,
            gpr_reads: xreg_bit(rn) | if is_load { 0 } else { mask },
            gpr_writes: if is_load { mask } else { 0 },
            vec_reads: 0,
            vec_writes: 0,
            stack_delta: 0,
            rel_branch_target: None,
        });
    }
    // AAPCS64 preserves the low 64 bits of v8..v15. Frame slots use either
    // signed-offset STP/LDP D pairs or unsigned-offset STR/LDR D singles.
    // Bit 22 selects the transfer direction in both encodings.
    let double_pair = (word & 0xff80_0000) == 0x6d00_0000;
    if double_pair || (word & 0xff80_0000) == 0xfd00_0000 {
        let is_load = (word & 0x0040_0000) != 0;
        let rn = ((word >> 5) & 31) as u8;
        let mut mask = vreg_bit((word & 31) as u8);
        if double_pair {
            mask |= vreg_bit(((word >> 10) & 31) as u8);
        }
        let kind = if rn == AARCH64_REG_SP_OR_ZR {
            if is_load {
                Aarch64InsnKind::RestoreCalleeRegs {
                    gpr_mask: 0,
                    vec_mask: mask,
                }
            } else {
                Aarch64InsnKind::SaveCalleeRegs {
                    gpr_mask: 0,
                    vec_mask: mask,
                }
            }
        } else {
            Aarch64InsnKind::VectorOrFloat
        };
        return Ok(DecodedAarch64Insn {
            kind,
            gpr_reads: xreg_bit(rn),
            gpr_writes: 0,
            vec_reads: if is_load { 0 } else { mask },
            vec_writes: if is_load { mask } else { 0 },
            stack_delta: 0,
            rel_branch_target: None,
        });
    }
    // Single unsigned-offset `str`/`ldr` Xn to `[sp, #imm]` (`0xf900_0000` / `0xf940_0000`)
    if (word & 0xffc0_0000) == 0xf900_0000 || (word & 0xffc0_0000) == 0xf940_0000 {
        let is_load = (word & 0x0040_0000) != 0;
        let rn = ((word >> 5) & 31) as u8;
        let rt = (word & 31) as u8;
        let mask = xreg_bit(rt);
        let kind = if rn == AARCH64_REG_SP_OR_ZR {
            if is_load {
                Aarch64InsnKind::RestoreCalleeRegs {
                    gpr_mask: mask,
                    vec_mask: 0,
                }
            } else {
                Aarch64InsnKind::SaveCalleeRegs {
                    gpr_mask: mask,
                    vec_mask: 0,
                }
            }
        } else if is_load {
            Aarch64InsnKind::Load
        } else {
            Aarch64InsnKind::Store
        };
        return Ok(DecodedAarch64Insn {
            kind,
            gpr_reads: xreg_bit(rn) | if is_load { 0 } else { mask },
            gpr_writes: if is_load { mask } else { 0 },
            vec_reads: 0,
            vec_writes: 0,
            stack_delta: 0,
            rel_branch_target: None,
        });
    }

    // Broad canonical AArch64 decode groups (bits 28..25) — reject unallocated `0000`..`0011`.
    let op0 = (word >> 25) & 0xF;
    let rd = (word & 31) as u8;
    let rn = ((word >> 5) & 31) as u8;
    let rm = ((word >> 16) & 31) as u8;
    match op0 {
        0b1000 | 0b1001 => {
            // Data processing immediate (`movz`/`movn`/`movk`, `adr`/`adrp`, bitfield, logical imm)
            Ok(DecodedAarch64Insn {
                kind: Aarch64InsnKind::Alu,
                gpr_reads: xreg_bit(rn),
                gpr_writes: xreg_bit(rd),
                vec_reads: 0,
                vec_writes: 0,
                stack_delta: 0,
                rel_branch_target: None,
            })
        }
        0b1010 | 0b1011 => {
            // System / barrier / exception (`svc`, `mrs`, `msr`, `dmb`, `dsb`, `isb`, `sb`)
            let (gpr_reads, gpr_writes) = match decode_aarch64_timing_state_op(word) {
                Some(Aarch64TimingStateOp::ReadDit { rt }) => (0, xreg_bit(rt)),
                Some(Aarch64TimingStateOp::RestoreDit { rt }) => (xreg_bit(rt), 0),
                Some(
                    Aarch64TimingStateOp::EnableDitImm1
                    | Aarch64TimingStateOp::ClearDitImm0
                    | Aarch64TimingStateOp::SpeculationBarrier,
                )
                | None => (0, 0),
            };
            Ok(DecodedAarch64Insn {
                kind: Aarch64InsnKind::SystemOrBarrier,
                gpr_reads,
                gpr_writes,
                vec_reads: 0,
                vec_writes: 0,
                stack_delta: 0,
                rel_branch_target: None,
            })
        }
        0b0100 | 0b0110 | 0b1100 | 0b1110 => {
            // Loads and stores (byte/half/word/double/simd/atomic)
            let is_simd = (word & 0x0400_0000) != 0;
            let is_load = (word & 0x0040_0000) != 0;
            Ok(DecodedAarch64Insn {
                kind: if is_simd {
                    Aarch64InsnKind::VectorOrFloat
                } else if is_load {
                    Aarch64InsnKind::Load
                } else {
                    Aarch64InsnKind::Store
                },
                gpr_reads: xreg_bit(rn)
                    | if !is_simd && !is_load {
                        xreg_bit(rd)
                    } else {
                        0
                    },
                gpr_writes: if !is_simd && is_load { xreg_bit(rd) } else { 0 },
                vec_reads: if is_simd && !is_load { vreg_bit(rd) } else { 0 },
                vec_writes: if is_simd && is_load { vreg_bit(rd) } else { 0 },
                stack_delta: 0,
                rel_branch_target: None,
            })
        }
        0b0101 | 0b1101 => {
            // Data processing register (`add`/`sub`/`and`/`orr`/`eor`/`csel`/`madd`/`udiv`/`sdiv`)
            Ok(DecodedAarch64Insn {
                kind: Aarch64InsnKind::Alu,
                gpr_reads: xreg_bit(rn) | xreg_bit(rm),
                gpr_writes: xreg_bit(rd),
                vec_reads: 0,
                vec_writes: 0,
                stack_delta: 0,
                rel_branch_target: None,
            })
        }
        0b0111 | 0b1111 => {
            // Scalar FP and Advanced SIMD data processing
            Ok(DecodedAarch64Insn {
                kind: Aarch64InsnKind::VectorOrFloat,
                gpr_reads: 0,
                gpr_writes: 0,
                vec_reads: vreg_bit(rn) | vreg_bit(rm),
                vec_writes: vreg_bit(rd),
                stack_delta: 0,
                rel_branch_target: None,
            })
        }
        _ => Err(Aarch64DecodeError::UnknownEncoding(word)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn accounts_for_exact_d_registers_in_single_and_paired_frame_transfers() {
        for (store, expected) in [
            (0xfd00_0be8u32, vreg_bit(8)),               // str d8, [sp, #16]
            (0xfd3f_ffefu32, vreg_bit(15)),              // str d15, [sp, #32760]
            (0x6d01_27e8u32, vreg_bit(8) | vreg_bit(9)), // stp d8, d9, [sp, #16]
        ] {
            let save = decode_aarch64_word(&store.to_le_bytes()).unwrap();
            let restore = decode_aarch64_word(&(store | 0x0040_0000).to_le_bytes()).unwrap();
            assert_eq!(
                save.kind,
                Aarch64InsnKind::SaveCalleeRegs {
                    gpr_mask: 0,
                    vec_mask: expected
                }
            );
            assert_eq!(
                restore.kind,
                Aarch64InsnKind::RestoreCalleeRegs {
                    gpr_mask: 0,
                    vec_mask: expected
                }
            );
            assert_eq!((save.vec_reads, save.vec_writes), (expected, 0));
            assert_eq!((restore.vec_reads, restore.vec_writes), (0, expected));
        }
    }

    #[test]
    fn only_stack_relative_d_transfers_count_for_a_single_frame_slot() {
        for store in [
            0xfd00_0808u32, // str d8, [x0, #16]
            0xbd00_13e8u32, // str s8, [sp, #16]
        ] {
            for word in [store, store | 0x0040_0000] {
                let decoded = decode_aarch64_word(&word.to_le_bytes()).unwrap();
                assert_eq!(decoded.kind, Aarch64InsnKind::VectorOrFloat);
            }
        }
    }

    #[test]
    fn decodes_aarch64_frame_trap_and_rejects_udf() {
        // sub sp, sp, #32
        let sub_sp = 0xd100_83ffu32.to_le_bytes();
        assert_eq!(
            decode_aarch64_word(&sub_sp).unwrap().kind,
            Aarch64InsnKind::StackAdjust { delta: -32 }
        );
        // stp x19, x20, [sp, #0]
        let stp = 0xa900_53f3u32.to_le_bytes();
        assert_eq!(
            decode_aarch64_word(&stp).unwrap().kind,
            Aarch64InsnKind::SaveCalleeRegs {
                gpr_mask: xreg_bit(19) | xreg_bit(20),
                vec_mask: 0,
            }
        );
        // brk #0
        let brk = 0xd420_0000u32.to_le_bytes();
        assert_eq!(
            decode_aarch64_word(&brk).unwrap().kind,
            Aarch64InsnKind::Trap
        );
        // ret
        let ret = 0xd65f_03c0u32.to_le_bytes();
        assert_eq!(
            decode_aarch64_word(&ret).unwrap().kind,
            Aarch64InsnKind::Return
        );
        // udf #0 must fail closed
        assert!(decode_aarch64_word(&0u32.to_le_bytes()).is_err());
    }

    #[test]
    fn decodes_aarch64_dit_and_sb_timing_state_instructions() {
        let mrs = 0xd53b_42a9u32; // mrs x9, DIT
        assert_eq!(
            decode_aarch64_timing_state_op(mrs),
            Some(Aarch64TimingStateOp::ReadDit { rt: 9 })
        );
        let decoded_mrs = decode_aarch64_word(&mrs.to_le_bytes()).unwrap();
        assert_eq!(decoded_mrs.kind, Aarch64InsnKind::SystemOrBarrier);
        assert_eq!(decoded_mrs.gpr_reads, 0);
        assert_eq!(decoded_mrs.gpr_writes, xreg_bit(9));

        let msr_reg = 0xd51b_42a9u32; // msr DIT, x9
        assert_eq!(
            decode_aarch64_timing_state_op(msr_reg),
            Some(Aarch64TimingStateOp::RestoreDit { rt: 9 })
        );
        let decoded_msr = decode_aarch64_word(&msr_reg.to_le_bytes()).unwrap();
        assert_eq!(decoded_msr.kind, Aarch64InsnKind::SystemOrBarrier);
        assert_eq!(decoded_msr.gpr_reads, xreg_bit(9));
        assert_eq!(decoded_msr.gpr_writes, 0);

        assert_eq!(
            decode_aarch64_timing_state_op(0xd503_415f),
            Some(Aarch64TimingStateOp::EnableDitImm1)
        );
        assert_eq!(
            decode_aarch64_timing_state_op(0xd503_405f),
            Some(Aarch64TimingStateOp::ClearDitImm0)
        );
        assert_eq!(
            decode_aarch64_timing_state_op(0xd503_30ff),
            Some(Aarch64TimingStateOp::SpeculationBarrier)
        );
        // xzr (`rt = 31`) is not a valid DIT save register.
        assert_eq!(decode_aarch64_timing_state_op(0xd53b_42bf), None);
        assert_eq!(decode_aarch64_timing_state_op(0xd51b_42bf), None);
    }
}
