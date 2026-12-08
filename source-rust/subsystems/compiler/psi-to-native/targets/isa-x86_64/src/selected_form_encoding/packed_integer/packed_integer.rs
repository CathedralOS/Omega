use super::{
    MachineAlternativeFamily as Family, MachineAlternativeKey, MachineEncodedControlEffect,
    MachineEncodedEffects, MachineEncodedMemoryEffect as MemEff, MachineEncodedStackEffect,
    MachineEncodedTrapBehavior as Trap, RegisterViewId, SelectedInstructionKind as Kind,
    ValidatedPhysicalRegisterModel, ValidatedX86_64SelectedFormEncoding,
    X86_64SelectedFormEncodingError as Error, X86_64SelectedFormFootprint,
};
use selected_instructions::PackedShuffleFastPattern as Fast;
use crate::x86_64_encoding::packed_integer::Instruction as Insn;

mod avx2_vector256;
mod planar_u8;
mod width_changes;

struct PackedSpec {
    instructions: Vec<Insn>,
    reads: Vec<RegisterViewId>,
    writes: Vec<RegisterViewId>,
    ext_reads: Vec<u16>,
    ext_writes: Vec<u16>,
    clobbers: &'static [&'static str],
    memory: MemEff,
    trap: Trap,
}

fn check_alt(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    family: Family,
) -> Result<(), Error> {
    super::request_validation::guard_canonical(physical)?;
    if alternative != (MachineAlternativeKey { family, variant: 0 }) {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(())
}

fn resolve_gpr(
    physical: &ValidatedPhysicalRegisterModel,
    view: RegisterViewId,
) -> Result<u8, Error> {
    Ok(super::request_validation::resolve_registers(physical, &[view])?[0])
}

fn resolve_xmm(
    physical: &ValidatedPhysicalRegisterModel,
    view_id: RegisterViewId,
) -> Result<u8, Error> {
    let view = physical
        .model()
        .view(view_id)
        .ok_or(Error::EncodedFormMismatch)?;
    if view.bits != 128 || !view.allocatable {
        return Err(Error::EncodedFormMismatch);
    }
    view.name
        .strip_prefix("xmm")
        .and_then(|s| s.parse::<u8>().ok())
        .filter(|&i| i < 16)
        .ok_or(Error::EncodedFormMismatch)
}

fn carryless_fold(left: u8, right: u8, result: u8, scratch: u8) -> [Insn; 3] {
    [
        Insn::Vpclmulqdq {
            destination_xmm: result,
            left_xmm: left,
            right_xmm: right,
            high: false,
        },
        Insn::Vpclmulqdq {
            destination_xmm: scratch,
            left_xmm: left,
            right_xmm: right,
            high: true,
        },
        Insn::Vpxor {
            destination_xmm: result,
            left_xmm: result,
            right_xmm: scratch,
        },
    ]
}

// a + b - 2 * min(a, b) preserves the unsigned distance modulo 2^16.
// Compute the minimum before writing the result in case it aliases an input.
fn signed_word_distance(left: u8, right: u8, result: u8, scratch: u8) -> [Insn; 4] {
    [
        Insn::Vpminsw {
            destination_xmm: scratch,
            left_xmm: left,
            right_xmm: right,
        },
        Insn::Vpaddw {
            destination_xmm: result,
            left_xmm: left,
            right_xmm: right,
        },
        Insn::Vpaddw {
            destination_xmm: scratch,
            left_xmm: scratch,
            right_xmm: scratch,
        },
        Insn::Vpsubw {
            destination_xmm: result,
            left_xmm: result,
            right_xmm: scratch,
        },
    ]
}

// Widen before multiplying so the unsigned products never saturate at i16::MAX.
// Each multiply-add forms two-byte sums. Horizontal add groups adjacent pairs.
fn unsigned_dot(left: u8, right: u8, result: u8, [lo, tmp, hi]: [u8; 3]) -> [Insn; 9] {
    let widen = |dst, src| Insn::Vpmovzxbw {
        destination_xmm: dst,
        source_xmm: src,
    };
    let upper = |dst, src| Insn::Vpunpckhqdq {
        destination_xmm: dst,
        left_xmm: src,
        right_xmm: src,
    };
    let pairs = |dst, l, r| Insn::Vpmaddwd {
        destination_xmm: dst,
        left_xmm: l,
        right_xmm: r,
    };
    [
        widen(lo, left),
        widen(tmp, right),
        pairs(lo, lo, tmp),
        upper(hi, left),
        upper(tmp, right),
        widen(hi, hi),
        widen(tmp, tmp),
        pairs(hi, hi, tmp),
        Insn::Vphaddd {
            destination_xmm: result,
            left_xmm: lo,
            right_xmm: hi,
        },
    ]
}

fn pure_spec(instructions: Vec<Insn>, operands: &[RegisterViewId], inputs: usize) -> PackedSpec {
    PackedSpec {
        instructions,
        reads: operands[..inputs].to_vec(),
        writes: operands[inputs..].to_vec(),
        ext_reads: (0..inputs as u16).collect(),
        ext_writes: (inputs as u16..operands.len() as u16).collect(),
        clobbers: &[],
        memory: MemEff::NoneV1,
        trap: Trap::NeverV1,
    }
}

fn mem_spec(
    instructions: Vec<Insn>,
    operands: &[RegisterViewId],
    clobbers: &'static [&'static str],
    memory: MemEff,
) -> PackedSpec {
    PackedSpec {
        instructions,
        reads: operands.to_vec(),
        writes: Vec::new(),
        ext_reads: (0..operands.len() as u16).collect(),
        ext_writes: Vec::new(),
        clobbers,
        memory,
        trap: Trap::MayArchitecturalFaultV1,
    }
}

// PSHUFB clears selectors with bit 7 set. Broadcast the threshold 15 and
// set that bit for signed selectors 16..127 to match the portable lookup.
fn table_selectors(dst: u8, indices: u8) -> [Insn; 6] {
    let pack = Insn::Vpackuswb {
        destination_xmm: dst,
        left_xmm: dst,
        right_xmm: dst,
    };
    [
        Insn::Vpcmpeqb {
            destination_xmm: dst,
            left_xmm: indices,
            right_xmm: indices,
        },
        Insn::VpsrldImm {
            destination_xmm: dst,
            source_xmm: dst,
            count: 28,
        },
        pack,
        pack,
        Insn::Vpcmpgtb {
            destination_xmm: dst,
            left_xmm: indices,
            right_xmm: dst,
        },
        Insn::Vpor {
            destination_xmm: dst,
            left_xmm: indices,
            right_xmm: dst,
        },
    ]
}

/// Exact AArch64 `tbl.16b Vd, {t0, t1}, idx` semantics on x86-64 AVX/SSSE3:
/// lane `i` yields `t0[k]` if `k < 16`, `t1[k - 16]` if `16 <= k < 32`, else `0`.
fn table_lookup_2_u8x16_seq(t0: u8, t1: u8, idx: u8, dst: u8, [s0, s1, s2]: [u8; 3]) -> Vec<Insn> {
    let mut seq = Vec::with_capacity(21);
    seq.extend(table_selectors(s0, idx));
    seq.push(Insn::Vpshufb {
        destination_xmm: s0,
        left_xmm: t0,
        right_xmm: s0,
    });
    let pack = Insn::Vpackuswb {
        destination_xmm: s1,
        left_xmm: s1,
        right_xmm: s1,
    };
    seq.extend([
        Insn::Vpcmpeqb {
            destination_xmm: s1,
            left_xmm: idx,
            right_xmm: idx,
        },
        Insn::VpsrldImm {
            destination_xmm: s1,
            source_xmm: s1,
            count: 31,
        },
        pack,
        pack,
        Insn::VpsllwImm {
            destination_xmm: s1,
            source_xmm: s1,
            count: 4,
        },
        Insn::Vpsubb {
            destination_xmm: s1,
            left_xmm: idx,
            right_xmm: s1,
        },
    ]);
    seq.extend(table_selectors(s2, s1));
    seq.push(Insn::Vpshufb {
        destination_xmm: s2,
        left_xmm: t1,
        right_xmm: s2,
    });
    seq.push(Insn::Vpor {
        destination_xmm: dst,
        left_xmm: s0,
        right_xmm: s2,
    });
    seq
}

fn fast_shuffle_mem(pattern: Fast) -> Vec<Insn> {
    fast_shuffle_reg(pattern, 0, 0, 1)
}

fn fast_shuffle_reg(pattern: Fast, d: u8, l: u8, r: u8) -> Vec<Insn> {
    match pattern {
        Fast::InterleaveLowWords => vec![Insn::Vpunpcklwd {
            destination_xmm: d,
            left_xmm: l,
            right_xmm: r,
        }],
        Fast::InterleaveHighWords => vec![Insn::Vpunpckhwd {
            destination_xmm: d,
            left_xmm: l,
            right_xmm: r,
        }],
        Fast::InterleaveLowDoublewords => vec![Insn::Vpunpckldq {
            destination_xmm: d,
            left_xmm: l,
            right_xmm: r,
        }],
        Fast::InterleaveHighDoublewords => vec![Insn::Vpunpckhdq {
            destination_xmm: d,
            left_xmm: l,
            right_xmm: r,
        }],
        Fast::InterleaveLowQuadwords => vec![Insn::Vpunpcklqdq {
            destination_xmm: d,
            left_xmm: l,
            right_xmm: r,
        }],
        Fast::InterleaveHighQuadwords => vec![Insn::Vpunpckhqdq {
            destination_xmm: d,
            left_xmm: l,
            right_xmm: r,
        }],
        Fast::LowPairDuplicateLow => vec![
            Insn::Vpunpckldq {
                destination_xmm: d,
                left_xmm: l,
                right_xmm: r,
            },
            Insn::Vpunpcklqdq {
                destination_xmm: d,
                left_xmm: d,
                right_xmm: d,
            },
        ],
        Fast::LowPairDuplicateHigh => vec![
            Insn::Vpunpckldq {
                destination_xmm: d,
                left_xmm: l,
                right_xmm: r,
            },
            Insn::Vpunpckhqdq {
                destination_xmm: d,
                left_xmm: d,
                right_xmm: d,
            },
        ],
        Fast::HighPairDuplicateLow => vec![
            Insn::Vpunpckhdq {
                destination_xmm: d,
                left_xmm: l,
                right_xmm: r,
            },
            Insn::Vpunpcklqdq {
                destination_xmm: d,
                left_xmm: d,
                right_xmm: d,
            },
        ],
        Fast::HighPairDuplicateHigh => vec![
            Insn::Vpunpckhdq {
                destination_xmm: d,
                left_xmm: l,
                right_xmm: r,
            },
            Insn::Vpunpckhqdq {
                destination_xmm: d,
                left_xmm: d,
                right_xmm: d,
            },
        ],
    }
}

fn spec(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<PackedSpec, Error> {
    const BINARY_MEM: MemEff = MemEff::PackedBinary16BytesV1 {
        left_pointer_operand: 0,
        right_pointer_operand: 1,
        destination_pointer_operand: 2,
    };
    const UNARY_16_16: MemEff = MemEff::PackedUnary16To16BytesV1 {
        source_pointer_operand: 0,
        destination_pointer_operand: 1,
    };
    const XMM0: &[&str] = &["xmm0"];
    const XMM01: &[&str] = &["xmm0", "xmm1"];
    use super::request_validation::byte_loop_registers as loop_regs;

    match kind {
        Kind::PackedConcatU8x8
        | Kind::PackedDeinterleave3U8x16
        | Kind::PackedInterleave3U8x16
        | Kind::PackedDeinterleave4U8x16
        | Kind::PackedInterleave4U8x16
        | Kind::PackedInterleave4U8x8
        | Kind::PackedDeinterleave3U8x16MemToRegs
        | Kind::PackedInterleave3U8x16RegsToMem
        | Kind::PackedDeinterleave4U8x16MemToRegs
        | Kind::PackedInterleave4U8x16RegsToMem
        | Kind::PackedInterleave4U8x8RegsToMem => {
            planar_u8::spec(physical, kind, alternative, operands)
        }
        Kind::PackedAddI16x8
        | Kind::PackedSubI16x8
        | Kind::PackedMulI16x8
        | Kind::PackedMulHighI16x8
        | Kind::PackedAddU64x2
        | Kind::PackedSubU64x2
        | Kind::PackedMaxI16x8
        | Kind::PackedCmpEqI16x8
        | Kind::PackedSaturatingAddU8x16
        | Kind::PackedSaturatingSubU8x16
        | Kind::PackedSaturatingAddI8x16
        | Kind::PackedSaturatingSubI8x16
        | Kind::PackedSaturatingAddI16x8
        | Kind::PackedSaturatingSubI16x8
        | Kind::PackedSaturatingAddU16x8
        | Kind::PackedSaturatingSubU16x8
        | Kind::PackedMinI8x16
        | Kind::PackedMaxI8x16
        | Kind::PackedMinU16x8
        | Kind::PackedMaxU16x8
        | Kind::PackedMinI32x4
        | Kind::PackedMaxI32x4
        | Kind::PackedMinU32x4
        | Kind::PackedMaxU32x4
        | Kind::PackedAvgU8x16
        | Kind::PackedAvgU16x8
        | Kind::PackedMulHighU16x8
        | Kind::PackedMulAddWordsToI32x4
        | Kind::PackedCmpEqU64x2
        | Kind::PackedCmpGtI64x2
        | Kind::PackedAddU8x16
        | Kind::PackedMinI16x8
        | Kind::PackedCmpGtI16x8
        | Kind::PackedBitAndI16x8
        | Kind::PackedBitAndNotI16x8
        | Kind::PackedAddF32x4
        | Kind::PackedSubF32x4
        | Kind::PackedMulI32x4
        | Kind::PackedSubI32x4
        | Kind::PackedMulF32x4
        | Kind::PackedCmpEqU8x16
        | Kind::PackedCmpGtI8x16
        | Kind::PackedBitAndU8x16
        | Kind::PackedBitAndU32x4
        | Kind::PackedBitAndNotU32x4
        | Kind::PackedBitXorU64x2
        | Kind::PackedBitXorU32x4
        | Kind::PackedBitOrU8x16
        | Kind::PackedBitOrU32x4
        | Kind::PackedSubU8x16
        | Kind::PackedMinU8x16
        | Kind::PackedMaxU8x16
        | Kind::PackedCmpEqU32x4
        | Kind::PackedCmpGtI32x4
        | Kind::PackedDivF32x4
        | Kind::PackedAddF64x2
        | Kind::PackedSubF64x2
        | Kind::PackedMulF64x2
        | Kind::PackedDivF64x2
        | Kind::PackedCmpEqF32x4
        | Kind::PackedCmpLtF32x4
        | Kind::PackedCmpLeF32x4
        | Kind::PackedCmpEqF64x2
        | Kind::PackedCmpLtF64x2
        | Kind::PackedCmpLeF64x2
        | Kind::PackedAddU32x4
        | Kind::PackedAlignRightBytesU8x16 { .. } => {
            let (family, op) = match kind {
                Kind::PackedAddI16x8 => (
                    Family::PackedAddI16x8,
                    Insn::Vpaddw {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedSubI16x8 => (
                    Family::PackedSubI16x8,
                    Insn::Vpsubw {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedMulI16x8 => (
                    Family::PackedMulI16x8,
                    Insn::Vpmullw {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedMulHighI16x8 => (
                    Family::PackedMulHighI16x8,
                    Insn::Vpmulhw {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedAddU64x2 => (
                    Family::PackedAddU64x2,
                    Insn::Vpaddq {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedSubU64x2 => (
                    Family::PackedSubU64x2,
                    Insn::Vpsubq {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedMaxI16x8 => (
                    Family::PackedMaxI16x8,
                    Insn::Vpmaxsw {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedCmpEqI16x8 => (
                    Family::PackedCmpEqI16x8,
                    Insn::Vpcmpeqw {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedSaturatingAddU8x16 => (
                    Family::PackedSaturatingAddU8x16,
                    Insn::Vpaddusb {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedSaturatingSubU8x16 => (
                    Family::PackedSaturatingSubU8x16,
                    Insn::Vpsubusb {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedSaturatingAddI8x16 => (
                    Family::PackedSaturatingAddI8x16,
                    Insn::Vpaddsb {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedSaturatingSubI8x16 => (
                    Family::PackedSaturatingSubI8x16,
                    Insn::Vpsubsb {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedSaturatingAddI16x8 => (
                    Family::PackedSaturatingAddI16x8,
                    Insn::Vpaddsw {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedSaturatingSubI16x8 => (
                    Family::PackedSaturatingSubI16x8,
                    Insn::Vpsubsw {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedSaturatingAddU16x8 => (
                    Family::PackedSaturatingAddU16x8,
                    Insn::Vpaddusw {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedSaturatingSubU16x8 => (
                    Family::PackedSaturatingSubU16x8,
                    Insn::Vpsubusw {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedMinI8x16 => (
                    Family::PackedMinI8x16,
                    Insn::Vpminsb {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedMaxI8x16 => (
                    Family::PackedMaxI8x16,
                    Insn::Vpmaxsb {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedMinU16x8 => (
                    Family::PackedMinU16x8,
                    Insn::Vpminuw {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedMaxU16x8 => (
                    Family::PackedMaxU16x8,
                    Insn::Vpmaxuw {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedMinI32x4 => (
                    Family::PackedMinI32x4,
                    Insn::Vpminsd {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedMaxI32x4 => (
                    Family::PackedMaxI32x4,
                    Insn::Vpmaxsd {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedMinU32x4 => (
                    Family::PackedMinU32x4,
                    Insn::Vpminud {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedMaxU32x4 => (
                    Family::PackedMaxU32x4,
                    Insn::Vpmaxud {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedAvgU8x16 => (
                    Family::PackedAvgU8x16,
                    Insn::Vpavgb {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedAvgU16x8 => (
                    Family::PackedAvgU16x8,
                    Insn::Vpavgw {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedMulHighU16x8 => (
                    Family::PackedMulHighU16x8,
                    Insn::Vpmulhuw {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedMulAddWordsToI32x4 => (
                    Family::PackedMulAddWordsToI32x4,
                    Insn::Vpmaddwd {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedCmpEqU64x2 => (
                    Family::PackedCmpEqU64x2,
                    Insn::Vpcmpeqq {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedCmpGtI64x2 => (
                    Family::PackedCmpGtI64x2,
                    Insn::Vpcmpgtq {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedAddU8x16 => (
                    Family::PackedAddU8x16,
                    Insn::Vpaddb {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedMinI16x8 => (
                    Family::PackedMinI16x8,
                    Insn::Vpminsw {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedCmpGtI16x8 => (
                    Family::PackedCmpGtI16x8,
                    Insn::Vpcmpgtw {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedBitAndI16x8 => (
                    Family::PackedBitAndI16x8,
                    Insn::Vpand {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedCmpEqU8x16 => (
                    Family::PackedCmpEqU8x16,
                    Insn::Vpcmpeqb {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedCmpGtI8x16 => (
                    Family::PackedCmpGtI8x16,
                    Insn::Vpcmpgtb {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedSubU8x16 => (
                    Family::PackedSubU8x16,
                    Insn::Vpsubb {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedMinU8x16 => (
                    Family::PackedMinU8x16,
                    Insn::Vpminub {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedMaxU8x16 => (
                    Family::PackedMaxU8x16,
                    Insn::Vpmaxub {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedCmpEqU32x4 => (
                    Family::PackedCmpEqU32x4,
                    Insn::Vpcmpeqd {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedCmpGtI32x4 => (
                    Family::PackedCmpGtI32x4,
                    Insn::Vpcmpgtd {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedBitAndU8x16 => (
                    Family::PackedBitAndU8x16,
                    Insn::Vpand {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedBitAndU32x4 => (
                    Family::PackedBitAndU32x4,
                    Insn::Vpand {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedBitAndNotU32x4 => (
                    Family::PackedBitAndNotU32x4,
                    Insn::Vpandn {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedBitXorU32x4 | Kind::PackedBitXorU64x2 => (
                    if matches!(kind, Kind::PackedBitXorU64x2) {
                        Family::PackedBitXorU64x2
                    } else {
                        Family::PackedBitXorU32x4
                    },
                    Insn::Vpxor {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedBitOrU8x16 | Kind::PackedBitOrU32x4 => (
                    if matches!(kind, Kind::PackedBitOrU8x16) {
                        Family::PackedBitOrU8x16
                    } else {
                        Family::PackedBitOrU32x4
                    },
                    Insn::Vpor {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedAddU32x4 => (
                    Family::PackedAddU32x4,
                    Insn::Vpaddd {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedAddF32x4 => (
                    Family::PackedAddF32x4,
                    Insn::Vaddps {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedSubF32x4 => (
                    Family::PackedSubF32x4,
                    Insn::Vsubps {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedDivF32x4 => (
                    Family::PackedDivF32x4,
                    Insn::Vdivps {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedAddF64x2 => (
                    Family::PackedAddF64x2,
                    Insn::Vaddpd {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedSubF64x2 => (
                    Family::PackedSubF64x2,
                    Insn::Vsubpd {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedMulF64x2 => (
                    Family::PackedMulF64x2,
                    Insn::Vmulpd {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedDivF64x2 => (
                    Family::PackedDivF64x2,
                    Insn::Vdivpd {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedCmpEqF32x4 => (
                    Family::PackedCmpEqF32x4,
                    Insn::Vcmpps {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                        predicate: 0,
                    },
                ),
                Kind::PackedCmpLtF32x4 => (
                    Family::PackedCmpLtF32x4,
                    Insn::Vcmpps {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                        predicate: 1,
                    },
                ),
                Kind::PackedCmpLeF32x4 => (
                    Family::PackedCmpLeF32x4,
                    Insn::Vcmpps {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                        predicate: 2,
                    },
                ),
                Kind::PackedCmpEqF64x2 => (
                    Family::PackedCmpEqF64x2,
                    Insn::Vcmppd {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                        predicate: 0,
                    },
                ),
                Kind::PackedCmpLtF64x2 => (
                    Family::PackedCmpLtF64x2,
                    Insn::Vcmppd {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                        predicate: 1,
                    },
                ),
                Kind::PackedCmpLeF64x2 => (
                    Family::PackedCmpLeF64x2,
                    Insn::Vcmppd {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                        predicate: 2,
                    },
                ),
                Kind::PackedMulI32x4 => (
                    Family::PackedMulI32x4,
                    Insn::Vpmulld {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedSubI32x4 => (
                    Family::PackedSubI32x4,
                    Insn::Vpsubd {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),

                Kind::PackedMulF32x4 => (
                    Family::PackedMulF32x4,
                    Insn::Vmulps {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
                Kind::PackedAlignRightBytesU8x16 { count } => {
                    if count >= 16 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    (
                        Family::PackedAlignRightBytesU8x16,
                        Insn::Vpalignr {
                            destination_xmm: 0,
                            left_xmm: 0,
                            right_xmm: 1,
                            count,
                        },
                    )
                }
                _ => (
                    Family::PackedBitAndNotI16x8,
                    Insn::Vpandn {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                ),
            };
            let [left, right, dst] = loop_regs::<3>(physical, alternative, family, operands, 3)?;
            Ok(mem_spec(
                vec![
                    Insn::VmovdquLoad {
                        destination_xmm: 0,
                        base: left,
                        disp: 0,
                    },
                    Insn::VmovdquLoad {
                        destination_xmm: 1,
                        base: right,
                        disp: 0,
                    },
                    op,
                    Insn::VmovdquStore {
                        base: dst,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
                operands,
                XMM01,
                BINARY_MEM,
            ))
        }
        Kind::PackedClmulStepU64x2 => {
            let [left, right, dst] = loop_regs::<3>(
                physical,
                alternative,
                Family::PackedClmulStepU64x2,
                operands,
                3,
            )?;
            let mut instructions = vec![
                Insn::VmovdquLoad {
                    destination_xmm: 0,
                    base: left,
                    disp: 0,
                },
                Insn::VmovdquLoad {
                    destination_xmm: 1,
                    base: right,
                    disp: 0,
                },
            ];
            instructions.extend(carryless_fold(0, 1, 2, 0));
            instructions.push(Insn::VmovdquStore {
                base: dst,
                disp: 0,
                source_xmm: 2,
            });
            Ok(mem_spec(
                instructions,
                operands,
                &["xmm0", "xmm1", "xmm2"],
                BINARY_MEM,
            ))
        }
        Kind::PackedClmulStepU64x2Reg => {
            check_alt(physical, alternative, Family::PackedClmulStepU64x2Reg)?;
            let &[left, right, result] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let left = resolve_xmm(physical, left)?;
            let right = resolve_xmm(physical, right)?;
            let result = resolve_xmm(physical, result)?;
            if result == left || result == right {
                return Err(Error::EncodedFormMismatch);
            }
            let scratch = u8::from(result == 0);
            let mut spec = pure_spec(
                carryless_fold(left, right, result, scratch).to_vec(),
                operands,
                2,
            );
            spec.clobbers = XMM01;
            Ok(spec)
        }
        Kind::PackedClmulXorU64x2Reg => {
            check_alt(physical, alternative, Family::PackedClmulXorU64x2Reg)?;
            let &[left_id, right_id, xor_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (l, r, x, d) = (
                resolve_xmm(physical, left_id)?,
                resolve_xmm(physical, right_id)?,
                resolve_xmm(physical, xor_id)?,
                resolve_xmm(physical, dst_id)?,
            );
            let mut scratches = (0_u8..6).filter(|&s| s != l && s != r && s != x && s != d);
            let s0 = scratches
                .next()
                .expect("six candidates minus at most four operands");
            let s1 = scratches
                .next()
                .expect("six candidates minus at most four operands");
            let insns = vec![
                Insn::Vpclmulqdq {
                    destination_xmm: s0,
                    left_xmm: l,
                    right_xmm: r,
                    high: false,
                },
                Insn::Vpclmulqdq {
                    destination_xmm: s1,
                    left_xmm: l,
                    right_xmm: r,
                    high: true,
                },
                Insn::Vpxor {
                    destination_xmm: s0,
                    left_xmm: s0,
                    right_xmm: s1,
                },
                Insn::Vpxor {
                    destination_xmm: d,
                    left_xmm: s0,
                    right_xmm: x,
                },
            ];
            let mut spec = pure_spec(insns, operands, 3);
            spec.clobbers = &["xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5"];
            Ok(spec)
        }
        Kind::PackedBitSelectI16x8Reg => {
            check_alt(physical, alternative, Family::PackedBitSelectI16x8Reg)?;
            let &[mask_id, if_true_id, if_false_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (m, t, f, d) = (
                resolve_xmm(physical, mask_id)?,
                resolve_xmm(physical, if_true_id)?,
                resolve_xmm(physical, if_false_id)?,
                resolve_xmm(physical, dst_id)?,
            );
            let scratch = (0_u8..5)
                .find(|&s| s != m && s != t && s != f && s != d)
                .expect("five candidates minus at most four operands");
            let insns = vec![
                Insn::Vpand {
                    destination_xmm: scratch,
                    left_xmm: m,
                    right_xmm: t,
                },
                Insn::Vpandn {
                    destination_xmm: d,
                    left_xmm: m,
                    right_xmm: f,
                },
                Insn::Vpor {
                    destination_xmm: d,
                    left_xmm: scratch,
                    right_xmm: d,
                },
            ];
            let mut spec = pure_spec(insns, operands, 3);
            spec.clobbers = &["xmm0", "xmm1", "xmm2", "xmm3", "xmm4"];
            Ok(spec)
        }
        Kind::PackedShuffleGeneralI16x8Reg { lanes } => {
            if lanes.iter().any(|&lane| lane >= 16) {
                return Err(Error::EncodedFormMismatch);
            }
            check_alt(physical, alternative, Family::PackedShuffleGeneralI16x8Reg)?;
            let &[in0_id, in1_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (in0, in1, d) = (
                resolve_xmm(physical, in0_id)?,
                resolve_xmm(physical, in1_id)?,
                resolve_xmm(physical, dst_id)?,
            );
            if d == in0 || d == in1 {
                return Err(Error::EncodedFormMismatch);
            }
            let mut insns = Vec::with_capacity(17);
            insns.push(Insn::Vpxor {
                destination_xmm: d,
                left_xmm: d,
                right_xmm: d,
            });
            for (dst_lane, &src_lane) in lanes.iter().enumerate() {
                insns.push(Insn::Vpextrw {
                    destination_gpr: 0,
                    source_xmm: if src_lane >= 8 { in1 } else { in0 },
                    lane: src_lane & 7,
                });
                insns.push(Insn::Vpinsrw {
                    destination_xmm: d,
                    source_xmm: d,
                    source_gpr: 0,
                    lane: dst_lane as u8,
                });
            }
            let mut spec = pure_spec(insns, operands, 2);
            spec.clobbers = &["rax"];
            Ok(spec)
        }
        Kind::PackedWidenI16x4ToI32x4
        | Kind::PackedWidenLowI16x8ToI32x4
        | Kind::PackedWidenHighI16x8ToI32x4
        | Kind::PackedWidenDupU8x4ToI16x8
        | Kind::PackedNarrowI32x4ToI16x4Saturating
        | Kind::PackedPackI32x4PairToI16x8Saturating
        | Kind::PackedNarrowPairI16x8ToU8x16Saturating
        | Kind::PackedRoundingShiftRightArithmeticI32x4 { .. } => {
            width_changes::memory(physical, kind, alternative, operands)
        }
        Kind::PackedWidenI16x4ToI32x4Reg
        | Kind::PackedWidenLowI16x8ToI32x4Reg
        | Kind::PackedWidenHighI16x8ToI32x4Reg
        | Kind::PackedWidenDupU8x4ToI16x8Reg
        | Kind::PackedNarrowI32x4ToI16x4SaturatingReg
        | Kind::PackedPackI32x4PairToI16x8SaturatingReg
        | Kind::PackedNarrowPairI16x8ToU8x16SaturatingReg
        | Kind::PackedRoundingShiftRightArithmeticI32x4Reg { .. } => {
            width_changes::register(physical, kind, alternative, operands)
        }
        Kind::PackedAbsDiffI16x8 => {
            let [left, right, dst] = loop_regs::<3>(
                physical,
                alternative,
                Family::PackedAbsDiffI16x8,
                operands,
                3,
            )?;
            Ok(mem_spec(
                vec![
                    Insn::VmovdquLoad {
                        destination_xmm: 0,
                        base: left,
                        disp: 0,
                    },
                    Insn::VmovdquLoad {
                        destination_xmm: 1,
                        base: right,
                        disp: 0,
                    },
                    // XMM2 starts as a copy of the left input so it can hold twice the minimum.
                    Insn::Vpxor {
                        destination_xmm: 2,
                        left_xmm: 2,
                        right_xmm: 2,
                    },
                    Insn::Vpor {
                        destination_xmm: 2,
                        left_xmm: 2,
                        right_xmm: 0,
                    },
                    Insn::Vpminsw {
                        destination_xmm: 2,
                        left_xmm: 2,
                        right_xmm: 1,
                    },
                    Insn::Vpaddw {
                        destination_xmm: 2,
                        left_xmm: 2,
                        right_xmm: 2,
                    },
                    Insn::Vpaddw {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                    Insn::Vpsubw {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 2,
                    },
                    Insn::VmovdquStore {
                        base: dst,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
                operands,
                &["xmm0", "xmm1", "xmm2"],
                BINARY_MEM,
            ))
        }
        Kind::PackedAbsDiffI16x8Reg => {
            check_alt(physical, alternative, Family::PackedAbsDiffI16x8Reg)?;
            let &[l, r, d] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (l, r, d) = (
                resolve_xmm(physical, l)?,
                resolve_xmm(physical, r)?,
                resolve_xmm(physical, d)?,
            );
            let scratch = (0..4)
                .find(|&candidate| candidate != l && candidate != r && candidate != d)
                .expect("four candidates minus at most three operands");
            let mut spec = pure_spec(signed_word_distance(l, r, d, scratch).to_vec(), operands, 2);
            spec.clobbers = &["xmm0", "xmm1", "xmm2", "xmm3"];
            Ok(spec)
        }
        Kind::PackedMulHighRoundScaleI16x8 => {
            let [left, right, dst] = loop_regs::<3>(
                physical,
                alternative,
                Family::PackedMulHighRoundScaleI16x8,
                operands,
                3,
            )?;
            // `pmulhrsw` matches saturating Q15 (`sqrdmulh`) on every pair except
            // `(-32768, -32768)`, which wraps to `-32768` (0x8000) and is the only
            // input pair that can produce `0x8000`. Flip `0x8000` to `0x7FFF` (+32767).
            Ok(mem_spec(
                vec![
                    Insn::VmovdquLoad {
                        destination_xmm: 0,
                        base: left,
                        disp: 0,
                    },
                    Insn::VmovdquLoad {
                        destination_xmm: 1,
                        base: right,
                        disp: 0,
                    },
                    Insn::Vpmulhrsw {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                    Insn::Vpcmpeqw {
                        destination_xmm: 2,
                        left_xmm: 2,
                        right_xmm: 2,
                    },
                    Insn::VpsllwImm {
                        destination_xmm: 2,
                        source_xmm: 2,
                        count: 15,
                    },
                    Insn::Vpcmpeqw {
                        destination_xmm: 2,
                        left_xmm: 2,
                        right_xmm: 0,
                    },
                    Insn::Vpxor {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 2,
                    },
                    Insn::VmovdquStore {
                        base: dst,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
                operands,
                &["xmm0", "xmm1", "xmm2"],
                BINARY_MEM,
            ))
        }
        Kind::PackedMulHighRoundScaleI16x8Reg => {
            check_alt(
                physical,
                alternative,
                Family::PackedMulHighRoundScaleI16x8Reg,
            )?;
            let &[l, r, d] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (l, r, d) = (
                resolve_xmm(physical, l)?,
                resolve_xmm(physical, r)?,
                resolve_xmm(physical, d)?,
            );
            let scratch = (0..4)
                .find(|&candidate| candidate != l && candidate != r && candidate != d)
                .expect("four candidates minus at most three operands");
            let mut spec = pure_spec(
                vec![
                    Insn::Vpmulhrsw {
                        destination_xmm: d,
                        left_xmm: l,
                        right_xmm: r,
                    },
                    Insn::Vpcmpeqw {
                        destination_xmm: scratch,
                        left_xmm: scratch,
                        right_xmm: scratch,
                    },
                    Insn::VpsllwImm {
                        destination_xmm: scratch,
                        source_xmm: scratch,
                        count: 15,
                    },
                    Insn::Vpcmpeqw {
                        destination_xmm: scratch,
                        left_xmm: d,
                        right_xmm: scratch,
                    },
                    Insn::Vpxor {
                        destination_xmm: d,
                        left_xmm: d,
                        right_xmm: scratch,
                    },
                ],
                operands,
                2,
            );
            spec.clobbers = &["xmm0", "xmm1", "xmm2", "xmm3"];
            Ok(spec)
        }
        Kind::PackedUdotU8x16ToU32x4 | Kind::PackedUdotU8x16ToU32x4Reg => {
            const CLOBBERS: &[&str] = &["xmm0", "xmm1", "xmm2", "xmm3", "xmm4"];
            if kind == Kind::PackedUdotU8x16ToU32x4 {
                let [left, right, dst] = loop_regs::<3>(
                    physical,
                    alternative,
                    Family::PackedUdotU8x16ToU32x4,
                    operands,
                    3,
                )?;
                let mut ops = vec![
                    Insn::VmovdquLoad {
                        destination_xmm: 3,
                        base: left,
                        disp: 0,
                    },
                    Insn::VmovdquLoad {
                        destination_xmm: 4,
                        base: right,
                        disp: 0,
                    },
                ];
                ops.extend(unsigned_dot(3, 4, 0, [0, 1, 2]));
                ops.push(Insn::VmovdquStore {
                    source_xmm: 0,
                    base: dst,
                    disp: 0,
                });
                return Ok(mem_spec(ops, operands, CLOBBERS, BINARY_MEM));
            }
            check_alt(physical, alternative, Family::PackedUdotU8x16ToU32x4Reg)?;
            let &[l, r, d] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (l, r, d) = (
                resolve_xmm(physical, l)?,
                resolve_xmm(physical, r)?,
                resolve_xmm(physical, d)?,
            );
            // Preserve both inputs until both halves have been read, including when
            // the allocator aliases an input with the result or a scratch candidate.
            let mut free = (0..5).filter(|&x| x != l && x != r);
            let scratch = [(); 3].map(|_| {
                free.next()
                    .expect("five candidates minus at most two inputs")
            });
            let mut spec = pure_spec(unsigned_dot(l, r, d, scratch).to_vec(), operands, 2);
            spec.clobbers = CLOBBERS;
            Ok(spec)
        }
        Kind::PackedTblU8x16 => {
            let [table, indices, dst] =
                loop_regs::<3>(physical, alternative, Family::PackedTblU8x16, operands, 3)?;
            let mut instructions = vec![Insn::VmovdquLoad {
                destination_xmm: 1,
                base: indices,
                disp: 0,
            }];
            instructions.extend(table_selectors(0, 1));
            instructions.extend([
                Insn::VmovdquLoad {
                    destination_xmm: 1,
                    base: table,
                    disp: 0,
                },
                Insn::Vpshufb {
                    destination_xmm: 0,
                    left_xmm: 1,
                    right_xmm: 0,
                },
                Insn::VmovdquStore {
                    base: dst,
                    disp: 0,
                    source_xmm: 0,
                },
            ]);
            Ok(mem_spec(instructions, operands, XMM01, BINARY_MEM))
        }
        Kind::PackedTblU8x16Reg => {
            check_alt(physical, alternative, Family::PackedTblU8x16Reg)?;
            let &[table, indices, result] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (table, indices, result) = (
                resolve_xmm(physical, table)?,
                resolve_xmm(physical, indices)?,
                resolve_xmm(physical, result)?,
            );
            if result == table || result == indices {
                return Err(Error::EncodedFormMismatch);
            }
            let mut instructions = Vec::from(table_selectors(result, indices));
            instructions.push(Insn::Vpshufb {
                destination_xmm: result,
                left_xmm: table,
                right_xmm: result,
            });
            Ok(pure_spec(instructions, operands, 2))
        }
        Kind::PackedTableLookup2U8x16 => {
            const CLOBBERS: &[&str] = &["xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5"];
            let [t0_ptr, t1_ptr, idx_ptr, dst_ptr] = loop_regs::<4>(
                physical,
                alternative,
                Family::PackedTableLookup2U8x16,
                operands,
                4,
            )?;
            let mut instructions = vec![
                Insn::VmovdquLoad {
                    destination_xmm: 0,
                    base: t0_ptr,
                    disp: 0,
                },
                Insn::VmovdquLoad {
                    destination_xmm: 1,
                    base: t1_ptr,
                    disp: 0,
                },
                Insn::VmovdquLoad {
                    destination_xmm: 2,
                    base: idx_ptr,
                    disp: 0,
                },
            ];
            instructions.extend(table_lookup_2_u8x16_seq(0, 1, 2, 0, [3, 4, 5]));
            instructions.push(Insn::VmovdquStore {
                base: dst_ptr,
                disp: 0,
                source_xmm: 0,
            });
            Ok(mem_spec(
                instructions,
                operands,
                CLOBBERS,
                selected_instructions::MachineEncodedMemoryEffect::PackedTernary16BytesV1 {
                    a_pointer_operand: 0,
                    b_pointer_operand: 1,
                    c_pointer_operand: 2,
                    destination_pointer_operand: 3,
                },
            ))
        }
        Kind::PackedTableLookup2U8x16Reg => {
            const CLOBBERS: &[&str] = &["xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5"];
            check_alt(physical, alternative, Family::PackedTableLookup2U8x16Reg)?;
            let &[t0_id, t1_id, idx_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (t0, t1, idx, dst) = (
                resolve_xmm(physical, t0_id)?,
                resolve_xmm(physical, t1_id)?,
                resolve_xmm(physical, idx_id)?,
                resolve_xmm(physical, dst_id)?,
            );
            let mut free = (0_u8..6).filter(|&r| r != t0 && r != t1 && r != idx);
            let scratch = [(); 3].map(|_| {
                free.next()
                    .expect("six candidates minus at most three inputs")
            });
            let mut spec = pure_spec(
                table_lookup_2_u8x16_seq(t0, t1, idx, dst, scratch),
                operands,
                3,
            );
            spec.clobbers = CLOBBERS;
            Ok(spec)
        }
        Kind::PackedMovemaskU8x16 => {
            let [src, dst, scratch] = loop_regs::<3>(
                physical,
                alternative,
                Family::PackedMovemaskU8x16,
                operands,
                2,
            )?;
            Ok(PackedSpec {
                instructions: vec![
                    Insn::VmovdquLoad {
                        destination_xmm: 0,
                        base: src,
                        disp: 0,
                    },
                    Insn::Vpmovmskb {
                        destination_gpr: scratch,
                        source_xmm: 0,
                    },
                    Insn::StoreDwordFromGpr {
                        base: dst,
                        source_gpr: scratch,
                    },
                ],
                reads: operands[..2].to_vec(),
                writes: vec![operands[2]],
                ext_reads: vec![0, 1],
                ext_writes: vec![2],
                clobbers: XMM0,
                memory: MemEff::PackedUnary16To4BytesV1 {
                    source_pointer_operand: 0,
                    destination_pointer_operand: 1,
                },
                trap: Trap::MayArchitecturalFaultV1,
            })
        }
        Kind::PackedFmaF32x4 | Kind::PackedFmaF64x2 => {
            const XMM012: &[&str] = &["xmm0", "xmm1", "xmm2"];
            const TERNARY_MEM: MemEff = MemEff::PackedTernary16BytesV1 {
                a_pointer_operand: 0,
                b_pointer_operand: 1,
                c_pointer_operand: 2,
                destination_pointer_operand: 3,
            };
            let (family, fma_insn) = match kind {
                Kind::PackedFmaF32x4 => (
                    Family::PackedFmaF32x4,
                    Insn::Vfmadd231ps {
                        destination_xmm: 0,
                        a_xmm: 1,
                        b_xmm: 2,
                    },
                ),
                Kind::PackedFmaF64x2 => (
                    Family::PackedFmaF64x2,
                    Insn::Vfmadd231pd {
                        destination_xmm: 0,
                        a_xmm: 1,
                        b_xmm: 2,
                    },
                ),
                _ => unreachable!(),
            };
            let [a, b, c, dst] = loop_regs::<4>(physical, alternative, family, operands, 4)?;
            Ok(mem_spec(
                vec![
                    Insn::VmovdquLoad {
                        destination_xmm: 0,
                        base: c,
                        disp: 0,
                    },
                    Insn::VmovdquLoad {
                        destination_xmm: 1,
                        base: a,
                        disp: 0,
                    },
                    Insn::VmovdquLoad {
                        destination_xmm: 2,
                        base: b,
                        disp: 0,
                    },
                    fma_insn,
                    Insn::VmovdquStore {
                        base: dst,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
                operands,
                XMM012,
                TERNARY_MEM,
            ))
        }
        Kind::PackedShuffleI16x8 { lanes } => {
            let pattern = Fast::from_lanes(lanes).ok_or(Error::EncodedFormMismatch)?;
            let [left, right, dst] = loop_regs::<3>(
                physical,
                alternative,
                Family::PackedShuffleI16x8,
                operands,
                3,
            )?;
            let mut insns = vec![
                Insn::VmovdquLoad {
                    destination_xmm: 0,
                    base: left,
                    disp: 0,
                },
                Insn::VmovdquLoad {
                    destination_xmm: 1,
                    base: right,
                    disp: 0,
                },
            ];
            insns.extend(fast_shuffle_mem(pattern));
            insns.push(Insn::VmovdquStore {
                base: dst,
                disp: 0,
                source_xmm: 0,
            });
            Ok(mem_spec(insns, operands, XMM01, BINARY_MEM))
        }
        Kind::PackedShuffleGeneralI16x8 { lanes } => {
            if lanes.iter().any(|&lane| lane >= 16) {
                return Err(Error::EncodedFormMismatch);
            }
            let [left, right, dst, scratch] = loop_regs::<4>(
                physical,
                alternative,
                Family::PackedShuffleGeneralI16x8,
                operands,
                3,
            )?;
            let mut insns = Vec::with_capacity(19);
            insns.push(Insn::VmovdquLoad {
                destination_xmm: 0,
                base: left,
                disp: 0,
            });
            insns.push(Insn::VmovdquLoad {
                destination_xmm: 1,
                base: right,
                disp: 0,
            });
            for (dst_lane, &src_lane) in lanes.iter().enumerate() {
                insns.push(Insn::Vpextrw {
                    destination_gpr: scratch,
                    source_xmm: u8::from(src_lane >= 8),
                    lane: src_lane & 7,
                });
                insns.push(Insn::Vpinsrw {
                    destination_xmm: 2,
                    source_xmm: 2,
                    source_gpr: scratch,
                    lane: dst_lane as u8,
                });
            }
            insns.push(Insn::VmovdquStore {
                base: dst,
                disp: 0,
                source_xmm: 2,
            });
            Ok(PackedSpec {
                instructions: insns,
                reads: operands[..3].to_vec(),
                writes: vec![operands[3]],
                ext_reads: vec![0, 1, 2],
                ext_writes: vec![3],
                clobbers: &["xmm0", "xmm1", "xmm2"],
                memory: BINARY_MEM,
                trap: Trap::MayArchitecturalFaultV1,
            })
        }
        Kind::PackedShiftRightArithmeticI16x8 { count } => {
            if count >= 16 {
                return Err(Error::EncodedFormMismatch);
            }
            let [src, dst] = loop_regs::<2>(
                physical,
                alternative,
                Family::PackedShiftRightArithmeticI16x8,
                operands,
                2,
            )?;
            Ok(mem_spec(
                vec![
                    Insn::VmovdquLoad {
                        destination_xmm: 0,
                        base: src,
                        disp: 0,
                    },
                    Insn::VpsrawImm {
                        destination_xmm: 0,
                        source_xmm: 0,
                        count,
                    },
                    Insn::VmovdquStore {
                        base: dst,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
                operands,
                XMM0,
                UNARY_16_16,
            ))
        }
        Kind::PackedShiftLeftU32x4 { count }
        | Kind::PackedShiftRightArithmeticI32x4 { count }
        | Kind::PackedShiftRightLogicalU32x4 { count }
        | Kind::PackedShiftLeftI16x8 { count }
        | Kind::PackedShiftRightLogicalI16x8 { count }
        | Kind::PackedShiftLeftU64x2 { count }
        | Kind::PackedShiftRightLogicalU64x2 { count }
        | Kind::PackedShiftLeftBytesU8x16 { count }
        | Kind::PackedShiftRightBytesU8x16 { count } => {
            let max_count = match kind {
                Kind::PackedShiftLeftI16x8 { .. }
                | Kind::PackedShiftRightLogicalI16x8 { .. }
                | Kind::PackedShiftLeftBytesU8x16 { .. }
                | Kind::PackedShiftRightBytesU8x16 { .. } => 16,
                Kind::PackedShiftLeftU64x2 { .. } | Kind::PackedShiftRightLogicalU64x2 { .. } => 64,
                _ => 32,
            };
            if count >= max_count {
                return Err(Error::EncodedFormMismatch);
            }
            let (family, shift_insn) = match kind {
                Kind::PackedShiftLeftU32x4 { .. } => (
                    Family::PackedShiftLeftU32x4,
                    Insn::VpslldImm {
                        destination_xmm: 0,
                        source_xmm: 0,
                        count,
                    },
                ),
                Kind::PackedShiftRightArithmeticI32x4 { .. } => (
                    Family::PackedShiftRightArithmeticI32x4,
                    Insn::VpsradImm {
                        destination_xmm: 0,
                        source_xmm: 0,
                        count,
                    },
                ),
                Kind::PackedShiftLeftI16x8 { .. } => (
                    Family::PackedShiftLeftI16x8,
                    Insn::VpsllwImm {
                        destination_xmm: 0,
                        source_xmm: 0,
                        count,
                    },
                ),
                Kind::PackedShiftRightLogicalI16x8 { .. } => (
                    Family::PackedShiftRightLogicalI16x8,
                    Insn::VpsrlwImm {
                        destination_xmm: 0,
                        source_xmm: 0,
                        count,
                    },
                ),
                Kind::PackedShiftLeftU64x2 { .. } => (
                    Family::PackedShiftLeftU64x2,
                    Insn::VpsllqImm {
                        destination_xmm: 0,
                        source_xmm: 0,
                        count,
                    },
                ),
                Kind::PackedShiftRightLogicalU64x2 { .. } => (
                    Family::PackedShiftRightLogicalU64x2,
                    Insn::VpsrlqImm {
                        destination_xmm: 0,
                        source_xmm: 0,
                        count,
                    },
                ),
                Kind::PackedShiftLeftBytesU8x16 { .. } => (
                    Family::PackedShiftLeftBytesU8x16,
                    Insn::VpslldqImm {
                        destination_xmm: 0,
                        source_xmm: 0,
                        count,
                    },
                ),
                Kind::PackedShiftRightBytesU8x16 { .. } => (
                    Family::PackedShiftRightBytesU8x16,
                    Insn::VpsrldqImm {
                        destination_xmm: 0,
                        source_xmm: 0,
                        count,
                    },
                ),
                _ => (
                    Family::PackedShiftRightLogicalU32x4,
                    Insn::VpsrldImm {
                        destination_xmm: 0,
                        source_xmm: 0,
                        count,
                    },
                ),
            };
            let [src, dst] = loop_regs::<2>(physical, alternative, family, operands, 2)?;
            Ok(mem_spec(
                vec![
                    Insn::VmovdquLoad {
                        destination_xmm: 0,
                        base: src,
                        disp: 0,
                    },
                    shift_insn,
                    Insn::VmovdquStore {
                        base: dst,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
                operands,
                XMM0,
                UNARY_16_16,
            ))
        }
        Kind::PackedShuffleU32x4 { control } => {
            let [src, dst] = loop_regs::<2>(
                physical,
                alternative,
                Family::PackedShuffleU32x4,
                operands,
                2,
            )?;
            Ok(mem_spec(
                vec![
                    Insn::VmovdquLoad {
                        destination_xmm: 0,
                        base: src,
                        disp: 0,
                    },
                    Insn::Vpshufd {
                        destination_xmm: 0,
                        source_xmm: 0,
                        control,
                    },
                    Insn::VmovdquStore {
                        base: dst,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
                operands,
                XMM0,
                UNARY_16_16,
            ))
        }
        Kind::PackedAbsI16x8
        | Kind::PackedAbsI8x16
        | Kind::PackedAbsI32x4
        | Kind::PackedSqrtF32x4
        | Kind::PackedSqrtF64x2
        | Kind::PackedConvertI32x4ToF32x4
        | Kind::PackedConvertF32x4ToI32x4Saturating
        | Kind::PackedWidenU8x8ToI16x8
        | Kind::PackedNarrowI16x8ToU8x8Saturating
        | Kind::PackedLoadI16x4ZeroExtend
        | Kind::PackedWidenU8x4ToI16x8
        | Kind::PackedNarrowI16x8ToU8x4Saturating => {
            let (family, clobbers, memory) = match kind {
                Kind::PackedAbsI16x8 => (Family::PackedAbsI16x8, XMM0, UNARY_16_16),
                Kind::PackedAbsI8x16 => (Family::PackedAbsI8x16, XMM0, UNARY_16_16),
                Kind::PackedAbsI32x4 => (Family::PackedAbsI32x4, XMM0, UNARY_16_16),
                Kind::PackedSqrtF32x4 => (Family::PackedSqrtF32x4, XMM0, UNARY_16_16),
                Kind::PackedSqrtF64x2 => (Family::PackedSqrtF64x2, XMM0, UNARY_16_16),
                Kind::PackedConvertI32x4ToF32x4 => {
                    (Family::PackedConvertI32x4ToF32x4, XMM0, UNARY_16_16)
                }
                Kind::PackedConvertF32x4ToI32x4Saturating => (
                    Family::PackedConvertF32x4ToI32x4Saturating,
                    &["xmm0", "xmm1", "xmm2", "xmm3"][..],
                    UNARY_16_16,
                ),
                Kind::PackedWidenU8x8ToI16x8 => (
                    Family::PackedWidenU8x8ToI16x8,
                    XMM01,
                    MemEff::PackedUnary8To16BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedNarrowI16x8ToU8x8Saturating => (
                    Family::PackedNarrowI16x8ToU8x8Saturating,
                    XMM0,
                    MemEff::PackedUnary16To8BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedLoadI16x4ZeroExtend => (
                    Family::PackedLoadI16x4ZeroExtend,
                    XMM0,
                    MemEff::PackedUnary8To16BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                Kind::PackedWidenU8x4ToI16x8 => (
                    Family::PackedWidenU8x4ToI16x8,
                    XMM01,
                    MemEff::PackedUnary4To16BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
                _ => (
                    Family::PackedNarrowI16x8ToU8x4Saturating,
                    XMM0,
                    MemEff::PackedUnary16To4BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                ),
            };
            let [src, dst] = loop_regs::<2>(physical, alternative, family, operands, 2)?;
            let insns = match kind {
                Kind::PackedAbsI16x8 => vec![
                    Insn::VmovdquLoad {
                        destination_xmm: 0,
                        base: src,
                        disp: 0,
                    },
                    Insn::Vpabsw {
                        destination_xmm: 0,
                        source_xmm: 0,
                    },
                    Insn::VmovdquStore {
                        base: dst,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
                Kind::PackedAbsI8x16 => vec![
                    Insn::VmovdquLoad {
                        destination_xmm: 0,
                        base: src,
                        disp: 0,
                    },
                    Insn::Vpabsb {
                        destination_xmm: 0,
                        source_xmm: 0,
                    },
                    Insn::VmovdquStore {
                        base: dst,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
                Kind::PackedAbsI32x4 => vec![
                    Insn::VmovdquLoad {
                        destination_xmm: 0,
                        base: src,
                        disp: 0,
                    },
                    Insn::Vpabsd {
                        destination_xmm: 0,
                        source_xmm: 0,
                    },
                    Insn::VmovdquStore {
                        base: dst,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
                Kind::PackedSqrtF32x4 => vec![
                    Insn::VmovdquLoad {
                        destination_xmm: 0,
                        base: src,
                        disp: 0,
                    },
                    Insn::Vsqrtps {
                        destination_xmm: 0,
                        source_xmm: 0,
                    },
                    Insn::VmovdquStore {
                        base: dst,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
                Kind::PackedSqrtF64x2 => vec![
                    Insn::VmovdquLoad {
                        destination_xmm: 0,
                        base: src,
                        disp: 0,
                    },
                    Insn::Vsqrtpd {
                        destination_xmm: 0,
                        source_xmm: 0,
                    },
                    Insn::VmovdquStore {
                        base: dst,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
                Kind::PackedConvertI32x4ToF32x4 => vec![
                    Insn::VmovdquLoad {
                        destination_xmm: 0,
                        base: src,
                        disp: 0,
                    },
                    Insn::Vcvtdq2ps {
                        destination_xmm: 0,
                        source_xmm: 0,
                    },
                    Insn::VmovdquStore {
                        base: dst,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
                Kind::PackedConvertF32x4ToI32x4Saturating => {
                    let mut ops = vec![Insn::VmovdquLoad {
                        destination_xmm: 0,
                        base: src,
                        disp: 0,
                    }];
                    ops.extend(width_changes::saturating_f32x4_to_i32x4_insns(1));
                    ops.push(Insn::VmovdquStore {
                        base: dst,
                        disp: 0,
                        source_xmm: 1,
                    });
                    ops
                }
                Kind::PackedWidenU8x8ToI16x8 => vec![
                    Insn::VmovqLoad {
                        destination_xmm: 0,
                        base: src,
                        disp: 0,
                    },
                    Insn::Vpxor {
                        destination_xmm: 1,
                        left_xmm: 1,
                        right_xmm: 1,
                    },
                    Insn::Vpunpcklbw {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                    Insn::VmovdquStore {
                        base: dst,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
                Kind::PackedWidenU8x4ToI16x8 => vec![
                    Insn::VmovdLoad {
                        destination_xmm: 0,
                        base: src,
                        disp: 0,
                    },
                    Insn::Vpxor {
                        destination_xmm: 1,
                        left_xmm: 1,
                        right_xmm: 1,
                    },
                    Insn::Vpunpcklbw {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                    Insn::VmovdquStore {
                        base: dst,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
                Kind::PackedNarrowI16x8ToU8x8Saturating => vec![
                    Insn::VmovdquLoad {
                        destination_xmm: 0,
                        base: src,
                        disp: 0,
                    },
                    Insn::Vpackuswb {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 0,
                    },
                    Insn::VmovqStore {
                        base: dst,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
                Kind::PackedNarrowI16x8ToU8x4Saturating => vec![
                    Insn::VmovdquLoad {
                        destination_xmm: 0,
                        base: src,
                        disp: 0,
                    },
                    Insn::Vpackuswb {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 0,
                    },
                    Insn::VmovdStore {
                        base: dst,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
                _ => vec![
                    Insn::VmovqLoad {
                        destination_xmm: 0,
                        base: src,
                        disp: 0,
                    },
                    Insn::VmovdquStore {
                        base: dst,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
            };
            Ok(mem_spec(insns, operands, clobbers, memory))
        }
        Kind::PackedLoad128 { byte_offset }
        | Kind::PackedLoad64ZeroExtend { byte_offset }
        | Kind::PackedLoad32ZeroExtend { byte_offset }
        | Kind::PackedStore128 { byte_offset }
        | Kind::PackedStore64 { byte_offset }
        | Kind::PackedStore32 { byte_offset } => {
            let (family, byte_count, is_load) = match kind {
                Kind::PackedLoad128 { .. } => (Family::PackedLoad128, 16_u16, true),
                Kind::PackedLoad64ZeroExtend { .. } => {
                    (Family::PackedLoad64ZeroExtend, 8_u16, true)
                }
                Kind::PackedLoad32ZeroExtend { .. } => {
                    (Family::PackedLoad32ZeroExtend, 4_u16, true)
                }
                Kind::PackedStore128 { .. } => (Family::PackedStore128, 16_u16, false),
                Kind::PackedStore64 { .. } => (Family::PackedStore64, 8_u16, false),
                _ => (Family::PackedStore32, 4_u16, false),
            };
            check_alt(physical, alternative, family)?;
            let &[base_id, vec_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let base = resolve_gpr(physical, base_id)?;
            let xmm = resolve_xmm(physical, vec_id)?;
            let disp = i32::try_from(byte_offset).map_err(|_| Error::EncodedFormMismatch)?;
            let insn = match (is_load, byte_count) {
                (true, 16) => Insn::VmovdquLoad {
                    destination_xmm: xmm,
                    base,
                    disp,
                },
                (true, 8) => Insn::VmovqLoad {
                    destination_xmm: xmm,
                    base,
                    disp,
                },
                (true, 4) => Insn::VmovdLoad {
                    destination_xmm: xmm,
                    base,
                    disp,
                },
                (false, 16) => Insn::VmovdquStore {
                    base,
                    disp,
                    source_xmm: xmm,
                },
                (false, 8) => Insn::VmovqStore {
                    base,
                    disp,
                    source_xmm: xmm,
                },
                _ => Insn::VmovdStore {
                    base,
                    disp,
                    source_xmm: xmm,
                },
            };
            Ok(PackedSpec {
                instructions: vec![insn],
                reads: if is_load {
                    vec![base_id]
                } else {
                    vec![base_id, vec_id]
                },
                writes: if is_load { vec![vec_id] } else { Vec::new() },
                ext_reads: if is_load { vec![0] } else { vec![0, 1] },
                ext_writes: if is_load { vec![1] } else { Vec::new() },
                clobbers: &[],
                memory: if is_load {
                    MemEff::PackedVectorLoadBytesV1 {
                        pointer_operand: 0,
                        byte_count,
                    }
                } else {
                    MemEff::PackedVectorStoreBytesV1 {
                        pointer_operand: 0,
                        byte_count,
                    }
                },
                trap: Trap::MayArchitecturalFaultV1,
            })
        }
        Kind::PackedMaterializeZero => {
            check_alt(physical, alternative, Family::PackedMaterializeZero)?;
            let &[dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let d = resolve_xmm(physical, dst_id)?;
            Ok(pure_spec(
                vec![Insn::Vpxor {
                    destination_xmm: d,
                    left_xmm: d,
                    right_xmm: d,
                }],
                operands,
                0,
            ))
        }
        Kind::PackedFromGpr64ZeroExtend => {
            check_alt(physical, alternative, Family::PackedFromGpr64ZeroExtend)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            Ok(pure_spec(
                vec![Insn::VmovqFromGpr {
                    destination_xmm: resolve_xmm(physical, dst_id)?,
                    source_gpr: resolve_gpr(physical, src_id)?,
                }],
                operands,
                1,
            ))
        }
        Kind::PackedToGpr64 => {
            check_alt(physical, alternative, Family::PackedToGpr64)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            Ok(pure_spec(
                vec![Insn::VmovqToGpr {
                    destination_gpr: resolve_gpr(physical, dst_id)?,
                    source_xmm: resolve_xmm(physical, src_id)?,
                }],
                operands,
                1,
            ))
        }
        Kind::PackedHighToGpr64 => {
            check_alt(physical, alternative, Family::PackedHighToGpr64)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            Ok(pure_spec(
                vec![Insn::Vpextrq {
                    destination_gpr: resolve_gpr(physical, dst_id)?,
                    source_xmm: resolve_xmm(physical, src_id)?,
                    lane: 1,
                }],
                operands,
                1,
            ))
        }
        Kind::PackedFromGpr64Pair => {
            check_alt(physical, alternative, Family::PackedFromGpr64Pair)?;
            let &[lo_id, hi_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (lo, hi, dst) = (
                resolve_gpr(physical, lo_id)?,
                resolve_gpr(physical, hi_id)?,
                resolve_xmm(physical, dst_id)?,
            );
            Ok(pure_spec(
                vec![
                    Insn::VmovqFromGpr {
                        destination_xmm: dst,
                        source_gpr: lo,
                    },
                    Insn::Vpinsrq {
                        destination_xmm: dst,
                        source_xmm: dst,
                        source_gpr: hi,
                        lane: 1,
                    },
                ],
                operands,
                2,
            ))
        }
        Kind::PackedAddI16x8Reg
        | Kind::PackedSubI16x8Reg
        | Kind::PackedMulI16x8Reg
        | Kind::PackedMulHighI16x8Reg
        | Kind::PackedAddU64x2Reg
        | Kind::PackedSubU64x2Reg
        | Kind::PackedMaxI16x8Reg
        | Kind::PackedCmpEqI16x8Reg
        | Kind::PackedSaturatingAddU8x16Reg
        | Kind::PackedSaturatingSubU8x16Reg
        | Kind::PackedSaturatingAddI8x16Reg
        | Kind::PackedSaturatingSubI8x16Reg
        | Kind::PackedSaturatingAddI16x8Reg
        | Kind::PackedSaturatingSubI16x8Reg
        | Kind::PackedSaturatingAddU16x8Reg
        | Kind::PackedSaturatingSubU16x8Reg
        | Kind::PackedMinI8x16Reg
        | Kind::PackedMaxI8x16Reg
        | Kind::PackedMinU16x8Reg
        | Kind::PackedMaxU16x8Reg
        | Kind::PackedMinI32x4Reg
        | Kind::PackedMaxI32x4Reg
        | Kind::PackedMinU32x4Reg
        | Kind::PackedMaxU32x4Reg
        | Kind::PackedAvgU8x16Reg
        | Kind::PackedAvgU16x8Reg
        | Kind::PackedMulHighU16x8Reg
        | Kind::PackedMulAddWordsToI32x4Reg
        | Kind::PackedCmpEqU64x2Reg
        | Kind::PackedCmpGtI64x2Reg
        | Kind::PackedAddU8x16Reg
        | Kind::PackedMinI16x8Reg
        | Kind::PackedCmpGtI16x8Reg
        | Kind::PackedBitAndI16x8Reg
        | Kind::PackedBitAndNotI16x8Reg
        | Kind::PackedAddF32x4Reg
        | Kind::PackedSubF32x4Reg
        | Kind::PackedMulI32x4Reg
        | Kind::PackedSubI32x4Reg
        | Kind::PackedMulF32x4Reg
        | Kind::PackedCmpEqU8x16Reg
        | Kind::PackedCmpGtI8x16Reg
        | Kind::PackedBitAndU8x16Reg
        | Kind::PackedBitAndU32x4Reg
        | Kind::PackedBitAndNotU32x4Reg
        | Kind::PackedBitXorU64x2Reg
        | Kind::PackedBitXorU32x4Reg
        | Kind::PackedBitOrU8x16Reg
        | Kind::PackedBitOrU32x4Reg
        | Kind::PackedSubU8x16Reg
        | Kind::PackedMinU8x16Reg
        | Kind::PackedMaxU8x16Reg
        | Kind::PackedCmpEqU32x4Reg
        | Kind::PackedCmpGtI32x4Reg
        | Kind::PackedDivF32x4Reg
        | Kind::PackedAddF64x2Reg
        | Kind::PackedSubF64x2Reg
        | Kind::PackedMulF64x2Reg
        | Kind::PackedDivF64x2Reg
        | Kind::PackedCmpEqF32x4Reg
        | Kind::PackedCmpLtF32x4Reg
        | Kind::PackedCmpLeF32x4Reg
        | Kind::PackedCmpEqF64x2Reg
        | Kind::PackedCmpLtF64x2Reg
        | Kind::PackedCmpLeF64x2Reg
        | Kind::PackedAddU32x4Reg
        | Kind::PackedConcatU8x8Reg
        | Kind::PackedAlignRightBytesU8x16Reg { .. } => {
            let family = match kind {
                Kind::PackedAddI16x8Reg => Family::PackedAddI16x8Reg,
                Kind::PackedSubI16x8Reg => Family::PackedSubI16x8Reg,
                Kind::PackedMulI16x8Reg => Family::PackedMulI16x8Reg,
                Kind::PackedMulHighI16x8Reg => Family::PackedMulHighI16x8Reg,
                Kind::PackedAddU64x2Reg => Family::PackedAddU64x2Reg,
                Kind::PackedSubU64x2Reg => Family::PackedSubU64x2Reg,
                Kind::PackedMaxI16x8Reg => Family::PackedMaxI16x8Reg,
                Kind::PackedCmpEqI16x8Reg => Family::PackedCmpEqI16x8Reg,
                Kind::PackedSaturatingAddU8x16Reg => Family::PackedSaturatingAddU8x16Reg,
                Kind::PackedSaturatingSubU8x16Reg => Family::PackedSaturatingSubU8x16Reg,
                Kind::PackedSaturatingAddI8x16Reg => Family::PackedSaturatingAddI8x16Reg,
                Kind::PackedSaturatingSubI8x16Reg => Family::PackedSaturatingSubI8x16Reg,
                Kind::PackedSaturatingAddI16x8Reg => Family::PackedSaturatingAddI16x8Reg,
                Kind::PackedSaturatingSubI16x8Reg => Family::PackedSaturatingSubI16x8Reg,
                Kind::PackedSaturatingAddU16x8Reg => Family::PackedSaturatingAddU16x8Reg,
                Kind::PackedSaturatingSubU16x8Reg => Family::PackedSaturatingSubU16x8Reg,
                Kind::PackedMinI8x16Reg => Family::PackedMinI8x16Reg,
                Kind::PackedMaxI8x16Reg => Family::PackedMaxI8x16Reg,
                Kind::PackedMinU16x8Reg => Family::PackedMinU16x8Reg,
                Kind::PackedMaxU16x8Reg => Family::PackedMaxU16x8Reg,
                Kind::PackedMinI32x4Reg => Family::PackedMinI32x4Reg,
                Kind::PackedMaxI32x4Reg => Family::PackedMaxI32x4Reg,
                Kind::PackedMinU32x4Reg => Family::PackedMinU32x4Reg,
                Kind::PackedMaxU32x4Reg => Family::PackedMaxU32x4Reg,
                Kind::PackedAvgU8x16Reg => Family::PackedAvgU8x16Reg,
                Kind::PackedAvgU16x8Reg => Family::PackedAvgU16x8Reg,
                Kind::PackedMulHighU16x8Reg => Family::PackedMulHighU16x8Reg,
                Kind::PackedMulAddWordsToI32x4Reg => Family::PackedMulAddWordsToI32x4Reg,
                Kind::PackedCmpEqU64x2Reg => Family::PackedCmpEqU64x2Reg,
                Kind::PackedCmpGtI64x2Reg => Family::PackedCmpGtI64x2Reg,
                Kind::PackedAddU8x16Reg => Family::PackedAddU8x16Reg,
                Kind::PackedMinI16x8Reg => Family::PackedMinI16x8Reg,
                Kind::PackedCmpGtI16x8Reg => Family::PackedCmpGtI16x8Reg,
                Kind::PackedBitAndI16x8Reg => Family::PackedBitAndI16x8Reg,
                Kind::PackedAddF32x4Reg => Family::PackedAddF32x4Reg,
                Kind::PackedSubF32x4Reg => Family::PackedSubF32x4Reg,
                Kind::PackedMulI32x4Reg => Family::PackedMulI32x4Reg,
                Kind::PackedSubI32x4Reg => Family::PackedSubI32x4Reg,

                Kind::PackedMulF32x4Reg => Family::PackedMulF32x4Reg,
                Kind::PackedCmpEqU8x16Reg => Family::PackedCmpEqU8x16Reg,
                Kind::PackedCmpGtI8x16Reg => Family::PackedCmpGtI8x16Reg,
                Kind::PackedBitAndU8x16Reg => Family::PackedBitAndU8x16Reg,
                Kind::PackedBitAndU32x4Reg => Family::PackedBitAndU32x4Reg,
                Kind::PackedBitAndNotU32x4Reg => Family::PackedBitAndNotU32x4Reg,
                Kind::PackedBitXorU64x2Reg => Family::PackedBitXorU64x2Reg,
                Kind::PackedBitXorU32x4Reg => Family::PackedBitXorU32x4Reg,
                Kind::PackedBitOrU8x16Reg => Family::PackedBitOrU8x16Reg,
                Kind::PackedBitOrU32x4Reg => Family::PackedBitOrU32x4Reg,
                Kind::PackedSubU8x16Reg => Family::PackedSubU8x16Reg,
                Kind::PackedMinU8x16Reg => Family::PackedMinU8x16Reg,
                Kind::PackedMaxU8x16Reg => Family::PackedMaxU8x16Reg,
                Kind::PackedCmpEqU32x4Reg => Family::PackedCmpEqU32x4Reg,
                Kind::PackedCmpGtI32x4Reg => Family::PackedCmpGtI32x4Reg,
                Kind::PackedDivF32x4Reg => Family::PackedDivF32x4Reg,
                Kind::PackedAddF64x2Reg => Family::PackedAddF64x2Reg,
                Kind::PackedSubF64x2Reg => Family::PackedSubF64x2Reg,
                Kind::PackedMulF64x2Reg => Family::PackedMulF64x2Reg,
                Kind::PackedDivF64x2Reg => Family::PackedDivF64x2Reg,
                Kind::PackedCmpEqF32x4Reg => Family::PackedCmpEqF32x4Reg,
                Kind::PackedCmpLtF32x4Reg => Family::PackedCmpLtF32x4Reg,
                Kind::PackedCmpLeF32x4Reg => Family::PackedCmpLeF32x4Reg,
                Kind::PackedCmpEqF64x2Reg => Family::PackedCmpEqF64x2Reg,
                Kind::PackedCmpLtF64x2Reg => Family::PackedCmpLtF64x2Reg,
                Kind::PackedCmpLeF64x2Reg => Family::PackedCmpLeF64x2Reg,
                Kind::PackedAddU32x4Reg => Family::PackedAddU32x4Reg,
                Kind::PackedConcatU8x8Reg => Family::PackedConcatU8x8Reg,
                Kind::PackedAlignRightBytesU8x16Reg { .. } => Family::PackedAlignRightBytesU8x16Reg,
                _ => Family::PackedBitAndNotI16x8Reg,
            };
            check_alt(physical, alternative, family)?;
            let &[lhs_id, rhs_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (l, r, d) = (
                resolve_xmm(physical, lhs_id)?,
                resolve_xmm(physical, rhs_id)?,
                resolve_xmm(physical, dst_id)?,
            );
            let insn = match kind {
                Kind::PackedAddI16x8Reg => Insn::Vpaddw {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedSubI16x8Reg => Insn::Vpsubw {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedMulI16x8Reg => Insn::Vpmullw {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedMulHighI16x8Reg => Insn::Vpmulhw {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedAddU64x2Reg => Insn::Vpaddq {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedSubU64x2Reg => Insn::Vpsubq {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedMaxI16x8Reg => Insn::Vpmaxsw {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedCmpEqI16x8Reg => Insn::Vpcmpeqw {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedSaturatingAddU8x16Reg => Insn::Vpaddusb {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedSaturatingSubU8x16Reg => Insn::Vpsubusb {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedSaturatingAddI8x16Reg => Insn::Vpaddsb {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedSaturatingSubI8x16Reg => Insn::Vpsubsb {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedSaturatingAddI16x8Reg => Insn::Vpaddsw {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedSaturatingSubI16x8Reg => Insn::Vpsubsw {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedSaturatingAddU16x8Reg => Insn::Vpaddusw {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedSaturatingSubU16x8Reg => Insn::Vpsubusw {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedMinI8x16Reg => Insn::Vpminsb {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedMaxI8x16Reg => Insn::Vpmaxsb {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedMinU16x8Reg => Insn::Vpminuw {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedMaxU16x8Reg => Insn::Vpmaxuw {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedMinI32x4Reg => Insn::Vpminsd {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedMaxI32x4Reg => Insn::Vpmaxsd {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedMinU32x4Reg => Insn::Vpminud {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedMaxU32x4Reg => Insn::Vpmaxud {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedAvgU8x16Reg => Insn::Vpavgb {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedAvgU16x8Reg => Insn::Vpavgw {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedMulHighU16x8Reg => Insn::Vpmulhuw {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedMulAddWordsToI32x4Reg => Insn::Vpmaddwd {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedCmpEqU64x2Reg => Insn::Vpcmpeqq {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedCmpGtI64x2Reg => Insn::Vpcmpgtq {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedAddU8x16Reg => Insn::Vpaddb {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedMinI16x8Reg => Insn::Vpminsw {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedCmpGtI16x8Reg => Insn::Vpcmpgtw {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedBitAndI16x8Reg => Insn::Vpand {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedCmpEqU8x16Reg => Insn::Vpcmpeqb {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedCmpGtI8x16Reg => Insn::Vpcmpgtb {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedSubU8x16Reg => Insn::Vpsubb {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedMinU8x16Reg => Insn::Vpminub {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedMaxU8x16Reg => Insn::Vpmaxub {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedCmpEqU32x4Reg => Insn::Vpcmpeqd {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedCmpGtI32x4Reg => Insn::Vpcmpgtd {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedBitAndU8x16Reg | Kind::PackedBitAndU32x4Reg => Insn::Vpand {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedBitXorU32x4Reg | Kind::PackedBitXorU64x2Reg => Insn::Vpxor {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedBitOrU8x16Reg | Kind::PackedBitOrU32x4Reg => Insn::Vpor {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedAddU32x4Reg => Insn::Vpaddd {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedConcatU8x8Reg => Insn::Vpunpcklqdq {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedAddF32x4Reg => Insn::Vaddps {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedSubF32x4Reg => Insn::Vsubps {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedDivF32x4Reg => Insn::Vdivps {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedAddF64x2Reg => Insn::Vaddpd {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedSubF64x2Reg => Insn::Vsubpd {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedMulF64x2Reg => Insn::Vmulpd {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedDivF64x2Reg => Insn::Vdivpd {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedCmpEqF32x4Reg => Insn::Vcmpps {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                    predicate: 0,
                },
                Kind::PackedCmpLtF32x4Reg => Insn::Vcmpps {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                    predicate: 1,
                },
                Kind::PackedCmpLeF32x4Reg => Insn::Vcmpps {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                    predicate: 2,
                },
                Kind::PackedCmpEqF64x2Reg => Insn::Vcmppd {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                    predicate: 0,
                },
                Kind::PackedCmpLtF64x2Reg => Insn::Vcmppd {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                    predicate: 1,
                },
                Kind::PackedCmpLeF64x2Reg => Insn::Vcmppd {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                    predicate: 2,
                },
                Kind::PackedMulI32x4Reg => Insn::Vpmulld {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedSubI32x4Reg => Insn::Vpsubd {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedMulF32x4Reg => Insn::Vmulps {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
                Kind::PackedAlignRightBytesU8x16Reg { count } => {
                    if count >= 16 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    Insn::Vpalignr {
                        destination_xmm: d,
                        left_xmm: l,
                        right_xmm: r,
                        count,
                    }
                }
                _ => Insn::Vpandn {
                    destination_xmm: d,
                    left_xmm: l,
                    right_xmm: r,
                },
            };
            Ok(pure_spec(vec![insn], operands, 2))
        }
        Kind::PackedFmaF32x4Reg | Kind::PackedFmaF64x2Reg => {
            let is_f64 = matches!(kind, Kind::PackedFmaF64x2Reg);
            check_alt(
                physical,
                alternative,
                if is_f64 {
                    Family::PackedFmaF64x2Reg
                } else {
                    Family::PackedFmaF32x4Reg
                },
            )?;
            let &[a_id, b_id, c_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (a, b, c, d) = (
                resolve_xmm(physical, a_id)?,
                resolve_xmm(physical, b_id)?,
                resolve_xmm(physical, c_id)?,
                resolve_xmm(physical, dst_id)?,
            );
            let fma231 = |destination_xmm, a_xmm, b_xmm| {
                if is_f64 {
                    Insn::Vfmadd231pd {
                        destination_xmm,
                        a_xmm,
                        b_xmm,
                    }
                } else {
                    Insn::Vfmadd231ps {
                        destination_xmm,
                        a_xmm,
                        b_xmm,
                    }
                }
            };
            let fma132 = |destination_xmm, c_xmm, b_xmm| {
                if is_f64 {
                    Insn::Vfmadd132pd {
                        destination_xmm,
                        c_xmm,
                        b_xmm,
                    }
                } else {
                    Insn::Vfmadd132ps {
                        destination_xmm,
                        c_xmm,
                        b_xmm,
                    }
                }
            };
            let insns = if d == c {
                vec![fma231(d, a, b)]
            } else if d == a {
                vec![fma132(d, c, b)]
            } else if d == b {
                vec![fma132(d, c, a)]
            } else {
                vec![
                    Insn::VmovapsReg {
                        destination_xmm: d,
                        source_xmm: c,
                    },
                    fma231(d, a, b),
                ]
            };
            Ok(pure_spec(insns, operands, 3))
        }
        Kind::PackedShuffleI16x8Reg { lanes } => {
            let pattern = Fast::from_lanes(lanes).ok_or(Error::EncodedFormMismatch)?;
            check_alt(physical, alternative, Family::PackedShuffleI16x8Reg)?;
            let &[lhs_id, rhs_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let insns = fast_shuffle_reg(
                pattern,
                resolve_xmm(physical, dst_id)?,
                resolve_xmm(physical, lhs_id)?,
                resolve_xmm(physical, rhs_id)?,
            );
            Ok(pure_spec(insns, operands, 2))
        }
        Kind::PackedAbsI16x8Reg
        | Kind::PackedAbsI8x16Reg
        | Kind::PackedAbsI32x4Reg
        | Kind::PackedSqrtF32x4Reg
        | Kind::PackedSqrtF64x2Reg
        | Kind::PackedConvertI32x4ToF32x4Reg
        | Kind::PackedShiftRightArithmeticI16x8Reg { .. }
        | Kind::PackedShiftLeftU32x4Reg { .. }
        | Kind::PackedShiftRightArithmeticI32x4Reg { .. }
        | Kind::PackedShiftRightLogicalU32x4Reg { .. }
        | Kind::PackedShiftLeftI16x8Reg { .. }
        | Kind::PackedShiftRightLogicalI16x8Reg { .. }
        | Kind::PackedShiftLeftU64x2Reg { .. }
        | Kind::PackedShiftRightLogicalU64x2Reg { .. }
        | Kind::PackedShiftLeftBytesU8x16Reg { .. }
        | Kind::PackedShiftRightBytesU8x16Reg { .. }
        | Kind::PackedShuffleU32x4Reg { .. }
        | Kind::PackedWidenU8x8ToI16x8Reg
        | Kind::PackedNarrowI16x8ToU8x8SaturatingReg => {
            width_changes::unary_reg_spec(physical, kind, alternative, operands)
        }
        Kind::PackedConvertF32x4ToI32x4SaturatingReg => {
            check_alt(
                physical,
                alternative,
                Family::PackedConvertF32x4ToI32x4SaturatingReg,
            )?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (s, d) = (
                resolve_xmm(physical, src_id)?,
                resolve_xmm(physical, dst_id)?,
            );
            let mut insns = Vec::with_capacity(12);
            if s != 0 {
                insns.push(Insn::VmovapsReg {
                    destination_xmm: 0,
                    source_xmm: s,
                });
            }
            insns.extend(width_changes::saturating_f32x4_to_i32x4_insns(d));
            let mut spec = pure_spec(insns, operands, 1);
            spec.clobbers = &["xmm0", "xmm1", "xmm2", "xmm3"];
            Ok(spec)
        }
        Kind::PackedMinF32x4
        | Kind::PackedMaxF32x4
        | Kind::PackedMinF64x2
        | Kind::PackedMaxF64x2 => {
            let (family, is_max, is_f64) = match kind {
                Kind::PackedMinF32x4 => (Family::PackedMinF32x4, false, false),
                Kind::PackedMaxF32x4 => (Family::PackedMaxF32x4, true, false),
                Kind::PackedMinF64x2 => (Family::PackedMinF64x2, false, true),
                Kind::PackedMaxF64x2 => (Family::PackedMaxF64x2, true, true),
                _ => unreachable!(),
            };
            let [left, right, dst] = loop_regs::<3>(physical, alternative, family, operands, 3)?;
            let mut insns = Vec::with_capacity(13);
            insns.push(Insn::VmovdquLoad {
                destination_xmm: 0,
                base: left,
                disp: 0,
            });
            insns.push(Insn::VmovdquLoad {
                destination_xmm: 1,
                base: right,
                disp: 0,
            });
            insns.extend(float_minmax_num_insns(is_max, is_f64, 0));
            insns.push(Insn::VmovdquStore {
                base: dst,
                disp: 0,
                source_xmm: 0,
            });
            Ok(mem_spec(
                insns,
                operands,
                &["xmm0", "xmm1", "xmm2", "xmm3"],
                BINARY_MEM,
            ))
        }
        Kind::PackedMinF32x4Reg
        | Kind::PackedMaxF32x4Reg
        | Kind::PackedMinF64x2Reg
        | Kind::PackedMaxF64x2Reg => {
            let (family, is_max, is_f64) = match kind {
                Kind::PackedMinF32x4Reg => (Family::PackedMinF32x4Reg, false, false),
                Kind::PackedMaxF32x4Reg => (Family::PackedMaxF32x4Reg, true, false),
                Kind::PackedMinF64x2Reg => (Family::PackedMinF64x2Reg, false, true),
                Kind::PackedMaxF64x2Reg => (Family::PackedMaxF64x2Reg, true, true),
                _ => unreachable!(),
            };
            check_alt(physical, alternative, family)?;
            let &[left_id, right_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (l, r, d) = (
                resolve_xmm(physical, left_id)?,
                resolve_xmm(physical, right_id)?,
                resolve_xmm(physical, dst_id)?,
            );
            let mut insns = Vec::with_capacity(13);
            if l == 1 && r == 0 {
                insns.push(Insn::VmovapsReg {
                    destination_xmm: 2,
                    source_xmm: 0,
                });
                insns.push(Insn::VmovapsReg {
                    destination_xmm: 0,
                    source_xmm: 1,
                });
                insns.push(Insn::VmovapsReg {
                    destination_xmm: 1,
                    source_xmm: 2,
                });
            } else if l == 1 {
                insns.push(Insn::VmovapsReg {
                    destination_xmm: 0,
                    source_xmm: 1,
                });
                if r != 1 {
                    insns.push(Insn::VmovapsReg {
                        destination_xmm: 1,
                        source_xmm: r,
                    });
                }
            } else if r == 0 {
                insns.push(Insn::VmovapsReg {
                    destination_xmm: 1,
                    source_xmm: 0,
                });
                if l != 0 {
                    insns.push(Insn::VmovapsReg {
                        destination_xmm: 0,
                        source_xmm: l,
                    });
                }
            } else {
                if l != 0 {
                    insns.push(Insn::VmovapsReg {
                        destination_xmm: 0,
                        source_xmm: l,
                    });
                }
                if r != 1 {
                    insns.push(Insn::VmovapsReg {
                        destination_xmm: 1,
                        source_xmm: r,
                    });
                }
            }
            insns.extend(float_minmax_num_insns(is_max, is_f64, d));
            let mut spec = pure_spec(insns, operands, 2);
            spec.clobbers = &["xmm0", "xmm1", "xmm2", "xmm3"];
            Ok(spec)
        }
        Kind::PackedCopy128Reg => {
            check_alt(physical, alternative, Family::PackedCopy128Reg)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (s, d) = (
                resolve_xmm(physical, src_id)?,
                resolve_xmm(physical, dst_id)?,
            );
            let insns = if d == s {
                Vec::new()
            } else {
                vec![Insn::VmovapsReg {
                    destination_xmm: d,
                    source_xmm: s,
                }]
            };
            Ok(pure_spec(insns, operands, 1))
        }
        _ => Err(Error::EncodedFormMismatch),
    }
}

fn encode_spec(spec: &PackedSpec) -> Result<Vec<u8>, Error> {
    let mut bytes = Vec::with_capacity(spec.instructions.len() * 6);
    for instruction in &spec.instructions {
        instruction
            .encode(&mut bytes)
            .ok_or(Error::EncodedFormMismatch)?;
    }
    Ok(bytes)
}

fn build_validated(
    physical: &ValidatedPhysicalRegisterModel,
    spec: PackedSpec,
    bytes: Vec<u8>,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let mut clobbers = Vec::new();
    for name in spec.clobbers {
        let view = physical
            .model()
            .view_named(name)
            .ok_or(Error::NonCanonicalPhysicalModel)?;
        clobbers.extend_from_slice(&view.units);
    }
    Ok(ValidatedX86_64SelectedFormEncoding {
        bytes,
        footprint: X86_64SelectedFormFootprint {
            register_reads: spec.reads,
            register_writes: spec.writes,
            writes_rflags: false,
            encoded: MachineEncodedEffects {
                external_operand_reads: spec.ext_reads,
                external_operand_writes: spec.ext_writes,
                implicit_unit_uses: Vec::new(),
                implicit_unit_defs: Vec::new(),
                implicit_unit_clobbers: register_model::sorted_units(clobbers),
                memory: spec.memory,
                stack: MachineEncodedStackEffect::UnchangedV1,
                trap: spec.trap,
                control: MachineEncodedControlEffect::FallThroughV1,
            },
        },
    })
}

pub(super) fn encode(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    if avx2_vector256::handles(kind) {
        return avx2_vector256::encode(physical, kind, alternative, operands);
    }
    let spec = spec(physical, kind, alternative, operands)?;
    let bytes = encode_spec(&spec)?;
    build_validated(physical, spec, bytes)
}

pub(super) fn validate(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    bytes: &[u8],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    if avx2_vector256::handles(kind) {
        return avx2_vector256::validate(physical, kind, alternative, operands, bytes);
    }
    let spec = spec(physical, kind, alternative, operands)?;
    let expected = encode_spec(&spec)?;
    if bytes != expected {
        return Err(Error::EncodedFormMismatch);
    }
    build_validated(physical, spec, bytes.to_vec())
}

mod float_minmax;
use float_minmax::float_minmax_num_insns;

#[cfg(test)]
mod tests;
