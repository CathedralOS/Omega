// Encodes and validates x86-64 packed SIMD selected forms, covering both
// memory-to-memory 128-bit operations (loaded into fixed scratch XMM
// registers, computed, and stored back) and direct register-to-register
// XMM/YMM/ZMM operations, plus direct and SIB-indexed vector transfers
// (`VectorTransfer`).
//
// Each non-transfer form lowers to a `PackedSpec` — a sequence of
// `x86_64_encoding::packed_integer::Instruction` values paired with its
// explicit operand reads/writes, implicit clobbers, memory effect, and trap
// behavior — then encodes to bytes and validates by exact byte equality.
// Submodules partition the catalog by domain: `avx2_vector256` (256-bit YMM,
// 512-bit ZMM, and `vzeroupper`), `planar_u8` (3-/4-channel RGB/RGBA planar
// shuffles and byte widening adds), `register_ops` (128-bit register forms,
// reductions, lane shifts, and baseline SSE), `width_changes` (widening,
// narrowing, and rounding shifts), and `float_minmax` (IEEE minNum/maxNum).

// Golden-byte, clobber-agreement, and bit-flip fragility tests for this module
// live in `tests.rs` alongside this file.

use super::{
    MachineAlternativeFamily as Family, MachineAlternativeKey, MachineEncodedControlEffect,
    MachineEncodedEffects, MachineEncodedMemoryEffect as MemEff, MachineEncodedStackEffect,
    MachineEncodedTrapBehavior as Trap, RegisterViewId, SelectedInstructionKind as Kind,
    ValidatedPhysicalRegisterModel, ValidatedX86_64SelectedFormEncoding,
    X86_64SelectedFormEncodingError as Error, X86_64SelectedFormFootprint,
};
use crate::x86_64_encoding::packed_integer::Instruction as Insn;
use calling_conventions::MachineRegister;
use selected_instructions::PackedShuffleFastPattern as Fast;

mod avx2_vector256;
mod planar_u8;
mod register_ops;
mod width_changes;

struct PackedSpec {
    instructions: Vec<Insn>, // Ordered x86-64 SIMD instructions to emit for this selected form.
    reads: Vec<RegisterViewId>, // Explicit operand views read by the sequence.
    writes: Vec<RegisterViewId>, // Explicit operand views written by the sequence.
    ext_reads: Vec<u16>,     // Operand-list indices corresponding to `reads`.
    ext_writes: Vec<u16>,    // Operand-list indices corresponding to `writes`.
    clobbers: &'static [MachineRegister], // Fixed scratch registers clobbered outside explicit operands.
    memory: MemEff, // Pointer/vector memory access summary for scheduling and verification.
    trap: Trap,     // Architectural fault behavior (`NeverV1` for register-only forms).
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
    super::request_validation::resolve_gpr64_code(physical, view)
}

fn resolve_xmm(
    physical: &ValidatedPhysicalRegisterModel,
    view_id: RegisterViewId,
) -> Result<u8, Error> {
    target_x86_64::X86VectorBank::Xmm
        .encoding(physical, view_id)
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
fn unsigned_dot(
    left: u8,
    right: u8,
    result: u8,
    [lower_half_xmm, right_scratch_xmm, upper_half_xmm]: [u8; 3],
) -> [Insn; 9] {
    let widen = |destination, source| Insn::Vpmovzxbw {
        destination_xmm: destination,
        source_xmm: source,
    };
    let upper = |destination, source| Insn::Vpunpckhqdq {
        destination_xmm: destination,
        left_xmm: source,
        right_xmm: source,
    };
    let pairs = |destination, left, right| Insn::Vpmaddwd {
        destination_xmm: destination,
        left_xmm: left,
        right_xmm: right,
    };
    [
        widen(lower_half_xmm, left),
        widen(right_scratch_xmm, right),
        pairs(lower_half_xmm, lower_half_xmm, right_scratch_xmm),
        upper(upper_half_xmm, left),
        upper(right_scratch_xmm, right),
        widen(upper_half_xmm, upper_half_xmm),
        widen(right_scratch_xmm, right_scratch_xmm),
        pairs(upper_half_xmm, upper_half_xmm, right_scratch_xmm),
        Insn::Vphaddd {
            destination_xmm: result,
            left_xmm: lower_half_xmm,
            right_xmm: upper_half_xmm,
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
    clobbers: &'static [MachineRegister],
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
fn table_selectors(destination: u8, indices: u8) -> [Insn; 6] {
    let pack = Insn::Vpackuswb {
        destination_xmm: destination,
        left_xmm: destination,
        right_xmm: destination,
    };
    [
        Insn::Vpcmpeqb {
            destination_xmm: destination,
            left_xmm: indices,
            right_xmm: indices,
        },
        Insn::VpsrldImm {
            destination_xmm: destination,
            source_xmm: destination,
            count: 28,
        },
        pack,
        pack,
        Insn::Vpcmpgtb {
            destination_xmm: destination,
            left_xmm: indices,
            right_xmm: destination,
        },
        Insn::Vpor {
            destination_xmm: destination,
            left_xmm: indices,
            right_xmm: destination,
        },
    ]
}

fn append_table_lookup_2_u8x16(
    instructions: &mut Vec<Insn>,
    first_table_xmm: u8,
    second_table_xmm: u8,
    indices_xmm: u8,
    destination_xmm: u8,
    [first_lookup_xmm, second_indices_xmm, second_lookup_xmm]: [u8; 3],
) {
    instructions.extend(table_selectors(first_lookup_xmm, indices_xmm));
    instructions.push(Insn::Vpshufb {
        destination_xmm: first_lookup_xmm,
        left_xmm: first_table_xmm,
        right_xmm: first_lookup_xmm,
    });
    let pack = Insn::Vpackuswb {
        destination_xmm: second_indices_xmm,
        left_xmm: second_indices_xmm,
        right_xmm: second_indices_xmm,
    };
    instructions.extend([
        Insn::Vpcmpeqb {
            destination_xmm: second_indices_xmm,
            left_xmm: indices_xmm,
            right_xmm: indices_xmm,
        },
        Insn::VpsrldImm {
            destination_xmm: second_indices_xmm,
            source_xmm: second_indices_xmm,
            count: 31,
        },
        pack,
        pack,
        Insn::VpsllwImm {
            destination_xmm: second_indices_xmm,
            source_xmm: second_indices_xmm,
            count: 4,
        },
        Insn::Vpsubb {
            destination_xmm: second_indices_xmm,
            left_xmm: indices_xmm,
            right_xmm: second_indices_xmm,
        },
    ]);
    instructions.extend(table_selectors(second_lookup_xmm, second_indices_xmm));
    instructions.push(Insn::Vpshufb {
        destination_xmm: second_lookup_xmm,
        left_xmm: second_table_xmm,
        right_xmm: second_lookup_xmm,
    });
    instructions.push(Insn::Vpor {
        destination_xmm,
        left_xmm: first_lookup_xmm,
        right_xmm: second_lookup_xmm,
    });
}

/// Exact AArch64 `tbl.16b Vd, {t0, t1}, idx` semantics on x86-64 AVX/SSSE3:
/// lane `i` yields `t0[k]` if `k < 16`, `t1[k - 16]` if `16 <= k < 32`, else `0`.
fn table_lookup_2_u8x16_seq(
    first_table_xmm: u8,
    second_table_xmm: u8,
    indices_xmm: u8,
    destination_xmm: u8,
    scratches: [u8; 3],
) -> Vec<Insn> {
    let mut instructions = Vec::with_capacity(21);
    append_table_lookup_2_u8x16(
        &mut instructions,
        first_table_xmm,
        second_table_xmm,
        indices_xmm,
        destination_xmm,
        scratches,
    );
    instructions
}

fn push_fast_shuffle(out: &mut Vec<Insn>, pattern: Fast, destination: u8, left: u8, right: u8) {
    match pattern {
        Fast::InterleaveLowWords => out.push(Insn::Vpunpcklwd {
            destination_xmm: destination,
            left_xmm: left,
            right_xmm: right,
        }),
        Fast::InterleaveHighWords => out.push(Insn::Vpunpckhwd {
            destination_xmm: destination,
            left_xmm: left,
            right_xmm: right,
        }),
        Fast::InterleaveLowDoublewords => out.push(Insn::Vpunpckldq {
            destination_xmm: destination,
            left_xmm: left,
            right_xmm: right,
        }),
        Fast::InterleaveHighDoublewords => out.push(Insn::Vpunpckhdq {
            destination_xmm: destination,
            left_xmm: left,
            right_xmm: right,
        }),
        Fast::InterleaveLowQuadwords => out.push(Insn::Vpunpcklqdq {
            destination_xmm: destination,
            left_xmm: left,
            right_xmm: right,
        }),
        Fast::InterleaveHighQuadwords => out.push(Insn::Vpunpckhqdq {
            destination_xmm: destination,
            left_xmm: left,
            right_xmm: right,
        }),
        Fast::LowPairDuplicateLow => out.extend([
            Insn::Vpunpckldq {
                destination_xmm: destination,
                left_xmm: left,
                right_xmm: right,
            },
            Insn::Vpunpcklqdq {
                destination_xmm: destination,
                left_xmm: destination,
                right_xmm: destination,
            },
        ]),
        Fast::LowPairDuplicateHigh => out.extend([
            Insn::Vpunpckldq {
                destination_xmm: destination,
                left_xmm: left,
                right_xmm: right,
            },
            Insn::Vpunpckhqdq {
                destination_xmm: destination,
                left_xmm: destination,
                right_xmm: destination,
            },
        ]),
        Fast::HighPairDuplicateLow => out.extend([
            Insn::Vpunpckhdq {
                destination_xmm: destination,
                left_xmm: left,
                right_xmm: right,
            },
            Insn::Vpunpcklqdq {
                destination_xmm: destination,
                left_xmm: destination,
                right_xmm: destination,
            },
        ]),
        Fast::HighPairDuplicateHigh => out.extend([
            Insn::Vpunpckhdq {
                destination_xmm: destination,
                left_xmm: left,
                right_xmm: right,
            },
            Insn::Vpunpckhqdq {
                destination_xmm: destination,
                left_xmm: destination,
                right_xmm: destination,
            },
        ]),
    }
}

fn fast_shuffle_reg(pattern: Fast, destination: u8, left: u8, right: u8) -> Vec<Insn> {
    let mut out = Vec::with_capacity(2);
    push_fast_shuffle(&mut out, pattern, destination, left, right);
    out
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
    const XMM0: &[MachineRegister] = &[MachineRegister::X86Xmm(0)];
    const XMM01: &[MachineRegister] = &[MachineRegister::X86Xmm(0), MachineRegister::X86Xmm(1)];
    use super::request_validation::byte_loop_registers as loop_regs;

    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    match kind {
        Kind::PackedConcatU8x8
        | Kind::PackedWidenAddU8x8ToI16x8
        | Kind::PackedWidenAddLowU8x16ToI16x8
        | Kind::PackedWidenAddHighU8x16ToI16x8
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
        | Kind::PackedMulAddBytesU8I8SatToI16x8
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
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let (family, binary_op) = match kind {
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
                Kind::PackedMulAddBytesU8I8SatToI16x8 => (
                    Family::PackedMulAddBytesU8I8SatToI16x8,
                    Insn::Vpmaddubsw {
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
            let [left, right, destination] =
                loop_regs::<3>(physical, alternative, family, operands, 3)?;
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
                    binary_op,
                    Insn::VmovdquStore {
                        base: destination,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
                operands,
                XMM01,
                BINARY_MEM,
            ))
        }
        Kind::PackedAesEncryptRound
        | Kind::PackedAesEncryptLastRound
        | Kind::PackedAesDecryptRound
        | Kind::PackedAesDecryptLastRound
        | Kind::PackedSha256Message1
        | Kind::PackedSha256Message2 => {
            use crate::x86_64_encoding::crypto::{CryptoInstruction, CryptoOperation};
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let (family, operation) = match kind {
                Kind::PackedAesEncryptRound => (
                    Family::PackedAesEncryptRound,
                    CryptoOperation::AesEncryptRound,
                ),
                Kind::PackedAesEncryptLastRound => (
                    Family::PackedAesEncryptLastRound,
                    CryptoOperation::AesEncryptLastRound,
                ),
                Kind::PackedAesDecryptRound => (
                    Family::PackedAesDecryptRound,
                    CryptoOperation::AesDecryptRound,
                ),
                Kind::PackedAesDecryptLastRound => (
                    Family::PackedAesDecryptLastRound,
                    CryptoOperation::AesDecryptLastRound,
                ),
                Kind::PackedSha256Message1 => (
                    Family::PackedSha256Message1,
                    CryptoOperation::Sha256Message1,
                ),
                Kind::PackedSha256Message2 => (
                    Family::PackedSha256Message2,
                    CryptoOperation::Sha256Message2,
                ),
                _ => unreachable!(),
            };
            let [left, right, result] = loop_regs::<3>(physical, alternative, family, operands, 3)?;
            Ok(mem_spec(
                vec![
                    Insn::LoadUnaligned {
                        destination_xmm: 0,
                        base: left,
                    },
                    Insn::LoadUnaligned {
                        destination_xmm: 1,
                        base: right,
                    },
                    Insn::Crypto(CryptoInstruction {
                        operation,
                        destination_xmm: 0,
                        source_xmm: 1,
                    }),
                    Insn::StoreUnaligned {
                        base: result,
                        source_xmm: 0,
                    },
                ],
                operands,
                &[MachineRegister::X86Xmm(0), MachineRegister::X86Xmm(1)],
                BINARY_MEM,
            ))
        }
        Kind::PackedSha256Rounds2 => {
            use crate::x86_64_encoding::crypto::{CryptoInstruction, CryptoOperation};
            let [delayed_state, working_state, message, result] = loop_regs::<4>(
                physical,
                alternative,
                Family::PackedSha256Rounds2,
                operands,
                4,
            )?;
            Ok(mem_spec(
                vec![
                    Insn::LoadUnaligned {
                        destination_xmm: 1,
                        base: delayed_state,
                    },
                    Insn::LoadUnaligned {
                        destination_xmm: 2,
                        base: working_state,
                    },
                    Insn::LoadUnaligned {
                        destination_xmm: 0,
                        base: message,
                    },
                    Insn::Crypto(CryptoInstruction {
                        operation: CryptoOperation::Sha256Rounds2,
                        destination_xmm: 1,
                        source_xmm: 2,
                    }),
                    Insn::StoreUnaligned {
                        base: result,
                        source_xmm: 1,
                    },
                ],
                operands,
                &[
                    MachineRegister::X86Xmm(0),
                    MachineRegister::X86Xmm(1),
                    MachineRegister::X86Xmm(2),
                ],
                MemEff::PackedTernary16BytesV1 {
                    a_pointer_operand: 0,
                    b_pointer_operand: 1,
                    c_pointer_operand: 2,
                    destination_pointer_operand: 3,
                },
            ))
        }
        Kind::PackedClmulStepU64x2 => {
            let [left, right, destination] = loop_regs::<3>(
                physical,
                alternative,
                Family::PackedClmulStepU64x2,
                operands,
                3,
            )?;
            let mut instructions = Vec::with_capacity(6);
            instructions.extend([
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
            ]);
            instructions.extend(carryless_fold(0, 1, 2, 0));
            instructions.push(Insn::VmovdquStore {
                base: destination,
                disp: 0,
                source_xmm: 2,
            });
            Ok(mem_spec(
                instructions,
                operands,
                &[
                    MachineRegister::X86Xmm(0),
                    MachineRegister::X86Xmm(1),
                    MachineRegister::X86Xmm(2),
                ],
                BINARY_MEM,
            ))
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
        Kind::PackedAbsDiffI16x8 => {
            let [left, right, destination] = loop_regs::<3>(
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
                        base: destination,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
                operands,
                &[
                    MachineRegister::X86Xmm(0),
                    MachineRegister::X86Xmm(1),
                    MachineRegister::X86Xmm(2),
                ],
                BINARY_MEM,
            ))
        }
        Kind::PackedMulHighRoundScaleI16x8 => {
            let [left, right, destination] = loop_regs::<3>(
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
                        base: destination,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
                operands,
                &[
                    MachineRegister::X86Xmm(0),
                    MachineRegister::X86Xmm(1),
                    MachineRegister::X86Xmm(2),
                ],
                BINARY_MEM,
            ))
        }
        Kind::PackedUdotU8x16ToU32x4 | Kind::PackedUdotU8x16ToU32x4Reg => {
            const CLOBBERS: &[MachineRegister] = &[
                MachineRegister::X86Xmm(0),
                MachineRegister::X86Xmm(1),
                MachineRegister::X86Xmm(2),
                MachineRegister::X86Xmm(3),
                MachineRegister::X86Xmm(4),
            ];
            if kind == Kind::PackedUdotU8x16ToU32x4 {
                let [left, right, destination] = loop_regs::<3>(
                    physical,
                    alternative,
                    Family::PackedUdotU8x16ToU32x4,
                    operands,
                    3,
                )?;
                let mut ops = Vec::with_capacity(12);
                ops.extend([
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
                ]);
                ops.extend(unsigned_dot(3, 4, 0, [0, 1, 2]));
                ops.push(Insn::VmovdquStore {
                    source_xmm: 0,
                    base: destination,
                    disp: 0,
                });
                return Ok(mem_spec(ops, operands, CLOBBERS, BINARY_MEM));
            }
            check_alt(physical, alternative, Family::PackedUdotU8x16ToU32x4Reg)?;
            let &[left, right, destination] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (left, right, destination) = (
                resolve_xmm(physical, left)?,
                resolve_xmm(physical, right)?,
                resolve_xmm(physical, destination)?,
            );
            // Preserve both inputs until both halves have been read, including when
            // the allocator aliases an input with the result or a scratch candidate.
            let mut free = (0..5).filter(|&candidate| candidate != left && candidate != right);
            let scratch = [(); 3].map(|_| {
                free.next()
                    .expect("five candidates minus at most two inputs")
            });
            let mut spec = pure_spec(
                unsigned_dot(left, right, destination, scratch).to_vec(),
                operands,
                2,
            );
            spec.clobbers = CLOBBERS;
            Ok(spec)
        }
        Kind::PackedUdotAddU8x16ToU32x4
        | Kind::PackedSdotAddI8x16ToI32x4
        | Kind::PackedUsdotAddU8I8x16ToI32x4
        | Kind::PackedUdotAddU8x16ToU32x4Reg
        | Kind::PackedSdotAddI8x16ToI32x4Reg
        | Kind::PackedUsdotAddU8I8x16ToI32x4Reg => {
            const CLOBBERS: &[MachineRegister] = &[
                MachineRegister::X86Xmm(0),
                MachineRegister::X86Xmm(1),
                MachineRegister::X86Xmm(2),
                MachineRegister::X86Xmm(3),
                MachineRegister::X86Xmm(4),
                MachineRegister::X86Xmm(5),
            ];
            let signed = matches!(
                kind,
                Kind::PackedSdotAddI8x16ToI32x4 | Kind::PackedSdotAddI8x16ToI32x4Reg
            );
            let mixed = matches!(
                kind,
                Kind::PackedUsdotAddU8I8x16ToI32x4 | Kind::PackedUsdotAddU8I8x16ToI32x4Reg
            );
            // Pure baseline SSE2 (+ VEX) 4-lane byte dot-product accumulate:
            // Requires 3 scratch XMM registers `[t0, t1, t2]` disjoint from `{a, b, acc}`.
            let emit_dot_add = |ops: &mut Vec<Insn>,
                                first: u8,
                                second: u8,
                                accumulator: u8,
                                destination: u8,
                                [t0, t1, t2]: [u8; 3]| {
                if mixed {
                    // Split the unsigned input into disjoint 7-bit and high-bit terms.
                    // Each pair fits i16, including 2 * 128 * -128 = -32768.
                    ops.extend([
                        Insn::Vpcmpeqw {
                            destination_xmm: t0,
                            left_xmm: t0,
                            right_xmm: t0,
                        },
                        Insn::VpsrlwImm {
                            destination_xmm: t1,
                            source_xmm: t0,
                            count: 9,
                        },
                        Insn::Vpackuswb {
                            destination_xmm: t1,
                            left_xmm: t1,
                            right_xmm: t1,
                        },
                        Insn::Vpand {
                            destination_xmm: t1,
                            left_xmm: first,
                            right_xmm: t1,
                        },
                        Insn::Vpxor {
                            destination_xmm: t2,
                            left_xmm: first,
                            right_xmm: t1,
                        },
                        Insn::Vpmaddubsw {
                            destination_xmm: t1,
                            left_xmm: t1,
                            right_xmm: second,
                        },
                        Insn::Vpmaddubsw {
                            destination_xmm: t2,
                            left_xmm: t2,
                            right_xmm: second,
                        },
                        Insn::VpsrlwImm {
                            destination_xmm: t0,
                            source_xmm: t0,
                            count: 15,
                        },
                        Insn::Vpmaddwd {
                            destination_xmm: t1,
                            left_xmm: t1,
                            right_xmm: t0,
                        },
                        Insn::Vpmaddwd {
                            destination_xmm: t2,
                            left_xmm: t2,
                            right_xmm: t0,
                        },
                        Insn::Vpaddd {
                            destination_xmm: t1,
                            left_xmm: t1,
                            right_xmm: t2,
                        },
                        Insn::Vpaddd {
                            destination_xmm: destination,
                            left_xmm: accumulator,
                            right_xmm: t1,
                        },
                    ]);
                    return;
                }
                ops.push(Insn::Vpxor {
                    destination_xmm: t0,
                    left_xmm: t0,
                    right_xmm: t0,
                });
                if signed {
                    // Sign-extend low 8 i8 -> i16 via unpack with zero in low byte + arithmetic >> 8.
                    ops.extend([
                        Insn::Vpunpcklbw {
                            destination_xmm: t1,
                            left_xmm: t0,
                            right_xmm: first,
                        },
                        Insn::VpsrawImm {
                            destination_xmm: t1,
                            source_xmm: t1,
                            count: 8,
                        },
                        Insn::Vpunpcklbw {
                            destination_xmm: t2,
                            left_xmm: t0,
                            right_xmm: second,
                        },
                        Insn::VpsrawImm {
                            destination_xmm: t2,
                            source_xmm: t2,
                            count: 8,
                        },
                        Insn::Vpmaddwd {
                            destination_xmm: t1,
                            left_xmm: t1,
                            right_xmm: t2,
                        },
                        Insn::Vpunpckhbw {
                            destination_xmm: t2,
                            left_xmm: t0,
                            right_xmm: first,
                        },
                        Insn::VpsrawImm {
                            destination_xmm: t2,
                            source_xmm: t2,
                            count: 8,
                        },
                        Insn::Vpunpckhbw {
                            destination_xmm: t0,
                            left_xmm: t0,
                            right_xmm: second,
                        },
                        Insn::VpsrawImm {
                            destination_xmm: t0,
                            source_xmm: t0,
                            count: 8,
                        },
                        Insn::Vpmaddwd {
                            destination_xmm: t2,
                            left_xmm: t2,
                            right_xmm: t0,
                        },
                    ]);
                } else {
                    // Zero-extend low/high 8 u8 -> u16 via unpack with zero in high byte.
                    ops.extend([
                        Insn::Vpunpcklbw {
                            destination_xmm: t1,
                            left_xmm: first,
                            right_xmm: t0,
                        },
                        Insn::Vpunpcklbw {
                            destination_xmm: t2,
                            left_xmm: second,
                            right_xmm: t0,
                        },
                        Insn::Vpmaddwd {
                            destination_xmm: t1,
                            left_xmm: t1,
                            right_xmm: t2,
                        },
                        Insn::Vpunpckhbw {
                            destination_xmm: t2,
                            left_xmm: first,
                            right_xmm: t0,
                        },
                        Insn::Vpunpckhbw {
                            destination_xmm: t0,
                            left_xmm: second,
                            right_xmm: t0,
                        },
                        Insn::Vpmaddwd {
                            destination_xmm: t2,
                            left_xmm: t2,
                            right_xmm: t0,
                        },
                    ]);
                }
                // Horizontally add adjacent 32-bit pairs in (t1=lo, t2=hi) -> 4x32-bit dot, then + acc:
                // t0 = [lo0, hi0, lo1, hi1], t2 = [lo2, hi2, lo3, hi3]
                // t1 = [lo0, lo2, hi0, hi2], t2 = [lo1, lo3, hi1, hi3]
                ops.extend([
                    Insn::Vpunpckldq {
                        destination_xmm: t0,
                        left_xmm: t1,
                        right_xmm: t2,
                    },
                    Insn::Vpunpckhdq {
                        destination_xmm: t2,
                        left_xmm: t1,
                        right_xmm: t2,
                    },
                    Insn::Vpunpckldq {
                        destination_xmm: t1,
                        left_xmm: t0,
                        right_xmm: t2,
                    },
                    Insn::Vpunpckhdq {
                        destination_xmm: t2,
                        left_xmm: t0,
                        right_xmm: t2,
                    },
                    Insn::Vpaddd {
                        destination_xmm: t1,
                        left_xmm: t1,
                        right_xmm: t2,
                    },
                    Insn::Vpaddd {
                        destination_xmm: destination,
                        left_xmm: accumulator,
                        right_xmm: t1,
                    },
                ]);
            };
            if matches!(
                kind,
                Kind::PackedUdotAddU8x16ToU32x4
                    | Kind::PackedSdotAddI8x16ToI32x4
                    | Kind::PackedUsdotAddU8I8x16ToI32x4
            ) {
                let family = if mixed {
                    Family::PackedUsdotAddU8I8x16ToI32x4
                } else if signed {
                    Family::PackedSdotAddI8x16ToI32x4
                } else {
                    Family::PackedUdotAddU8x16ToU32x4
                };
                let [first, second, accumulator, destination] =
                    loop_regs::<4>(physical, alternative, family, operands, 4)?;
                let mut ops = Vec::with_capacity(21);
                ops.extend([
                    Insn::VmovdquLoad {
                        destination_xmm: 3,
                        base: first,
                        disp: 0,
                    },
                    Insn::VmovdquLoad {
                        destination_xmm: 4,
                        base: second,
                        disp: 0,
                    },
                    Insn::VmovdquLoad {
                        destination_xmm: 5,
                        base: accumulator,
                        disp: 0,
                    },
                ]);
                emit_dot_add(&mut ops, 3, 4, 5, 0, [0, 1, 2]);
                ops.push(Insn::VmovdquStore {
                    source_xmm: 0,
                    base: destination,
                    disp: 0,
                });
                const TERNARY_MEM: MemEff = MemEff::PackedTernary16BytesV1 {
                    a_pointer_operand: 0,
                    b_pointer_operand: 1,
                    c_pointer_operand: 2,
                    destination_pointer_operand: 3,
                };
                return Ok(mem_spec(ops, operands, CLOBBERS, TERNARY_MEM));
            }
            let family = if mixed {
                Family::PackedUsdotAddU8I8x16ToI32x4Reg
            } else if signed {
                Family::PackedSdotAddI8x16ToI32x4Reg
            } else {
                Family::PackedUdotAddU8x16ToU32x4Reg
            };
            check_alt(physical, alternative, family)?;
            let &[a_id, b_id, acc_id, d_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let (first, second, accumulator, destination) = (
                resolve_xmm(physical, a_id)?,
                resolve_xmm(physical, b_id)?,
                resolve_xmm(physical, acc_id)?,
                resolve_xmm(physical, d_id)?,
            );
            let mut free = (0_u8..6).filter(|&candidate| {
                candidate != first && candidate != second && candidate != accumulator
            });
            let scratch = [(); 3].map(|_| {
                free.next()
                    .expect("six candidates minus at most three inputs")
            });
            let mut ops = Vec::with_capacity(17);
            emit_dot_add(&mut ops, first, second, accumulator, destination, scratch);
            let mut spec = pure_spec(ops, operands, 3);
            spec.clobbers = CLOBBERS;
            Ok(spec)
        }
        Kind::PackedTblU8x16 => {
            let [table, indices, destination] =
                loop_regs::<3>(physical, alternative, Family::PackedTblU8x16, operands, 3)?;
            let mut instructions = Vec::with_capacity(10);
            instructions.push(Insn::VmovdquLoad {
                destination_xmm: 1,
                base: indices,
                disp: 0,
            });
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
                    base: destination,
                    disp: 0,
                    source_xmm: 0,
                },
            ]);
            Ok(mem_spec(instructions, operands, XMM01, BINARY_MEM))
        }
        Kind::PackedTableLookup2U8x16 => {
            const CLOBBERS: &[MachineRegister] = &[
                MachineRegister::X86Xmm(0),
                MachineRegister::X86Xmm(1),
                MachineRegister::X86Xmm(2),
                MachineRegister::X86Xmm(3),
                MachineRegister::X86Xmm(4),
                MachineRegister::X86Xmm(5),
            ];
            let [t0_ptr, t1_ptr, idx_ptr, dst_ptr] = loop_regs::<4>(
                physical,
                alternative,
                Family::PackedTableLookup2U8x16,
                operands,
                4,
            )?;
            let mut instructions = Vec::with_capacity(25);
            instructions.extend([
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
            ]);
            append_table_lookup_2_u8x16(&mut instructions, 0, 1, 2, 0, [3, 4, 5]);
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
        Kind::PackedMovemaskU8x16 | Kind::PackedMovemaskU32x4 | Kind::PackedMovemaskU64x2 => {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let family = match kind {
                Kind::PackedMovemaskU8x16 => Family::PackedMovemaskU8x16,
                Kind::PackedMovemaskU32x4 => Family::PackedMovemaskU32x4,
                Kind::PackedMovemaskU64x2 => Family::PackedMovemaskU64x2,
                _ => unreachable!(),
            };
            let [source, destination, scratch] =
                loop_regs::<3>(physical, alternative, family, operands, 2)?;
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let movemask_insn = match kind {
                Kind::PackedMovemaskU8x16 => Insn::Vpmovmskb {
                    destination_gpr: scratch,
                    source_xmm: 0,
                },
                Kind::PackedMovemaskU32x4 => Insn::Vmovmskps {
                    destination_gpr: scratch,
                    source_xmm: 0,
                },
                Kind::PackedMovemaskU64x2 => Insn::Vmovmskpd {
                    destination_gpr: scratch,
                    source_xmm: 0,
                },
                _ => unreachable!(),
            };
            Ok(PackedSpec {
                instructions: vec![
                    Insn::VmovdquLoad {
                        destination_xmm: 0,
                        base: source,
                        disp: 0,
                    },
                    movemask_insn,
                    Insn::StoreDwordFromGpr {
                        base: destination,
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
        Kind::PackedBitSelectF32x4 => {
            const XMM012: &[MachineRegister] = &[
                MachineRegister::X86Xmm(0),
                MachineRegister::X86Xmm(1),
                MachineRegister::X86Xmm(2),
            ];
            const TERNARY_MEM: MemEff = MemEff::PackedTernary16BytesV1 {
                a_pointer_operand: 0,
                b_pointer_operand: 1,
                c_pointer_operand: 2,
                destination_pointer_operand: 3,
            };
            let [mask, when_true, when_false, destination] = loop_regs::<4>(
                physical,
                alternative,
                Family::PackedBitSelectF32x4,
                operands,
                4,
            )?;
            Ok(mem_spec(
                vec![
                    Insn::VmovdquLoad {
                        destination_xmm: 0,
                        base: mask,
                        disp: 0,
                    },
                    Insn::VmovdquLoad {
                        destination_xmm: 1,
                        base: when_true,
                        disp: 0,
                    },
                    Insn::VmovdquLoad {
                        destination_xmm: 2,
                        base: when_false,
                        disp: 0,
                    },
                    Insn::Vpand {
                        destination_xmm: 1,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                    Insn::Vpandn {
                        destination_xmm: 2,
                        left_xmm: 0,
                        right_xmm: 2,
                    },
                    Insn::Vpor {
                        destination_xmm: 0,
                        left_xmm: 1,
                        right_xmm: 2,
                    },
                    Insn::VmovdquStore {
                        base: destination,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
                operands,
                XMM012,
                TERNARY_MEM,
            ))
        }
        Kind::PackedFmaF32x4 | Kind::PackedFmaF64x2 => {
            const XMM012: &[MachineRegister] = &[
                MachineRegister::X86Xmm(0),
                MachineRegister::X86Xmm(1),
                MachineRegister::X86Xmm(2),
            ];
            const TERNARY_MEM: MemEff = MemEff::PackedTernary16BytesV1 {
                a_pointer_operand: 0,
                b_pointer_operand: 1,
                c_pointer_operand: 2,
                destination_pointer_operand: 3,
            };
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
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
            let [first, second, third, destination] =
                loop_regs::<4>(physical, alternative, family, operands, 4)?;
            Ok(mem_spec(
                vec![
                    Insn::VmovdquLoad {
                        destination_xmm: 0,
                        base: third,
                        disp: 0,
                    },
                    Insn::VmovdquLoad {
                        destination_xmm: 1,
                        base: first,
                        disp: 0,
                    },
                    Insn::VmovdquLoad {
                        destination_xmm: 2,
                        base: second,
                        disp: 0,
                    },
                    fma_insn,
                    Insn::VmovdquStore {
                        base: destination,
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
            let [left, right, destination] = loop_regs::<3>(
                physical,
                alternative,
                Family::PackedShuffleI16x8,
                operands,
                3,
            )?;
            let mut insns = Vec::with_capacity(5);
            insns.extend([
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
            ]);
            push_fast_shuffle(&mut insns, pattern, 0, 0, 1);
            insns.push(Insn::VmovdquStore {
                base: destination,
                disp: 0,
                source_xmm: 0,
            });
            Ok(mem_spec(insns, operands, XMM01, BINARY_MEM))
        }
        Kind::PackedShuffleGeneralI16x8 { lanes } => {
            if lanes.iter().any(|&lane| lane >= 16) {
                return Err(Error::EncodedFormMismatch);
            }
            let [left, right, destination, scratch] = loop_regs::<4>(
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
                base: destination,
                disp: 0,
                source_xmm: 2,
            });
            Ok(PackedSpec {
                instructions: insns,
                reads: operands[..3].to_vec(),
                writes: vec![operands[3]],
                ext_reads: vec![0, 1, 2],
                ext_writes: vec![3],
                clobbers: &[
                    MachineRegister::X86Xmm(0),
                    MachineRegister::X86Xmm(1),
                    MachineRegister::X86Xmm(2),
                ],
                memory: BINARY_MEM,
                trap: Trap::MayArchitecturalFaultV1,
            })
        }
        Kind::PackedShiftRightArithmeticI16x8 { count }
        | Kind::PackedShiftLeftU32x4 { count }
        | Kind::PackedShiftRightArithmeticI32x4 { count }
        | Kind::PackedShiftRightLogicalU32x4 { count }
        | Kind::PackedShiftLeftI16x8 { count }
        | Kind::PackedShiftRightLogicalI16x8 { count }
        | Kind::PackedShiftLeftU64x2 { count }
        | Kind::PackedShiftRightLogicalU64x2 { count }
        | Kind::PackedShiftLeftBytesU8x16 { count }
        | Kind::PackedShiftRightBytesU8x16 { count } => {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let max_count = match kind {
                Kind::PackedShiftRightArithmeticI16x8 { .. }
                | Kind::PackedShiftLeftI16x8 { .. }
                | Kind::PackedShiftRightLogicalI16x8 { .. }
                | Kind::PackedShiftLeftBytesU8x16 { .. }
                | Kind::PackedShiftRightBytesU8x16 { .. } => 16,
                Kind::PackedShiftLeftU64x2 { .. } | Kind::PackedShiftRightLogicalU64x2 { .. } => 64,
                _ => 32,
            };
            if count >= max_count {
                return Err(Error::EncodedFormMismatch);
            }
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let (family, shift_insn) = match kind {
                Kind::PackedShiftRightArithmeticI16x8 { .. } => (
                    Family::PackedShiftRightArithmeticI16x8,
                    Insn::VpsrawImm {
                        destination_xmm: 0,
                        source_xmm: 0,
                        count,
                    },
                ),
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
            let [source, destination] = loop_regs::<2>(physical, alternative, family, operands, 2)?;
            Ok(mem_spec(
                vec![
                    Insn::VmovdquLoad {
                        destination_xmm: 0,
                        base: source,
                        disp: 0,
                    },
                    shift_insn,
                    Insn::VmovdquStore {
                        base: destination,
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
            let [source, destination] = loop_regs::<2>(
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
                        base: source,
                        disp: 0,
                    },
                    Insn::Vpshufd {
                        destination_xmm: 0,
                        source_xmm: 0,
                        control,
                    },
                    Insn::VmovdquStore {
                        base: destination,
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
        | Kind::PackedNegF32x4
        | Kind::PackedSqrtF64x2
        | Kind::PackedConvertI32x4ToF32x4
        | Kind::PackedConvertF32x4ToI32x4Saturating
        | Kind::PackedWidenU8x8ToI16x8
        | Kind::PackedNarrowI16x8ToU8x8Saturating
        | Kind::PackedLoadI16x4ZeroExtend
        | Kind::PackedWidenU8x4ToI16x8
        | Kind::PackedNarrowI16x8ToU8x4Saturating => {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let (family, clobbers, memory) = match kind {
                Kind::PackedAbsI16x8 => (Family::PackedAbsI16x8, XMM0, UNARY_16_16),
                Kind::PackedAbsI8x16 => (Family::PackedAbsI8x16, XMM0, UNARY_16_16),
                Kind::PackedAbsI32x4 => (Family::PackedAbsI32x4, XMM0, UNARY_16_16),
                Kind::PackedSqrtF32x4 => (Family::PackedSqrtF32x4, XMM0, UNARY_16_16),
                Kind::PackedNegF32x4 => (Family::PackedNegF32x4, XMM01, UNARY_16_16),
                Kind::PackedSqrtF64x2 => (Family::PackedSqrtF64x2, XMM0, UNARY_16_16),
                Kind::PackedConvertI32x4ToF32x4 => {
                    (Family::PackedConvertI32x4ToF32x4, XMM0, UNARY_16_16)
                }
                Kind::PackedConvertF32x4ToI32x4Saturating => (
                    Family::PackedConvertF32x4ToI32x4Saturating,
                    &[
                        MachineRegister::X86Xmm(0),
                        MachineRegister::X86Xmm(1),
                        MachineRegister::X86Xmm(2),
                        MachineRegister::X86Xmm(3),
                    ][..],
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
            let [source, destination] = loop_regs::<2>(physical, alternative, family, operands, 2)?;
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let insns = match kind {
                Kind::PackedAbsI16x8 => vec![
                    Insn::VmovdquLoad {
                        destination_xmm: 0,
                        base: source,
                        disp: 0,
                    },
                    Insn::Vpabsw {
                        destination_xmm: 0,
                        source_xmm: 0,
                    },
                    Insn::VmovdquStore {
                        base: destination,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
                Kind::PackedAbsI8x16 => vec![
                    Insn::VmovdquLoad {
                        destination_xmm: 0,
                        base: source,
                        disp: 0,
                    },
                    Insn::Vpabsb {
                        destination_xmm: 0,
                        source_xmm: 0,
                    },
                    Insn::VmovdquStore {
                        base: destination,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
                Kind::PackedAbsI32x4 => vec![
                    Insn::VmovdquLoad {
                        destination_xmm: 0,
                        base: source,
                        disp: 0,
                    },
                    Insn::Vpabsd {
                        destination_xmm: 0,
                        source_xmm: 0,
                    },
                    Insn::VmovdquStore {
                        base: destination,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
                Kind::PackedSqrtF32x4 => vec![
                    Insn::VmovdquLoad {
                        destination_xmm: 0,
                        base: source,
                        disp: 0,
                    },
                    Insn::Vsqrtps {
                        destination_xmm: 0,
                        source_xmm: 0,
                    },
                    Insn::VmovdquStore {
                        base: destination,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
                Kind::PackedNegF32x4 => vec![
                    Insn::VmovdquLoad {
                        destination_xmm: 0,
                        base: source,
                        disp: 0,
                    },
                    Insn::Vpcmpeqd {
                        destination_xmm: 1,
                        left_xmm: 1,
                        right_xmm: 1,
                    },
                    Insn::VpslldImm {
                        destination_xmm: 1,
                        source_xmm: 1,
                        count: 31,
                    },
                    Insn::Vpxor {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 1,
                    },
                    Insn::VmovdquStore {
                        base: destination,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
                Kind::PackedSqrtF64x2 => vec![
                    Insn::VmovdquLoad {
                        destination_xmm: 0,
                        base: source,
                        disp: 0,
                    },
                    Insn::Vsqrtpd {
                        destination_xmm: 0,
                        source_xmm: 0,
                    },
                    Insn::VmovdquStore {
                        base: destination,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
                Kind::PackedConvertI32x4ToF32x4 => vec![
                    Insn::VmovdquLoad {
                        destination_xmm: 0,
                        base: source,
                        disp: 0,
                    },
                    Insn::Vcvtdq2ps {
                        destination_xmm: 0,
                        source_xmm: 0,
                    },
                    Insn::VmovdquStore {
                        base: destination,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
                Kind::PackedConvertF32x4ToI32x4Saturating => {
                    let mut ops = Vec::with_capacity(8);
                    ops.push(Insn::VmovdquLoad {
                        destination_xmm: 0,
                        base: source,
                        disp: 0,
                    });
                    ops.extend(width_changes::saturating_f32x4_to_i32x4_insns(1));
                    ops.push(Insn::VmovdquStore {
                        base: destination,
                        disp: 0,
                        source_xmm: 1,
                    });
                    ops
                }
                Kind::PackedWidenU8x8ToI16x8 => vec![
                    Insn::VmovqLoad {
                        destination_xmm: 0,
                        base: source,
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
                        base: destination,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
                Kind::PackedWidenU8x4ToI16x8 => vec![
                    Insn::VmovdLoad {
                        destination_xmm: 0,
                        base: source,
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
                        base: destination,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
                Kind::PackedNarrowI16x8ToU8x8Saturating => vec![
                    Insn::VmovdquLoad {
                        destination_xmm: 0,
                        base: source,
                        disp: 0,
                    },
                    Insn::Vpackuswb {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 0,
                    },
                    Insn::VmovqStore {
                        base: destination,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
                Kind::PackedNarrowI16x8ToU8x4Saturating => vec![
                    Insn::VmovdquLoad {
                        destination_xmm: 0,
                        base: source,
                        disp: 0,
                    },
                    Insn::Vpackuswb {
                        destination_xmm: 0,
                        left_xmm: 0,
                        right_xmm: 0,
                    },
                    Insn::VmovdStore {
                        base: destination,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
                _ => vec![
                    Insn::VmovqLoad {
                        destination_xmm: 0,
                        base: source,
                        disp: 0,
                    },
                    Insn::VmovdquStore {
                        base: destination,
                        disp: 0,
                        source_xmm: 0,
                    },
                ],
            };
            Ok(mem_spec(insns, operands, clobbers, memory))
        }
        _ => register_ops::spec(physical, kind, alternative, operands),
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

fn resolve_clobber_units(
    physical: &ValidatedPhysicalRegisterModel,
    registers: &[MachineRegister],
) -> Result<Vec<register_model::RegisterUnitId>, Error> {
    if registers.is_empty() {
        return Ok(Vec::new());
    }
    if physical.identity() != crate::canonical_x86_64_physical_register_model_identity() {
        return Err(Error::NonCanonicalPhysicalModel);
    }
    let units_for = |register| {
        let id = target_x86_64::x86_64_fixed_register_view(physical, register)?;
        Some(physical.model().view(id)?.units.as_slice())
    };
    // Most packed forms clobber a contiguous prefix `xmm0..xmmN` (N <= 8);
    // cache those sorted unit sets once to avoid per-instruction model lookups.
    if registers.len() <= 8
        && registers
            .iter()
            .enumerate()
            .all(|(index, &register)| register == MachineRegister::X86Xmm(index as u8))
    {
        static PREFIXES: std::sync::OnceLock<[Vec<register_model::RegisterUnitId>; 9]> =
            std::sync::OnceLock::new();
        let prefixes = PREFIXES.get_or_init(|| {
            std::array::from_fn(|count| {
                let mut units = Vec::with_capacity(count);
                for index in 0..count {
                    units.extend_from_slice(
                        units_for(MachineRegister::X86Xmm(index as u8))
                            .expect("canonical XMM view"),
                    );
                }
                register_model::sorted_units(units)
            })
        });
        return Ok(prefixes[registers.len()].clone());
    }
    let mut units = Vec::with_capacity(registers.len());
    for &register in registers {
        units.extend_from_slice(units_for(register).ok_or(Error::NonCanonicalPhysicalModel)?);
    }
    Ok(register_model::sorted_units(units))
}

fn build_validated(
    physical: &ValidatedPhysicalRegisterModel,
    spec: PackedSpec,
    bytes: Vec<u8>,
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    let implicit_unit_clobbers = resolve_clobber_units(physical, spec.clobbers)?;
    Ok(ValidatedX86_64SelectedFormEncoding {
        bytes,
        footprint: X86_64SelectedFormFootprint {
            register_reads: spec.reads,
            register_writes: spec.writes,
            writes_rflags: false,
            encoded: MachineEncodedEffects {
                external_operand_reads: spec.ext_reads,
                external_operand_writes: spec.ext_writes,
                implicit_state: selected_instructions::ImplicitMachineState::None,
                implicit_unit_uses: Vec::new(),
                implicit_unit_defs: Vec::new(),
                implicit_unit_clobbers,
                memory: spec.memory,
                stack: MachineEncodedStackEffect::UnchangedV1,
                trap: spec.trap,
                control: MachineEncodedControlEffect::FallThroughV1,
            },
        },
    })
}

struct VectorTransfer {
    family: Family,
    is_load: bool,
    byte_count: u16,         // Transfer width in bytes: 4, 8, 16, or 32.
    index_scale: Option<u8>, // `Some(scale)` (1/2/4/8) for SIB-indexed transfers; `None` for `[base + disp]`.
    byte_offset: i32,        // Signed byte displacement added to the base (and scaled index).
}

impl VectorTransfer {
    fn for_kind(kind: Kind) -> Result<Option<Self>, Error> {
        // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
        #[allow(clippy::wildcard_enum_match_arm)]
        let matched = match kind {
            Kind::PackedLoad128 { byte_offset } | Kind::PackedStore128 { byte_offset } => {
                let is_load = matches!(kind, Kind::PackedLoad128 { .. });
                let family = if is_load {
                    Family::PackedLoad128
                } else {
                    Family::PackedStore128
                };
                let offset = i32::try_from(byte_offset).map_err(|_| Error::EncodedFormMismatch)?;
                Some((family, is_load, 16, None, offset))
            }
            Kind::PackedLoad32ZeroExtendIndexed => {
                Some((Family::PackedLoad32ZeroExtendIndexed, true, 4, Some(4), 0))
            }
            Kind::PackedLoad32ScaledIndexed { byte_offset, scale } => Some((
                Family::PackedLoad32ScaledIndexed,
                true,
                4,
                Some(scale),
                byte_offset,
            )),
            Kind::PackedLoad64ZeroExtendIndexed { byte_offset, scale } => Some((
                Family::PackedLoad64ZeroExtendIndexed,
                true,
                8,
                Some(scale),
                byte_offset,
            )),
            Kind::PackedStore32Indexed => {
                Some((Family::PackedStore32Indexed, false, 4, Some(4), 0))
            }
            Kind::PackedStore64Indexed { byte_offset, scale } => Some((
                Family::PackedStore64Indexed,
                false,
                8,
                Some(scale),
                byte_offset,
            )),
            Kind::PackedLoad128Indexed { byte_offset, scale } => Some((
                Family::PackedLoad128Indexed,
                true,
                16,
                Some(scale),
                byte_offset,
            )),
            Kind::PackedStore128Indexed { byte_offset, scale } => Some((
                Family::PackedStore128Indexed,
                false,
                16,
                Some(scale),
                byte_offset,
            )),
            Kind::PackedLoad256Indexed { byte_offset, scale } => Some((
                Family::PackedLoad256Indexed,
                true,
                32,
                Some(scale),
                byte_offset,
            )),
            Kind::PackedStore256Indexed { byte_offset, scale } => Some((
                Family::PackedStore256Indexed,
                false,
                32,
                Some(scale),
                byte_offset,
            )),
            _ => None,
        };
        let Some((family, is_load, byte_count, index_scale, byte_offset)) = matched else {
            return Ok(None);
        };
        Ok(Some(Self {
            family,
            is_load,
            byte_count,
            index_scale,
            byte_offset,
        }))
    }
}

fn encode_vector_transfer(
    physical: &ValidatedPhysicalRegisterModel,
    transfer: VectorTransfer,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    use super::emit::{append_base_displacement, modrm, rex};
    let VectorTransfer {
        family,
        is_load,
        byte_count,
        index_scale,
        byte_offset,
    } = transfer;
    check_alt(physical, alternative, family)?;
    let (base_id, index, vec_id) = match (index_scale, operands) {
        (None, &[base, vector]) => (base, 0, vector),
        (Some(scale), &[base, index, vector]) => {
            let index = resolve_gpr(physical, index)?;
            // The SIB no-index sentinel is RSP. R12 remains legal with REX.X or VEX.X.
            if index == 4 || !matches!(scale, 1 | 2 | 4 | 8) {
                return Err(Error::EncodedFormMismatch);
            }
            (base, index, vector)
        }
        _ => return Err(Error::OperandCountMismatch),
    };
    let base = resolve_gpr(physical, base_id)?;
    let vector = if byte_count == 32 {
        avx2_vector256::resolve_ymm(physical, vec_id)?
    } else {
        resolve_xmm(physical, vec_id)?
    };
    let mut bytes = Vec::with_capacity(10);
    if vector >= 16 {
        if byte_count != 16 || index_scale.is_some() {
            return Err(Error::EncodedFormMismatch);
        }
        let instruction = if is_load {
            Insn::VmovdquLoad {
                destination_xmm: vector,
                base,
                disp: byte_offset,
            }
        } else {
            Insn::VmovdquStore {
                source_xmm: vector,
                base,
                disp: byte_offset,
            }
        };
        instruction
            .encode(&mut bytes)
            .ok_or(Error::EncodedFormMismatch)?;
    } else {
        let opcode = match byte_count {
            4 => {
                if is_load {
                    0x6e
                } else {
                    0x7e
                }
            }
            8 => {
                if is_load {
                    0x7e
                } else {
                    0xd6
                }
            }
            _ => {
                if is_load {
                    0x6f
                } else {
                    0x7f
                }
            }
        };
        let legacy_sse =
            matches!(byte_count, 8 | 16) || family == Family::PackedLoad32ScaledIndexed;
        if legacy_sse {
            // MOVD (scaled), MOVQ, and MOVDQU must also run without AVX.
            bytes.push(match (byte_count, is_load) {
                (4, _) => 0x66,
                (8, true) => 0xf3,
                (8, false) => 0x66,
                _ => 0xf3,
            });
            let prefix = rex(false, vector, index, base);
            if prefix != 0x40 {
                bytes.push(prefix);
            }
            bytes.push(0x0f);
        } else {
            // VMOVD uses VEX.128.66 and VMOVDQU uses VEX.256.F3.
            let vex_flags = if byte_count == 4 { 0x79 } else { 0x7e };
            let inverted_register = (!(vector >> 3) & 1) << 7;
            if index < 8 && base < 8 {
                bytes.extend_from_slice(&[0xc5, inverted_register | vex_flags]);
            } else {
                let inverted_index = (!(index >> 3) & 1) << 6;
                let inverted_base = (!(base >> 3) & 1) << 5;
                bytes.extend_from_slice(&[
                    0xc4,
                    inverted_register | inverted_index | inverted_base | 0x01,
                    vex_flags,
                ]);
            }
        }
        bytes.push(opcode);
        if let Some(scale) = index_scale {
            let mode = if byte_offset == 0 && (base & 7) != 5 {
                0
            } else if i8::try_from(byte_offset).is_ok() {
                1
            } else {
                2
            };
            bytes.push(modrm(mode, vector, 4));
            bytes.push(((scale.trailing_zeros() as u8) << 6) | ((index & 7) << 3) | (base & 7));
            match mode {
                1 => bytes.push(byte_offset as i8 as u8),
                2 => bytes.extend_from_slice(&byte_offset.to_le_bytes()),
                _ => {}
            }
        } else {
            append_base_displacement(&mut bytes, vector, base, byte_offset);
        }
    }
    let inputs = operands.len() - usize::from(is_load);
    let spec = PackedSpec {
        instructions: Vec::new(),
        reads: operands[..inputs].to_vec(),
        writes: operands[inputs..].to_vec(),
        ext_reads: (0..inputs as u16).collect(),
        ext_writes: (inputs as u16..operands.len() as u16).collect(),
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
    };
    build_validated(physical, spec, bytes)
}

fn check_vector_bank(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    operands: &[RegisterViewId],
) -> Result<(), Error> {
    if operands
        .iter()
        .any(|&view| target_x86_64::X86VectorBank::requires_vl(physical, view))
        && kind.evex_vl_requirement().is_none()
    {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(())
}

pub(super) fn encode(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    check_vector_bank(physical, kind, operands)?;
    if avx2_vector256::handles(kind) {
        return avx2_vector256::encode(physical, kind, alternative, operands);
    }
    if let Some(transfer) = VectorTransfer::for_kind(kind)? {
        return encode_vector_transfer(physical, transfer, alternative, operands);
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
    check_vector_bank(physical, kind, operands)?;
    if avx2_vector256::handles(kind) {
        return avx2_vector256::validate(physical, kind, alternative, operands, bytes);
    }
    if let Some(transfer) = VectorTransfer::for_kind(kind)? {
        let expected = encode_vector_transfer(physical, transfer, alternative, operands)?;
        if bytes != expected.bytes() {
            return Err(Error::EncodedFormMismatch);
        }
        return Ok(expected);
    }
    let spec = spec(physical, kind, alternative, operands)?;
    let expected = encode_spec(&spec)?;
    if bytes != expected {
        return Err(Error::EncodedFormMismatch);
    }
    build_validated(physical, spec, expected)
}

mod float_minmax;
use float_minmax::{FloatLanes, MINMAX_LEN, float_minmax_num_insns};

#[cfg(test)]
mod tests;
