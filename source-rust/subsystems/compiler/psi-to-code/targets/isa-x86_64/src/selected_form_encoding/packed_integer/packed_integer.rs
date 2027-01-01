// Encodes and validates x86-64 XMM/YMM/ZMM operations, vector transfers,
// and the remaining memory forms for cryptography, planar shuffles,
// zero-extension, byte comparisons, movemasks, and mixed dot products.
//
// Each non-transfer form lowers to a `PackedSpec` — a sequence of
// `x86_64_encoding::packed_integer::Instruction` values paired with its
// explicit operand reads/writes, implicit clobbers, memory effect, and trap
// behavior — then encodes to bytes and validates by exact byte equality.
// Submodules partition the catalog by domain: `avx2_vector256` (256-bit YMM,
// 512-bit ZMM, and `vzeroupper`), `planar_u8` (3-/4-channel RGB/RGBA planar
// shuffles), `register_ops` (128-bit register forms,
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

// Like Intel syntax, put the destination first, then the source registers.
// The digit counts registers. Keep any immediate named to distinguish a
// shift count, shuffle control or comparison predicate from a register.
macro_rules! xmm2 {
    (
        $instruction:ident, $destination:expr, $source:expr
        $(, $field:ident = $value:expr)? $(,)?
    ) => {
        Insn::$instruction {
            destination_xmm: $destination,
            source_xmm: $source,
            $($field: $value,)?
        }
    };
}

macro_rules! xmm3 {
    (
        $instruction:ident, $destination:expr, $left:expr, $right:expr
        $(, $field:ident = $value:expr)? $(,)?
    ) => {
        Insn::$instruction {
            destination_xmm: $destination,
            left_xmm: $left,
            right_xmm: $right,
            $($field: $value,)?
        }
    };
}

macro_rules! ymm2 {
    (
        $instruction:ident, $destination:expr, $source:expr
        $(, $field:ident = $value:expr)? $(,)?
    ) => {
        Insn::$instruction {
            destination_ymm: $destination,
            source_ymm: $source,
            $($field: $value,)?
        }
    };
}

macro_rules! ymm3 {
    (
        $instruction:ident, $destination:expr, $left:expr, $right:expr
        $(, $field:ident = $value:expr)? $(,)?
    ) => {
        Insn::$instruction {
            destination_ymm: $destination,
            left_ymm: $left,
            right_ymm: $right,
            $($field: $value,)?
        }
    };
}

mod avx2_vector256;
mod planar_u8;
mod register_ops;
mod width_changes;

enum Clobbers {
    Static(&'static [MachineRegister]),
    Ymm0To3,
    YmmHigh,
}

struct PackedSpec {
    instructions: Vec<Insn>, // Ordered x86-64 SIMD instructions to emit for this selected form.
    reads: Vec<RegisterViewId>, // Explicit operand views read by the sequence.
    writes: Vec<RegisterViewId>, // Explicit operand views written by the sequence.
    ext_reads: Vec<u16>,     // Operand-list indices corresponding to `reads`.
    ext_writes: Vec<u16>,    // Operand-list indices corresponding to `writes`.
    clobbers: Clobbers, // Scratch registers or high-lane units clobbered outside explicit operands.
    memory: MemEff,     // Pointer/vector memory access summary for scheduling and verification.
    trap: Trap,         // Architectural fault behavior (`NeverV1` for register-only forms).
}

impl PackedSpec {
    fn with_clobbers(mut self, clobbers: Clobbers) -> Self {
        self.clobbers = clobbers;
        self
    }

    fn with_regs(self, registers: &'static [MachineRegister]) -> Self {
        self.with_clobbers(Clobbers::Static(registers))
    }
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

fn resolve_bank(
    bank: target_x86_64::X86VectorBank,
    physical: &ValidatedPhysicalRegisterModel,
    view_id: RegisterViewId,
) -> Result<u8, Error> {
    bank.encoding(physical, view_id)
        .ok_or(Error::EncodedFormMismatch)
}

fn resolve_xmm(
    physical: &ValidatedPhysicalRegisterModel,
    view_id: RegisterViewId,
) -> Result<u8, Error> {
    resolve_bank(target_x86_64::X86VectorBank::Xmm, physical, view_id)
}

fn resolve_ymm(
    physical: &ValidatedPhysicalRegisterModel,
    view_id: RegisterViewId,
) -> Result<u8, Error> {
    resolve_bank(target_x86_64::X86VectorBank::Ymm, physical, view_id)
}

fn resolve_zmm(
    physical: &ValidatedPhysicalRegisterModel,
    view_id: RegisterViewId,
) -> Result<u8, Error> {
    resolve_bank(target_x86_64::X86VectorBank::Zmm, physical, view_id)
}

fn resolve_exact_bank<const N: usize>(
    bank: target_x86_64::X86VectorBank,
    physical: &ValidatedPhysicalRegisterModel,
    operands: &[RegisterViewId],
) -> Result<[u8; N], Error> {
    if operands.len() != N {
        return Err(Error::OperandCountMismatch);
    }
    let mut resolved = [0u8; N];
    for (slot, &operand) in resolved.iter_mut().zip(operands) {
        *slot = resolve_bank(bank, physical, operand)?;
    }
    Ok(resolved)
}

fn resolve_xmms<const N: usize>(
    physical: &ValidatedPhysicalRegisterModel,
    operands: &[RegisterViewId],
) -> Result<[u8; N], Error> {
    resolve_exact_bank(target_x86_64::X86VectorBank::Xmm, physical, operands)
}

fn resolve_ymms<const N: usize>(
    physical: &ValidatedPhysicalRegisterModel,
    operands: &[RegisterViewId],
) -> Result<[u8; N], Error> {
    resolve_exact_bank(target_x86_64::X86VectorBank::Ymm, physical, operands)
}

fn resolve_zmms<const N: usize>(
    physical: &ValidatedPhysicalRegisterModel,
    operands: &[RegisterViewId],
) -> Result<[u8; N], Error> {
    resolve_exact_bank(target_x86_64::X86VectorBank::Zmm, physical, operands)
}

fn vmovdqu_load(destination_xmm: u8, base: u8, disp: i32) -> Insn {
    Insn::VmovdquLoad {
        destination_xmm,
        base,
        disp,
    }
}

fn vmovdqu_store(base: u8, disp: i32, source_xmm: u8) -> Insn {
    Insn::VmovdquStore {
        base,
        disp,
        source_xmm,
    }
}

fn vmovq_load(destination_xmm: u8, base: u8, disp: i32) -> Insn {
    Insn::VmovqLoad {
        destination_xmm,
        base,
        disp,
    }
}

// Compute the low product into scratch before writing the result in case it aliases an input.
fn carryless_fold(left: u8, right: u8, result: u8, scratch: u8) -> [Insn; 3] {
    [
        xmm3!(Vpclmulqdq, scratch, left, right, immediate = 0x00),
        xmm3!(Vpclmulqdq, result, left, right, immediate = 0x11),
        xmm3!(Vpxor, result, scratch, result),
    ]
}

// a + b - 2 * min(a, b) preserves the unsigned distance modulo 2^16.
// Compute the minimum before writing the result in case it aliases an input.
fn signed_word_distance(left: u8, right: u8, result: u8, scratch: u8) -> [Insn; 4] {
    [
        xmm3!(Vpminsw, scratch, left, right),
        xmm3!(Vpaddw, result, left, right),
        xmm3!(Vpaddw, scratch, scratch, scratch),
        xmm3!(Vpsubw, result, result, scratch),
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
    let widen = |destination, source| xmm2!(Vpmovzxbw, destination, source);
    let upper = |destination, source| xmm3!(Vpunpckhqdq, destination, source, source);
    let pairs = |destination, left, right| xmm3!(Vpmaddwd, destination, left, right);
    [
        widen(lower_half_xmm, left),
        widen(right_scratch_xmm, right),
        pairs(lower_half_xmm, lower_half_xmm, right_scratch_xmm),
        upper(upper_half_xmm, left),
        upper(right_scratch_xmm, right),
        widen(upper_half_xmm, upper_half_xmm),
        widen(right_scratch_xmm, right_scratch_xmm),
        pairs(upper_half_xmm, upper_half_xmm, right_scratch_xmm),
        xmm3!(Vphaddd, result, lower_half_xmm, upper_half_xmm),
    ]
}

fn pick_xmm_scratches<const N: usize>(limit: u8, excluded: &[u8]) -> [u8; N] {
    let mut free = (0..limit).filter(|candidate| !excluded.contains(candidate));
    std::array::from_fn(|_| free.next().expect("sufficient scratch XMM registers"))
}

fn pure_spec(instructions: Vec<Insn>, operands: &[RegisterViewId], inputs: usize) -> PackedSpec {
    PackedSpec {
        instructions,
        reads: operands[..inputs].to_vec(),
        writes: operands[inputs..].to_vec(),
        ext_reads: (0..inputs as u16).collect(),
        ext_writes: (inputs as u16..operands.len() as u16).collect(),
        clobbers: Clobbers::Static(&[]),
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
        clobbers: Clobbers::Static(clobbers),
        memory,
        trap: Trap::MayArchitecturalFaultV1,
    }
}

fn vector_mem_spec(
    instructions: Vec<Insn>,
    operands: &[RegisterViewId],
    is_load: bool,
    byte_count: u16,
) -> PackedSpec {
    let input_count = operands.len() - usize::from(is_load);
    let memory = if is_load {
        MemEff::PackedVectorLoadBytesV1 {
            pointer_operand: 0,
            byte_count,
        }
    } else {
        MemEff::PackedVectorStoreBytesV1 {
            pointer_operand: 0,
            byte_count,
        }
    };
    PackedSpec {
        memory,
        trap: Trap::MayArchitecturalFaultV1,
        ..pure_spec(instructions, operands, input_count)
    }
}

// PSHUFB clears selectors with bit 7 set. Broadcast the threshold 15 and
// set that bit for signed selectors 16..127 to match the portable lookup.
fn table_selectors(destination: u8, indices: u8) -> [Insn; 6] {
    let pack = xmm3!(Vpackuswb, destination, destination, destination);
    [
        xmm3!(Vpcmpeqb, destination, indices, indices),
        xmm2!(VpsrldImm, destination, destination, count = 28),
        pack,
        pack,
        xmm3!(Vpcmpgtb, destination, indices, destination),
        xmm3!(Vpor, destination, indices, destination),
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
    instructions.push(xmm3!(
        Vpshufb,
        first_lookup_xmm,
        first_table_xmm,
        first_lookup_xmm
    ));
    let pack = xmm3!(
        Vpackuswb,
        second_indices_xmm,
        second_indices_xmm,
        second_indices_xmm
    );
    instructions.extend([
        xmm3!(Vpcmpeqb, second_indices_xmm, indices_xmm, indices_xmm),
        xmm2!(
            VpsrldImm,
            second_indices_xmm,
            second_indices_xmm,
            count = 31
        ),
        pack,
        pack,
        xmm2!(VpsllwImm, second_indices_xmm, second_indices_xmm, count = 4),
        xmm3!(Vpsubb, second_indices_xmm, indices_xmm, second_indices_xmm),
    ]);
    instructions.extend(table_selectors(second_lookup_xmm, second_indices_xmm));
    instructions.push(xmm3!(
        Vpshufb,
        second_lookup_xmm,
        second_table_xmm,
        second_lookup_xmm
    ));
    instructions.push(xmm3!(
        Vpor,
        destination_xmm,
        first_lookup_xmm,
        second_lookup_xmm
    ));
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
        Fast::InterleaveLowWords => out.push(xmm3!(Vpunpcklwd, destination, left, right)),
        Fast::InterleaveHighWords => out.push(xmm3!(Vpunpckhwd, destination, left, right)),
        Fast::InterleaveLowDoublewords => out.push(xmm3!(Vpunpckldq, destination, left, right)),
        Fast::InterleaveHighDoublewords => out.push(xmm3!(Vpunpckhdq, destination, left, right)),
        Fast::InterleaveLowQuadwords => out.push(xmm3!(Vpunpcklqdq, destination, left, right)),
        Fast::InterleaveHighQuadwords => out.push(xmm3!(Vpunpckhqdq, destination, left, right)),
        Fast::LowPairDuplicateLow => out.extend([
            xmm3!(Vpunpckldq, destination, left, right),
            xmm3!(Vpunpcklqdq, destination, destination, destination),
        ]),
        Fast::LowPairDuplicateHigh => out.extend([
            xmm3!(Vpunpckldq, destination, left, right),
            xmm3!(Vpunpckhqdq, destination, destination, destination),
        ]),
        Fast::HighPairDuplicateLow => out.extend([
            xmm3!(Vpunpckhdq, destination, left, right),
            xmm3!(Vpunpcklqdq, destination, destination, destination),
        ]),
        Fast::HighPairDuplicateHigh => out.extend([
            xmm3!(Vpunpckhdq, destination, left, right),
            xmm3!(Vpunpckhqdq, destination, destination, destination),
        ]),
    }
}

fn fast_shuffle_reg(pattern: Fast, destination: u8, left: u8, right: u8) -> Vec<Insn> {
    let mut out = Vec::with_capacity(2);
    push_fast_shuffle(&mut out, pattern, destination, left, right);
    out
}

const BINARY_MEM: MemEff = MemEff::PackedBinary16BytesV1 {
    left_pointer_operand: 0,
    right_pointer_operand: 1,
    destination_pointer_operand: 2,
};
const UNARY_16_16: MemEff = MemEff::PackedUnary16To16BytesV1 {
    source_pointer_operand: 0,
    destination_pointer_operand: 1,
};
const TERNARY_MEM: MemEff = MemEff::PackedTernary16BytesV1 {
    a_pointer_operand: 0,
    b_pointer_operand: 1,
    c_pointer_operand: 2,
    destination_pointer_operand: 3,
};

const XMM0_TO_6: &[MachineRegister] = &[
    MachineRegister::X86Xmm(0),
    MachineRegister::X86Xmm(1),
    MachineRegister::X86Xmm(2),
    MachineRegister::X86Xmm(3),
    MachineRegister::X86Xmm(4),
    MachineRegister::X86Xmm(5),
    MachineRegister::X86Xmm(6),
];
const XMM0_TO_5: &[MachineRegister] = XMM0_TO_6.split_at(6).0;
const XMM0_TO_4: &[MachineRegister] = XMM0_TO_6.split_at(5).0;
const XMM0_TO_3: &[MachineRegister] = XMM0_TO_6.split_at(4).0;
const XMM0_TO_2: &[MachineRegister] = XMM0_TO_6.split_at(3).0;
const XMM01: &[MachineRegister] = XMM0_TO_6.split_at(2).0;
const XMM0: &[MachineRegister] = XMM0_TO_6.split_at(1).0;

use super::request_validation::byte_loop_registers as loop_regs;

fn try_spec(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Option<Result<PackedSpec, Error>> {
    avx2_vector256::try_spec(physical, kind, alternative, operands)
        .or_else(|| try_binary_mem_op(physical, kind, alternative, operands))
        .or_else(|| try_binary_crypto_op(physical, kind, alternative, operands))
        .or_else(|| try_unary_mem_op(physical, kind, alternative, operands))
        .or_else(|| register_ops::try_spec(physical, kind, alternative, operands))
        .or_else(|| try_special_spec(physical, kind, alternative, operands).transpose())
}

fn try_special_spec(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<Option<PackedSpec>, Error> {
    // Subset dispatch over the ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    let spec = 'handled: {
        Some(match kind {
            Kind::PackedDeinterleave3U8x16
            | Kind::PackedInterleave3U8x16
            | Kind::PackedDeinterleave4U8x16
            | Kind::PackedInterleave4U8x16
            | Kind::PackedInterleave4U8x8
            | Kind::PackedDeinterleave3U8x16MemToRegs
            | Kind::PackedInterleave3U8x16RegsToMem
            | Kind::PackedDeinterleave4U8x16MemToRegs
            | Kind::PackedInterleave4U8x16RegsToMem
            | Kind::PackedInterleave4U8x8RegsToMem => {
                planar_u8::spec(physical, kind, alternative, operands)?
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
                mem_spec(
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
                    XMM0_TO_2,
                    TERNARY_MEM,
                )
            }
            Kind::PackedMovemaskU8x16 => {
                let [source, destination, scratch] = loop_regs::<3>(
                    physical,
                    alternative,
                    Family::PackedMovemaskU8x16,
                    operands,
                    2,
                )?;
                PackedSpec {
                    memory: MemEff::PackedUnary16To4BytesV1 {
                        source_pointer_operand: 0,
                        destination_pointer_operand: 1,
                    },
                    trap: Trap::MayArchitecturalFaultV1,
                    ..pure_spec(
                        vec![
                            vmovdqu_load(0, source, 0),
                            Insn::Vpmovmskb {
                                destination_gpr: scratch,
                                source_xmm: 0,
                            },
                            Insn::StoreDwordFromGpr {
                                base: destination,
                                source_gpr: scratch,
                            },
                        ],
                        operands,
                        2,
                    )
                    .with_regs(XMM0)
                }
            }
            Kind::PackedUdotU8x16ToU32x4Reg => {
                check_alt(physical, alternative, Family::PackedUdotU8x16ToU32x4Reg)?;
                let [left, right, destination] = resolve_xmms::<3>(physical, operands)?;
                // Preserve both inputs until both halves have been read, including when
                // the allocator aliases an input with the result or a scratch candidate.
                let scratch = pick_xmm_scratches::<3>(5, &[left, right]);
                pure_spec(
                    unsigned_dot(left, right, destination, scratch).to_vec(),
                    operands,
                    2,
                )
                .with_regs(XMM0_TO_4)
            }
            Kind::PackedUsdotAddU8I8x16ToI32x4
            | Kind::PackedUdotAddU8x16ToU32x4Reg
            | Kind::PackedSdotAddI8x16ToI32x4Reg
            | Kind::PackedUsdotAddU8I8x16ToI32x4Reg => {
                let signed = kind == Kind::PackedSdotAddI8x16ToI32x4Reg;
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
                            xmm3!(Vpcmpeqw, t0, t0, t0),
                            xmm2!(VpsrlwImm, t1, t0, count = 9),
                            xmm3!(Vpackuswb, t1, t1, t1),
                            xmm3!(Vpand, t1, first, t1),
                            xmm3!(Vpxor, t2, first, t1),
                            xmm3!(Vpmaddubsw, t1, t1, second),
                            xmm3!(Vpmaddubsw, t2, t2, second),
                            xmm2!(VpsrlwImm, t0, t0, count = 15),
                            xmm3!(Vpmaddwd, t1, t1, t0),
                            xmm3!(Vpmaddwd, t2, t2, t0),
                            xmm3!(Vpaddd, t1, t1, t2),
                            xmm3!(Vpaddd, destination, accumulator, t1),
                        ]);
                        return;
                    }
                    ops.push(xmm3!(Vpxor, t0, t0, t0));
                    if signed {
                        // Sign-extend low 8 i8 -> i16 via unpack with zero in low byte + arithmetic >> 8.
                        ops.extend([
                            xmm3!(Vpunpcklbw, t1, t0, first),
                            xmm2!(VpsrawImm, t1, t1, count = 8),
                            xmm3!(Vpunpcklbw, t2, t0, second),
                            xmm2!(VpsrawImm, t2, t2, count = 8),
                            xmm3!(Vpmaddwd, t1, t1, t2),
                            xmm3!(Vpunpckhbw, t2, t0, first),
                            xmm2!(VpsrawImm, t2, t2, count = 8),
                            xmm3!(Vpunpckhbw, t0, t0, second),
                            xmm2!(VpsrawImm, t0, t0, count = 8),
                            xmm3!(Vpmaddwd, t2, t2, t0),
                        ]);
                    } else {
                        // Zero-extend low/high 8 u8 -> u16 via unpack with zero in high byte.
                        ops.extend([
                            xmm3!(Vpunpcklbw, t1, first, t0),
                            xmm3!(Vpunpcklbw, t2, second, t0),
                            xmm3!(Vpmaddwd, t1, t1, t2),
                            xmm3!(Vpunpckhbw, t2, first, t0),
                            xmm3!(Vpunpckhbw, t0, second, t0),
                            xmm3!(Vpmaddwd, t2, t2, t0),
                        ]);
                    }
                    // Horizontally add adjacent 32-bit pairs in (t1=lo, t2=hi) -> 4x32-bit dot, then + acc:
                    // t0 = [lo0, hi0, lo1, hi1], t2 = [lo2, hi2, lo3, hi3]
                    // t1 = [lo0, lo2, hi0, hi2], t2 = [lo1, lo3, hi1, hi3]
                    ops.extend([
                        xmm3!(Vpunpckldq, t0, t1, t2),
                        xmm3!(Vpunpckhdq, t2, t1, t2),
                        xmm3!(Vpunpckldq, t1, t0, t2),
                        xmm3!(Vpunpckhdq, t2, t0, t2),
                        xmm3!(Vpaddd, t1, t1, t2),
                        xmm3!(Vpaddd, destination, accumulator, t1),
                    ]);
                };
                if kind == Kind::PackedUsdotAddU8I8x16ToI32x4 {
                    let family = Family::PackedUsdotAddU8I8x16ToI32x4;
                    let [first, second, accumulator, destination] =
                        loop_regs::<4>(physical, alternative, family, operands, 4)?;
                    let mut ops = Vec::with_capacity(21);
                    ops.extend([
                        vmovdqu_load(3, first, 0),
                        vmovdqu_load(4, second, 0),
                        vmovdqu_load(5, accumulator, 0),
                    ]);
                    emit_dot_add(&mut ops, 3, 4, 5, 0, [0, 1, 2]);
                    ops.push(vmovdqu_store(destination, 0, 0));
                    return Ok(Some(mem_spec(ops, operands, XMM0_TO_5, TERNARY_MEM)));
                }
                let family = if mixed {
                    Family::PackedUsdotAddU8I8x16ToI32x4Reg
                } else if signed {
                    Family::PackedSdotAddI8x16ToI32x4Reg
                } else {
                    Family::PackedUdotAddU8x16ToU32x4Reg
                };
                check_alt(physical, alternative, family)?;
                let [first, second, accumulator, destination] =
                    resolve_xmms::<4>(physical, operands)?;
                let scratch = pick_xmm_scratches::<3>(6, &[first, second, accumulator]);
                let mut ops = Vec::with_capacity(17);
                emit_dot_add(&mut ops, first, second, accumulator, destination, scratch);
                pure_spec(ops, operands, 3).with_regs(XMM0_TO_5)
            }
            _ => break 'handled None,
        })
    };
    Ok(spec)
}

fn finish_binary_mem_op(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    family: Family,
    instruction: Insn,
) -> Result<PackedSpec, Error> {
    let [left, right, destination] = loop_regs::<3>(physical, alternative, family, operands, 3)?;
    Ok(mem_spec(
        vec![
            vmovdqu_load(0, left, 0),
            vmovdqu_load(1, right, 0),
            instruction,
            vmovdqu_store(destination, 0, 0),
        ],
        operands,
        XMM01,
        BINARY_MEM,
    ))
}

fn try_binary_mem_op(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Option<Result<PackedSpec, Error>> {
    macro_rules! binary_xmm_mem_ops {
        ($($variant:ident => $instruction:ident),+ $(,)?) => {{
            // Only the listed memory forms use the fixed XMM0/XMM1 sequence.
            #[allow(clippy::wildcard_enum_match_arm)]
            let (family, instruction) = match kind {
                $(Kind::$variant => (Family::$variant, xmm3!($instruction, 0, 0, 1)),)+
                _ => return None,
            };
            Some(finish_binary_mem_op(physical, alternative, operands, family, instruction))
        }};
    }

    binary_xmm_mem_ops! {
        PackedCmpEqU8x16 => Vpcmpeqb,
    }
}

fn try_binary_crypto_op(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Option<Result<PackedSpec, Error>> {
    use crate::x86_64_encoding::crypto::{CryptoInstruction, CryptoOperation};
    macro_rules! crypto_ops {
        ($($name:ident => $op:ident),+ $(,)?) => {{
            // Subset dispatch over the ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            match kind {
                $(Kind::$name => (Family::$name, CryptoOperation::$op),)+
                _ => return None,
            }
        }};
    }
    let (family, operation) = crypto_ops! {
        PackedAesEncryptRound => AesEncryptRound,
        PackedAesEncryptLastRound => AesEncryptLastRound,
        PackedAesDecryptRound => AesDecryptRound,
        PackedAesDecryptLastRound => AesDecryptLastRound,
        PackedSha256Message1 => Sha256Message1,
        PackedSha256Message2 => Sha256Message2,
    };
    Some((|| {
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
            XMM01,
            BINARY_MEM,
        ))
    })())
}

fn try_unary_mem_op(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Option<Result<PackedSpec, Error>> {
    const UNARY_8_16: MemEff = MemEff::PackedUnary8To16BytesV1 {
        source_pointer_operand: 0,
        destination_pointer_operand: 1,
    };
    macro_rules! unary_mem_ops {
        ($($variant:ident => ($memory:expr, $load:ident, $store:ident)),+ $(,)?) => {{
            // Other forms have their own operand and memory contracts.
            #[allow(clippy::wildcard_enum_match_arm)]
            match kind {
                $(Kind::$variant => (Family::$variant, $memory, $load, $store),)+
                _ => return None,
            }
        }};
    }
    let (family, memory, load, store) = unary_mem_ops! {
        PackedLoadI16x4ZeroExtend => (UNARY_8_16, vmovq_load, vmovdqu_store),
    };
    Some((|| {
        let [source, destination] = loop_regs::<2>(physical, alternative, family, operands, 2)?;
        Ok(mem_spec(
            vec![load(0, source, 0), store(destination, 0, 0)],
            operands,
            XMM0,
            memory,
        ))
    })())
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
    clobbers: Clobbers,
) -> Result<Vec<register_model::RegisterUnitId>, Error> {
    let registers = match clobbers {
        Clobbers::Static([]) => return Ok(Vec::new()),
        Clobbers::Static(registers) => registers,
        Clobbers::YmmHigh => {
            if physical.identity() != crate::canonical_x86_64_physical_register_model_identity() {
                return Err(Error::NonCanonicalPhysicalModel);
            }
            return Ok(target_x86_64::register_model::ymm_high_units());
        }
        Clobbers::Ymm0To3 => {
            let collect = || -> Result<Vec<register_model::RegisterUnitId>, Error> {
                let mut units = Vec::with_capacity(8);
                for name in ["ymm0", "ymm1", "ymm2", "ymm3"] {
                    let view = physical
                        .model()
                        .view_named(name)
                        .ok_or(Error::NonCanonicalPhysicalModel)?;
                    units.extend(view.units.iter().copied());
                }
                Ok(register_model::sorted_units(units))
            };
            if physical.identity() == crate::canonical_x86_64_physical_register_model_identity() {
                static YMM0_TO_3: std::sync::OnceLock<Vec<register_model::RegisterUnitId>> =
                    std::sync::OnceLock::new();
                return Ok(YMM0_TO_3
                    .get_or_init(|| collect().expect("canonical x86-64 ymm0..ymm3 views"))
                    .clone());
            }
            return collect();
        }
    };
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
        let transfer = |family, is_load, byte_count, index_scale, byte_offset| {
            Some(Self {
                family,
                is_load,
                byte_count,
                index_scale,
                byte_offset,
            })
        };
        // Subset dispatch over the ISA instruction/alternative catalog.
        #[allow(clippy::wildcard_enum_match_arm)]
        Ok(match kind {
            Kind::PackedLoad128 { byte_offset }
            | Kind::PackedStore128 { byte_offset }
            | Kind::PackedLoad64ZeroExtend { byte_offset }
            | Kind::PackedStore64 { byte_offset }
            | Kind::PackedLoad32ZeroExtend { byte_offset }
            | Kind::PackedStore32 { byte_offset } => {
                let (family, is_load, byte_count) = match kind {
                    Kind::PackedLoad128 { .. } => (Family::PackedLoad128, true, 16),
                    Kind::PackedStore128 { .. } => (Family::PackedStore128, false, 16),
                    Kind::PackedLoad64ZeroExtend { .. } => {
                        (Family::PackedLoad64ZeroExtend, true, 8)
                    }
                    Kind::PackedStore64 { .. } => (Family::PackedStore64, false, 8),
                    Kind::PackedLoad32ZeroExtend { .. } => {
                        (Family::PackedLoad32ZeroExtend, true, 4)
                    }
                    _ => (Family::PackedStore32, false, 4),
                };
                let offset = i32::try_from(byte_offset).map_err(|_| Error::EncodedFormMismatch)?;
                transfer(family, is_load, byte_count, None, offset)
            }
            Kind::PackedLoad32ZeroExtendIndexed => {
                transfer(Family::PackedLoad32ZeroExtendIndexed, true, 4, Some(4), 0)
            }
            Kind::PackedLoad32ScaledIndexed { byte_offset, scale } => transfer(
                Family::PackedLoad32ScaledIndexed,
                true,
                4,
                Some(scale),
                byte_offset,
            ),
            Kind::PackedLoad64ZeroExtendIndexed { byte_offset, scale } => transfer(
                Family::PackedLoad64ZeroExtendIndexed,
                true,
                8,
                Some(scale),
                byte_offset,
            ),
            Kind::PackedStore32Indexed => {
                transfer(Family::PackedStore32Indexed, false, 4, Some(4), 0)
            }
            Kind::PackedStore64Indexed { byte_offset, scale } => transfer(
                Family::PackedStore64Indexed,
                false,
                8,
                Some(scale),
                byte_offset,
            ),
            Kind::PackedLoad128Indexed { byte_offset, scale } => transfer(
                Family::PackedLoad128Indexed,
                true,
                16,
                Some(scale),
                byte_offset,
            ),
            Kind::PackedStore128Indexed { byte_offset, scale } => transfer(
                Family::PackedStore128Indexed,
                false,
                16,
                Some(scale),
                byte_offset,
            ),
            Kind::PackedLoad256Indexed { byte_offset, scale } => transfer(
                Family::PackedLoad256Indexed,
                true,
                32,
                Some(scale),
                byte_offset,
            ),
            Kind::PackedStore256Indexed { byte_offset, scale } => transfer(
                Family::PackedStore256Indexed,
                false,
                32,
                Some(scale),
                byte_offset,
            ),
            _ => None,
        })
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
    let (base_operand, index, vector_operand) = match (index_scale, operands) {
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
    let base = resolve_gpr(physical, base_operand)?;
    let vector = if byte_count == 32 {
        resolve_ymm(physical, vector_operand)?
    } else {
        resolve_xmm(physical, vector_operand)?
    };
    let mut bytes = Vec::with_capacity(10);
    if vector >= 16 {
        if byte_count != 16 || index_scale.is_some() {
            return Err(Error::EncodedFormMismatch);
        }
        let instruction = if is_load {
            vmovdqu_load(vector, base, byte_offset)
        } else {
            vmovdqu_store(base, byte_offset, vector)
        };
        instruction
            .encode(&mut bytes)
            .ok_or(Error::EncodedFormMismatch)?;
    } else {
        let opcode = match (byte_count, is_load) {
            (4, true) => 0x6e,
            (4, false) => 0x7e,
            (8, true) => 0x7e,
            (8, false) => 0xd6,
            (_, true) => 0x6f,
            (_, false) => 0x7f,
        };
        let legacy_sse = byte_count != 32;
        if legacy_sse {
            // MOVD, MOVQ, and MOVDQU must run without AVX; post-alloc VEX
            // promotion upgrades them to VMOVD/VMOVQ/VMOVDQU when AVX is proved.
            bytes.push(match (byte_count, is_load) {
                (4, _) | (8, false) => 0x66,
                _ => 0xf3,
            });
            let prefix = rex(false, vector, index, base);
            if prefix != 0x40 {
                bytes.push(prefix);
            }
            bytes.push(0x0f);
        } else {
            // 256-bit VMOVDQU uses VEX.256.F3.
            let vex_flags = 0x7e;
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
    build_validated(
        physical,
        vector_mem_spec(Vec::new(), operands, is_load, byte_count),
        bytes,
    )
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

fn encode_packed_store_128_streaming(
    physical: &ValidatedPhysicalRegisterModel,
    byte_offset: u32,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<ValidatedX86_64SelectedFormEncoding, Error> {
    use super::emit::{append_base_displacement, modrm, rex};
    check_alt(physical, alternative, Family::PackedStore128Streaming)?;
    let &[base_operand, vector_operand] = operands else {
        return Err(Error::OperandCountMismatch);
    };
    if !byte_offset.is_multiple_of(16) {
        return Err(Error::EncodedFormMismatch);
    }
    let disp = i32::try_from(byte_offset).map_err(|_| Error::EncodedFormMismatch)?;
    let base = resolve_gpr(physical, base_operand)?;
    let vector = resolve_xmm(physical, vector_operand)?;
    if vector >= 16 {
        return Err(Error::EncodedFormMismatch);
    }
    let mut nt_bytes = Vec::with_capacity(10);
    nt_bytes.push(0x66);
    let prefix = rex(false, vector, 0, base);
    if prefix != 0x40 {
        nt_bytes.push(prefix);
    }
    nt_bytes.extend_from_slice(&[0x0f, 0xe7]);
    append_base_displacement(&mut nt_bytes, vector, base, disp);

    let mut unaligned_bytes = Vec::with_capacity(10);
    unaligned_bytes.push(0xf3);
    if prefix != 0x40 {
        unaligned_bytes.push(prefix);
    }
    unaligned_bytes.extend_from_slice(&[0x0f, 0x7f]);
    append_base_displacement(&mut unaligned_bytes, vector, base, disp);

    // Since `byte_offset % 16 == 0`, `(base + byte_offset) & 0xf == base & 0xf`.
    // Emit `testb $0xf, base_lo; jnz unaligned; movntdq [base+disp], xmm; jmp done; movdqu [base+disp], xmm`.
    // Ordering `sfence` is hoisted out of loops by Stage `01_select/02` (`x86_forms.rs`).
    let mut bytes = Vec::with_capacity(8 + nt_bytes.len() + unaligned_bytes.len());
    bytes.extend_from_slice(&[rex(false, 0, 0, base), 0xf6, modrm(3, 0, base), 0x0f]);
    bytes.extend_from_slice(&[0x75, (nt_bytes.len() + 2) as u8]);
    bytes.extend_from_slice(&nt_bytes);
    bytes.extend_from_slice(&[0xeb, unaligned_bytes.len() as u8]);
    bytes.extend_from_slice(&unaligned_bytes);

    let condition_flags_units = super::request_validation::canonical_view_tables()
        .condition_flags_units
        .clone();
    Ok(ValidatedX86_64SelectedFormEncoding {
        bytes,
        footprint: X86_64SelectedFormFootprint {
            register_reads: vec![base_operand, vector_operand],
            register_writes: Vec::new(),
            writes_rflags: true,
            encoded: MachineEncodedEffects {
                external_operand_reads: vec![0, 1],
                external_operand_writes: Vec::new(),
                implicit_state: selected_instructions::ImplicitMachineState::None,
                implicit_unit_uses: Vec::new(),
                implicit_unit_defs: Vec::new(),
                implicit_unit_clobbers: condition_flags_units,
                memory: MemEff::PackedVectorStoreBytesV1 {
                    pointer_operand: 0,
                    byte_count: 16,
                },
                stack: MachineEncodedStackEffect::UnchangedV1,
                trap: Trap::MayArchitecturalFaultV1,
                control: MachineEncodedControlEffect::FallThroughV1,
            },
        },
    })
}

pub(super) fn try_encode(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Option<Result<ValidatedX86_64SelectedFormEncoding, Error>> {
    let encoded = if let Kind::PackedStore128Streaming { byte_offset } = kind {
        encode_packed_store_128_streaming(physical, byte_offset, alternative, operands)
    } else if let Some(transfer) = VectorTransfer::for_kind(kind).transpose() {
        transfer
            .and_then(|transfer| encode_vector_transfer(physical, transfer, alternative, operands))
    } else {
        let spec_result = try_spec(physical, kind, alternative, operands)?;
        spec_result.and_then(|spec| {
            let bytes = encode_spec(&spec)?;
            build_validated(physical, spec, bytes)
        })
    };
    if let Err(error) = check_vector_bank(physical, kind, operands) {
        return Some(Err(error));
    }
    Some(encoded)
}

pub(super) fn try_validate(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
    bytes: &[u8],
) -> Option<Result<ValidatedX86_64SelectedFormEncoding, Error>> {
    let encoded = try_encode(physical, kind, alternative, operands)?;
    Some(encoded.and_then(|expected| {
        if bytes != expected.bytes() {
            return Err(Error::EncodedFormMismatch);
        }
        Ok(expected)
    }))
}

mod float_minmax;
use float_minmax::{FloatLanes, MINMAX_LEN, float_minmax_num_insns};

#[cfg(test)]
mod tests;
