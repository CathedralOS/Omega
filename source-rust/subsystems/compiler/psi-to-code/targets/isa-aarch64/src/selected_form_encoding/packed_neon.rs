// AArch64 128-bit NEON SIMD selected-form encoder and effect builder.
//
// Two operand conventions live under this module. Memory-to-memory packed forms
// stay in this file: they load from GPR pointers into low scratch vector
// registers (`v0..v5`), run the NEON sequence, and store back to the
// destination pointer. Register-resident forms delegate to `register_ops`,
// which operates directly on allocator-assigned `q0..q31` / `d0..d31` views and
// reserves high scratch vectors (`v26..v31`) or `x9` only when multi-word
// lowering, consecutive register-tuple constraints, or FPCR saves need them.
//
// Every encoded form reports its exact `ScratchRegisters` clobber set into
// `MachineEncodedEffects.implicit_unit_clobbers` so the register allocator
// never keeps a live value across a clobbered scratch lane.
//
// Scope boundary: owns NEON vector ops, vector/scalar-float bank moves, and
// scalar float immediate materialization. Scalar FP arithmetic lives in
// `float_forms` and sp-relative vector frame spills live in
// `operations::memory`.

use super::selected_forms::resolve_gpr64;
use super::{
    Aarch64SelectedFormEncodingError as Error, Aarch64SelectedFormFootprint as Footprint,
    ValidatedAarch64SelectedFormEncoding as Encoded, enc,
};
use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::{
    MachineAlternativeFamily as Fam, MachineAlternativeKey, MachineEncodedControlEffect,
    MachineEncodedEffects, MachineEncodedMemoryEffect as MemEff, MachineEncodedStackEffect,
    MachineEncodedTrapBehavior as Trap, PackedShuffleFastPattern as Fast,
    SelectedInstructionKind as Kind,
};

mod register_ops;

const LDR_Q0: u32 = 0x3dc0_0000;
const STR_Q0: u32 = 0x3d80_0000;
const LDR_D0: u32 = 0xfd40_0000;
const STR_D0: u32 = 0xfd00_0000;
const LDR_S0: u32 = 0xbd40_0000;
const STR_S0: u32 = 0xbd00_0000;
const NOP: u32 = 0xd503_201f;

const BINARY_MEM: MemEff = MemEff::PackedBinary16BytesV1 {
    left_pointer_operand: 0,
    right_pointer_operand: 1,
    destination_pointer_operand: 2,
};
const TERNARY_MEM: MemEff = MemEff::PackedTernary16BytesV1 {
    a_pointer_operand: 0,
    b_pointer_operand: 1,
    c_pointer_operand: 2,
    destination_pointer_operand: 3,
};
const UNARY_16_TO_16: MemEff = MemEff::PackedUnary16To16BytesV1 {
    source_pointer_operand: 0,
    destination_pointer_operand: 1,
};
const UNARY_8_TO_16: MemEff = MemEff::PackedUnary8To16BytesV1 {
    source_pointer_operand: 0,
    destination_pointer_operand: 1,
};
const UNARY_16_TO_8: MemEff = MemEff::PackedUnary16To8BytesV1 {
    source_pointer_operand: 0,
    destination_pointer_operand: 1,
};
const UNARY_4_TO_16: MemEff = MemEff::PackedUnary4To16BytesV1 {
    source_pointer_operand: 0,
    destination_pointer_operand: 1,
};
const UNARY_16_TO_4: MemEff = MemEff::PackedUnary16To4BytesV1 {
    source_pointer_operand: 0,
    destination_pointer_operand: 1,
};

pub(super) fn try_encode(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Option<Result<Encoded, Error>> {
    try_binary_mem_op(physical, kind, alternative, operands)
        .or_else(|| try_unary_mem_op(physical, kind, alternative, operands))
        .or_else(|| try_special_mem_op(physical, kind, alternative, operands))
        .or_else(|| register_ops::try_encode(physical, kind, alternative, operands))
}

fn check_alt(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    family: Fam,
) -> Result<(), Error> {
    if physical.identity() != crate::canonical_aarch64_physical_register_model_identity() {
        return Err(Error::NonCanonicalPhysicalModel);
    }
    if alternative != (MachineAlternativeKey { family, variant: 0 }) {
        return Err(Error::AlternativeMismatch);
    }
    Ok(())
}

fn resolve_gpr(physical: &ValidatedPhysicalRegisterModel, id: RegisterViewId) -> Result<u8, Error> {
    resolve_gpr64(physical, id)
}

fn resolve_exact_gprs<const N: usize>(
    physical: &ValidatedPhysicalRegisterModel,
    operands: &[RegisterViewId],
) -> Result<[u8; N], Error> {
    if operands.len() != N {
        return Err(Error::OperandCountMismatch);
    }
    let mut output_bytes = [0u8; N];
    for (slot_index, &id) in operands.iter().enumerate() {
        output_bytes[slot_index] = resolve_gpr64(physical, id)?;
    }
    Ok(output_bytes)
}

fn resolve_fp_bank(
    bank: target_aarch64::Aarch64RegisterBank,
    physical: &ValidatedPhysicalRegisterModel,
    id: RegisterViewId,
) -> Result<u8, Error> {
    bank.encoding(physical, id)
        .filter(|_| {
            physical
                .model()
                .view(id)
                .is_some_and(|view| view.allocatable)
        })
        .ok_or(Error::EncodedFormMismatch)
}

fn resolve_vec(physical: &ValidatedPhysicalRegisterModel, id: RegisterViewId) -> Result<u8, Error> {
    resolve_fp_bank(target_aarch64::Aarch64RegisterBank::Q, physical, id)
}

fn resolve_float64(
    physical: &ValidatedPhysicalRegisterModel,
    id: RegisterViewId,
) -> Result<u8, Error> {
    resolve_fp_bank(target_aarch64::Aarch64RegisterBank::D, physical, id)
}

// Scratch storage clobbered by a packed NEON encoding, reported into
// `MachineEncodedEffects.implicit_unit_clobbers`.
#[derive(Clone, Copy)]
enum ScratchRegisters {
    Vectors { first: u8, count: u8 }, // Contiguous Q-register range `v[first..first+count]`; `first + count <= 32`.
    X9, // Caller-saved GPR x9, used when saving/restoring FPCR around F16 conversions.
}

impl ScratchRegisters {
    const fn vectors(first: u8, count: u8) -> Self {
        assert!(first <= 32 && count <= 32 - first);
        Self::Vectors { first, count }
    }
}

fn clobber_units(clobbers: ScratchRegisters) -> Vec<register_model::RegisterUnitId> {
    let ScratchRegisters::Vectors { first, count } = clobbers else {
        let physical = target_aarch64::validated_aarch64_physical_register_model();
        let register = calling_conventions::MachineRegister::Aarch64X(9);
        let id = target_aarch64::aarch64_fixed_register_view(physical, register)
            .expect("canonical X9 view");
        return physical
            .model()
            .view(id)
            .expect("canonical X9 storage")
            .units
            .clone();
    };
    if count == 0 {
        return Vec::new();
    }
    let collect = |first: u8, count: u8| {
        let physical = target_aarch64::validated_aarch64_physical_register_model();
        let mut units = Vec::with_capacity(usize::from(count) * 2);
        for index in first..first + count {
            let register = calling_conventions::MachineRegister::Aarch64V(index);
            let id = target_aarch64::aarch64_fixed_vector128_register_view(physical, register)
                .expect("canonical Q view");
            units.extend_from_slice(
                &physical
                    .model()
                    .view(id)
                    .expect("canonical Q storage")
                    .units,
            );
        }
        register_model::sorted_units(units)
    };
    // Cache `v0..v(count-1)` prefixes for `count <= 6`: every memory-to-memory
    // packed form clobbers a low prefix starting at `v0`.
    if first == 0 && count <= 6 {
        static PREFIXES: std::sync::OnceLock<[Vec<register_model::RegisterUnitId>; 7]> =
            std::sync::OnceLock::new();
        let prefixes =
            PREFIXES.get_or_init(|| std::array::from_fn(|count| collect(0, count as u8)));
        return prefixes[usize::from(count)].clone();
    }
    collect(first, count)
}

fn make_encoded_bytes(
    bytes: Vec<u8>,
    operands: &[RegisterViewId],
    read_index: Vec<u16>,
    write_index: Vec<u16>,
    clobbers: ScratchRegisters,
    memory: MemEff,
    trap: Trap,
) -> Encoded {
    let register_reads = read_index
        .iter()
        .map(|&operand_index| operands[usize::from(operand_index)])
        .collect();
    let register_writes = write_index
        .iter()
        .map(|&operand_index| operands[usize::from(operand_index)])
        .collect();
    Encoded {
        bytes,
        footprint: Footprint {
            register_reads,
            register_writes,
            writes_nzcv: false,
            encoded: MachineEncodedEffects {
                external_operand_reads: read_index,
                external_operand_writes: write_index,
                implicit_state: selected_instructions::ImplicitMachineState::None,
                implicit_unit_uses: Vec::new(),
                implicit_unit_defs: Vec::new(),
                implicit_unit_clobbers: clobber_units(clobbers),
                memory,
                stack: MachineEncodedStackEffect::UnchangedV1,
                trap,
                control: MachineEncodedControlEffect::FallThroughV1,
            },
        },
    }
}

fn make_encoded(
    words: &[u32],
    operands: &[RegisterViewId],
    read_index: Vec<u16>,
    write_index: Vec<u16>,
    clobbers: ScratchRegisters,
    memory: MemEff,
    trap: Trap,
) -> Encoded {
    make_encoded_bytes(
        enc::to_bytes(words),
        operands,
        read_index,
        write_index,
        clobbers,
        memory,
        trap,
    )
}

fn mixed_dot_words(
    left: u8,
    right: u8,
    accumulator: u8,
    destination: u8,
    [low_part, high_part, signed]: [u8; 3],
) -> [u32; 10] {
    [
        neon_rr(0x2f08_a400, low_part, left), // uxtl   vLo.8h, va.8b
        neon_rr(0x0f08_a400, signed, right),  // sxtl   vSigned.8h, vb.8b
        neon_rrr(0x4e60_9c00, low_part, low_part, signed), // mul    vLo.8h, vLo.8h, vSigned.8h
        neon_rr(0x6f08_a400, high_part, left), // uxtl2  vHi.8h, va.16b
        neon_rr(0x4f08_a400, signed, right),  // sxtl2  vSigned.8h, vb.16b
        neon_rrr(0x4e60_9c00, high_part, high_part, signed), // mul    vHi.8h, vHi.8h, vSigned.8h
        neon_rr(0x4e60_2800, low_part, low_part), // saddlp vLo.4s, vLo.8h
        neon_rr(0x4e60_2800, high_part, high_part), // saddlp vHi.4s, vHi.8h
        neon_rrr(0x4ea0_bc00, low_part, low_part, high_part), // addp   vLo.4s, vLo.4s, vHi.4s
        neon_rrr(0x4ea0_8400, destination, accumulator, low_part), // add    vDst.4s, vAcc.4s, vLo.4s
    ]
}

fn neon_rrr(base: u32, vd: u8, vn: u8, vm: u8) -> u32 {
    base | (u32::from(vm) << 16) | (u32::from(vn) << 5) | u32::from(vd)
}

fn neon_rr(base: u32, vd: u8, vn: u8) -> u32 {
    base | (u32::from(vn) << 5) | u32::from(vd)
}

fn append_fast_shuffle<const N: usize>(
    words: &mut enc::WordBuf<N>,
    pattern: Fast,
    vd: u8,
    left_operand: u8,
    right_operand: u8,
) {
    match pattern {
        Fast::InterleaveLowWords => {
            words.push(neon_rrr(0x4e40_3800, vd, left_operand, right_operand))
        }
        Fast::InterleaveHighWords => {
            words.push(neon_rrr(0x4e40_7800, vd, left_operand, right_operand))
        }
        Fast::InterleaveLowDoublewords => {
            words.push(neon_rrr(0x4e80_3800, vd, left_operand, right_operand))
        }
        Fast::InterleaveHighDoublewords => {
            words.push(neon_rrr(0x4e80_7800, vd, left_operand, right_operand))
        }
        Fast::InterleaveLowQuadwords => {
            words.push(neon_rrr(0x4ec0_3800, vd, left_operand, right_operand))
        }
        Fast::InterleaveHighQuadwords => {
            words.push(neon_rrr(0x4ec0_7800, vd, left_operand, right_operand))
        }
        Fast::LowPairDuplicateLow
        | Fast::LowPairDuplicateHigh
        | Fast::HighPairDuplicateLow
        | Fast::HighPairDuplicateHigh => {
            let (zip_op, dup_op) = match pattern {
                Fast::LowPairDuplicateLow => (0x4e80_3800, 0x4e08_0400),
                Fast::LowPairDuplicateHigh => (0x4e80_3800, 0x4e18_0400),
                Fast::HighPairDuplicateLow => (0x4e80_7800, 0x4e08_0400),
                Fast::HighPairDuplicateHigh => (0x4e80_7800, 0x4e18_0400),
                Fast::InterleaveLowWords
                | Fast::InterleaveHighWords
                | Fast::InterleaveLowDoublewords
                | Fast::InterleaveHighDoublewords
                | Fast::InterleaveLowQuadwords
                | Fast::InterleaveHighQuadwords => return,
            };
            words.push(neon_rrr(zip_op, vd, left_operand, right_operand));
            words.push(neon_rr(dup_op, vd, vd));
        }
    }
}

fn encode_vector_mem_word(
    is_load: bool,
    byte_count: u16,
    base: u8,
    vec: u8,
    byte_offset: u32,
) -> Result<u32, Error> {
    let scale = u32::from(byte_count);
    let (scaled_op, unscaled_op) = match (is_load, byte_count) {
        (true, 16) => (LDR_Q0, 0x3cc0_0000_u32),
        (false, 16) => (STR_Q0, 0x3c80_0000_u32),
        (true, 8) => (LDR_D0, 0xfc40_0000_u32),
        (false, 8) => (STR_D0, 0xfc00_0000_u32),
        (true, 4) => (LDR_S0, 0xbc40_0000_u32),
        (false, 4) => (STR_S0, 0xbc00_0000_u32),
        _ => return Err(Error::EncodedFormMismatch),
    };
    if byte_offset.is_multiple_of(scale) && byte_offset / scale <= 4095 {
        Ok(enc::ldst_imm(scaled_op, vec, base, byte_offset / scale))
    } else if byte_offset <= 255 {
        Ok(unscaled_op | (byte_offset << 12) | (u32::from(base) << 5) | u32::from(vec))
    } else {
        Err(Error::EncodedFormMismatch)
    }
}

fn encode_binary_mem_seq(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    family: Fam,
    operands: &[RegisterViewId],
    load_base: u32,
    body: &[u32],
    store_base: u32,
    scratch_count: u8,
) -> Result<Encoded, Error> {
    check_alt(physical, alternative, family)?;
    let registers = resolve_exact_gprs::<3>(physical, operands)?;
    let mut words = enc::WordBuf::<8>::new();
    words.push(load_base | (u32::from(registers[0]) << 5));
    words.push((load_base | 1) | (u32::from(registers[1]) << 5));
    words.extend_slice(body);
    words.push(store_base | (u32::from(registers[2]) << 5));
    Ok(make_encoded_bytes(
        words.into_bytes(),
        operands,
        vec![0, 1, 2],
        Vec::new(),
        ScratchRegisters::vectors(0, scratch_count),
        BINARY_MEM,
        Trap::MayArchitecturalFaultV1,
    ))
}

fn encode_unary_mem_seq(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    family: Fam,
    operands: &[RegisterViewId],
    memory: MemEff,
    load_base: u32,
    body: &[u32],
    store_base: u32,
) -> Result<Encoded, Error> {
    check_alt(physical, alternative, family)?;
    let registers = resolve_exact_gprs::<2>(physical, operands)?;
    let mut words = enc::WordBuf::<4>::new();
    words.push(load_base | (u32::from(registers[0]) << 5));
    words.extend_slice(body);
    words.push(store_base | (u32::from(registers[1]) << 5));
    Ok(make_encoded_bytes(
        words.into_bytes(),
        operands,
        vec![0, 1],
        Vec::new(),
        ScratchRegisters::vectors(0, 1),
        memory,
        Trap::MayArchitecturalFaultV1,
    ))
}

fn encode_ternary_mem(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    family: Fam,
    operands: &[RegisterViewId],
    load_order: [usize; 3],
    opcode: u32,
) -> Result<Encoded, Error> {
    check_alt(physical, alternative, family)?;
    let registers = resolve_exact_gprs::<4>(physical, operands)?;
    let words = [
        LDR_Q0 | (u32::from(registers[load_order[0]]) << 5),
        (LDR_Q0 | 1) | (u32::from(registers[load_order[1]]) << 5),
        (LDR_Q0 | 2) | (u32::from(registers[load_order[2]]) << 5),
        opcode,
        STR_Q0 | (u32::from(registers[3]) << 5),
    ];
    Ok(make_encoded(
        &words,
        operands,
        vec![0, 1, 2, 3],
        Vec::new(),
        ScratchRegisters::vectors(0, 3),
        TERNARY_MEM,
        Trap::MayArchitecturalFaultV1,
    ))
}

#[derive(Clone, Copy)]
enum MovemaskKind {
    U8x16,
    U32x4,
    U64x2,
}

fn append_movemask_body<const N: usize>(
    words: &mut enc::WordBuf<N>,
    kind: MovemaskKind,
    source: u32,
    target_vec: u32,
    mask_vec: u32,
    gpr: u32,
    extract_to_gpr: bool,
) {
    let target = target_vec as u8;
    let mask = mask_vec as u8;
    match kind {
        MovemaskKind::U8x16 => {
            words.extend_slice(&[
                0x4f09_0400 | (source << 5) | target_vec, // sshr vT.16b, vS.16b, #7
                0xd280_0000 | (0x0201 << 5) | gpr,        // movz xG, #0x0201
                0xf2a0_0000 | (0x0804 << 5) | gpr,        // movk xG, #0x0804, lsl #16
                0xf2c0_0000 | (0x2010 << 5) | gpr,        // movk xG, #0x2010, lsl #32
                0xf2e0_0000 | (0x8040 << 5) | gpr,        // movk xG, #0x8040, lsl #48
                0x4e08_0c00 | (gpr << 5) | mask_vec,      // dup vM.2d, xG
                neon_rrr(0x4e20_1c00, target, target, mask), // and vT.16b, vT.16b, vM.16b
            ]);
            let addp_rhs = if extract_to_gpr {
                target
            } else {
                words.push(0x4f00_0400 | mask_vec); // movi vM.4s, #0
                mask
            };
            let addp = neon_rrr(0x4e20_bc00, target, target, addp_rhs);
            words.extend_slice(&[addp, addp, addp]);
            if extract_to_gpr {
                words.push(0x0e02_3c00 | (target_vec << 5) | gpr); // umov wG, vT.h[0]
            }
        }
        MovemaskKind::U32x4 => {
            words.extend_slice(&[
                0x4f21_0400 | (source << 5) | target_vec, // sshr vT.4s, vS.4s, #31
                0xd280_0000 | (1 << 5) | gpr,             // movz xG, #1
                0xf2c0_0000 | (2 << 5) | gpr,             // movk xG, #2, lsl #32
                0x4e08_1c00 | (gpr << 5) | mask_vec,      // ins vM.d[0], xG
                0xd280_0000 | (4 << 5) | gpr,             // movz xG, #4
                0xf2c0_0000 | (8 << 5) | gpr,             // movk xG, #8, lsl #32
                0x4e18_1c00 | (gpr << 5) | mask_vec,      // ins vM.d[1], xG
                neon_rrr(0x4e20_1c00, target, target, mask), // and vT.16b, vT.16b, vM.16b
                0x4eb1_b800 | (target_vec << 5) | target_vec, // addv sT, vT.4s
            ]);
            if extract_to_gpr {
                words.push(0x0e04_3c00 | (target_vec << 5) | gpr); // umov wG, vT.s[0]
            }
        }
        MovemaskKind::U64x2 => {
            words.extend_slice(&[
                0x4f41_0400 | (source << 5) | target_vec, // sshr vT.2d, vS.2d, #63
                0xd280_0000 | (1 << 5) | gpr,             // movz xG, #1
                0x4e08_1c00 | (gpr << 5) | mask_vec,      // ins vM.d[0], xG
                0xd280_0000 | (2 << 5) | gpr,             // movz xG, #2
                0x4e18_1c00 | (gpr << 5) | mask_vec,      // ins vM.d[1], xG
                neon_rrr(0x4e20_1c00, target, target, mask), // and vT.16b, vT.16b, vM.16b
                neon_rrr(0x4ee0_bc00, target, target, target), // addp vT.2d, vT.2d, vT.2d
            ]);
            if extract_to_gpr {
                words.push(0x0e04_3c00 | (target_vec << 5) | gpr); // umov wG, vT.s[0]
            }
        }
    }
}

fn encode_movemask_mem(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    family: Fam,
    operands: &[RegisterViewId],
    movemask: MovemaskKind,
) -> Result<Encoded, Error> {
    check_alt(physical, alternative, family)?;
    let [source, destination, scratch] = resolve_exact_gprs::<3>(physical, operands)?;
    let mut words = enc::WordBuf::<13>::new();
    words.push(LDR_Q0 | (u32::from(source) << 5));
    append_movemask_body(&mut words, movemask, 0, 0, 1, u32::from(scratch), false);
    words.push(STR_S0 | (u32::from(destination) << 5));
    Ok(make_encoded_bytes(
        words.into_bytes(),
        operands,
        vec![0, 1],
        vec![2],
        ScratchRegisters::vectors(0, 2),
        UNARY_16_TO_4,
        Trap::MayArchitecturalFaultV1,
    ))
}

fn mem_shift_body(count: u8, width: u8, base: u32, is_left: bool) -> Result<u32, Error> {
    if count >= width {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(if count == 0 {
        NOP
    } else {
        let shift = if is_left { count } else { width - count };
        base | (u32::from(shift) << 16)
    })
}

macro_rules! binary_mem_ops {
    ($($variant:ident => $opcode:expr),* $(,)?) => {
        fn try_binary_mem_op(
            physical: &ValidatedPhysicalRegisterModel,
            kind: Kind,
            alternative: MachineAlternativeKey,
            operands: &[RegisterViewId],
        ) -> Option<Result<Encoded, Error>> {
            #[allow(clippy::wildcard_enum_match_arm)]
            let (family, opcode, load_base, body_extra, store_base, scratch_count) = match kind {
                $(Kind::$variant => (Fam::$variant, $opcode, LDR_Q0, None, STR_Q0, 2_u8),)*
                // ext v0.16b, v1.16b (low=right), v0.16b (high=left), #count
                Kind::PackedAlignRightBytesU8x16 { count } => {
                    if count >= 16 {
                        return Some(Err(Error::EncodedFormMismatch));
                    }
                    (
                        Fam::PackedAlignRightBytesU8x16,
                        0x6e00_0020_u32 | (u32::from(count) << 11),
                        LDR_Q0,
                        None,
                        STR_Q0,
                        2,
                    )
                }
                Kind::PackedPackI32x4PairToI16x8Saturating => (
                    Fam::PackedPackI32x4PairToI16x8Saturating,
                    0x0e61_4800, // sqxtn.4h v0, v0
                    LDR_Q0,
                    Some(0x4e61_4820), // sqxtn2.8h v0, v1
                    STR_Q0,
                    2,
                ),
                Kind::PackedConcatU8x8 => (
                    Fam::PackedConcatU8x8,
                    0x6e18_0420, // mov.d v0[1], v1[0]
                    LDR_D0,
                    None,
                    STR_Q0,
                    2,
                ),
                Kind::PackedWidenAddU8x8ToI16x8 => (
                    Fam::PackedWidenAddU8x8ToI16x8,
                    0x2e21_0000, // uaddl.8h v0, v0, v1
                    LDR_D0,
                    None,
                    STR_Q0,
                    2,
                ),
                Kind::PackedWidenAddLowU8x16ToI16x8 => (
                    Fam::PackedWidenAddLowU8x16ToI16x8,
                    0x2e21_0000, // uaddl.8h v0, v0, v1
                    LDR_Q0,
                    None,
                    STR_Q0,
                    2,
                ),
                Kind::PackedWidenAddHighU8x16ToI16x8 => (
                    Fam::PackedWidenAddHighU8x16ToI16x8,
                    0x6e21_0000, // uaddl2.8h v0, v0, v1
                    LDR_Q0,
                    None,
                    STR_Q0,
                    2,
                ),
                Kind::PackedNarrowPairI16x8ToU8x16Saturating => (
                    Fam::PackedNarrowPairI16x8ToU8x16Saturating,
                    0x2e21_2800, // sqxtun.8b v0, v0
                    LDR_Q0,
                    Some(0x6e21_2820), // sqxtun2.16b v0, v1
                    STR_Q0,
                    2,
                ),
                Kind::PackedUdotU8x16ToU32x4 => (
                    Fam::PackedUdotU8x16ToU32x4,
                    0x4f00_0402, // movi.4s v2, #0
                    LDR_Q0,
                    Some(0x6e81_9402), // udot.4s v2, v0, v1
                    STR_Q0 | 2,
                    3,
                ),
                _ => return None,
            };
            let body_words = [opcode, body_extra.unwrap_or(0)];
            let body = if body_extra.is_some() {
                &body_words[..]
            } else {
                &body_words[..1]
            };
            Some(encode_binary_mem_seq(
                physical,
                alternative,
                family,
                operands,
                load_base,
                body,
                store_base,
                scratch_count,
            ))
        }
    };
}

binary_mem_ops! {
    PackedAddU8x16 => 0x4e21_8400_u32,
    PackedAddI16x8 => 0x4e61_8400_u32,
    PackedSubI16x8 => 0x6e61_8400_u32,
    PackedMinI16x8 => 0x4e61_6c00_u32,
    PackedCmpGtI16x8 => 0x4e61_3400_u32,
    PackedBitAndI16x8 => 0x4e21_1c00_u32,
    PackedBitAndNotI16x8 => 0x4e60_1c20_u32,
    PackedAddU32x4 => 0x4ea1_8400_u32,
    PackedBitXorU64x2 => 0x6e21_1c00_u32,
    PackedAddF32x4 => 0x4e21_d400_u32,
    PackedSubF32x4 => 0x4ea1_d400_u32,
    PackedMulF32x4 => 0x6e21_dc00_u32,
    PackedAbsDiffI16x8 => 0x4e61_7400_u32,
    PackedMulI16x8 => 0x4e61_9c00_u32,
    PackedTblU8x16 => 0x4e01_0000_u32,
    PackedBitOrU8x16 => 0x4ea1_1c00_u32,
    PackedCmpEqU8x16 => 0x6e21_8c00_u32,
    PackedCmpGtI8x16 => 0x4e21_3400_u32,
    PackedBitAndU8x16 => 0x4e21_1c00_u32,
    PackedBitAndU32x4 => 0x4e21_1c00_u32,
    // pandn(mask, value) = (~mask) & value = bic v0.16b, v1.16b, v0.16b
    PackedBitAndNotU32x4 => 0x4e60_1c20_u32,
    PackedBitXorU32x4 => 0x6e21_1c00_u32,
    PackedBitOrU32x4 => 0x4ea1_1c00_u32,
    PackedMulI32x4 => 0x4ea1_9c00_u32,
    PackedSubI32x4 => 0x6ea1_8400_u32,
    PackedSubU8x16 => 0x6e21_8400_u32,
    PackedMinU8x16 => 0x6e21_6c00_u32,
    PackedMaxU8x16 => 0x6e21_6400_u32,
    PackedCmpEqU32x4 => 0x6ea1_8c00_u32,
    PackedCmpGtI32x4 => 0x4ea1_3400_u32,
    PackedDivF32x4 => 0x6e21_fc00_u32,
    PackedAddF64x2 => 0x4e61_d400_u32,
    PackedSubF64x2 => 0x4ee1_d400_u32,
    PackedMulF64x2 => 0x6e61_dc00_u32,
    PackedDivF64x2 => 0x6e61_fc00_u32,
    PackedMinF32x4 => 0x4ea1_c400_u32,
    PackedMaxF32x4 => 0x4e21_c400_u32,
    PackedMinF64x2 => 0x4ee1_c400_u32,
    PackedMaxF64x2 => 0x4e61_c400_u32,
    PackedCmpEqF32x4 => 0x4e21_e400_u32,
    PackedCmpLtF32x4 => 0x6ea0_e420_u32,
    PackedCmpLeF32x4 => 0x6e20_e420_u32,
    PackedCmpEqF64x2 => 0x4e61_e400_u32,
    PackedCmpLtF64x2 => 0x6ee0_e420_u32,
    PackedCmpLeF64x2 => 0x6e60_e420_u32,
    PackedMulHighRoundScaleI16x8 => 0x6e61_b400_u32,
    PackedAddU64x2 => 0x4ee1_8400_u32,
    PackedSubU64x2 => 0x6ee1_8400_u32,
    PackedMaxI16x8 => 0x4e61_6400_u32,
    PackedCmpEqI16x8 => 0x6e61_8c00_u32,
    PackedSaturatingAddU8x16 => 0x6e21_0c00_u32,
    PackedSaturatingSubU8x16 => 0x6e21_2c00_u32,
    PackedSaturatingAddI8x16 => 0x4e21_0c00_u32,
    PackedSaturatingSubI8x16 => 0x4e21_2c00_u32,
    PackedSaturatingAddI16x8 => 0x4e61_0c00_u32,
    PackedSaturatingSubI16x8 => 0x4e61_2c00_u32,
    PackedSaturatingAddU16x8 => 0x6e61_0c00_u32,
    PackedSaturatingSubU16x8 => 0x6e61_2c00_u32,
    PackedMinI8x16 => 0x4e21_6c00_u32,
    PackedMaxI8x16 => 0x4e21_6400_u32,
    PackedMinU16x8 => 0x6e61_6c00_u32,
    PackedMaxU16x8 => 0x6e61_6400_u32,
    PackedMinI32x4 => 0x4ea1_6c00_u32,
    PackedMaxI32x4 => 0x4ea1_6400_u32,
    PackedMinU32x4 => 0x6ea1_6c00_u32,
    PackedMaxU32x4 => 0x6ea1_6400_u32,
    PackedAvgU8x16 => 0x6e21_1400_u32,
    PackedAvgU16x8 => 0x6e61_1400_u32,
    PackedCmpEqU64x2 => 0x6ee1_8c00_u32,
    PackedCmpGtI64x2 => 0x4ee1_3400_u32,
}

macro_rules! unary_mem_ops {
    (
        fixed { $($fvar:ident => ($fmem:expr, $fload:expr, $fbody:expr, $fstore:expr)),* $(,)? }
        shifts { $($svar:ident => ($swidth:expr, $sbase:expr, $sleft:expr)),* $(,)? }
    ) => {
        fn try_unary_mem_op(
            physical: &ValidatedPhysicalRegisterModel,
            kind: Kind,
            alternative: MachineAlternativeKey,
            operands: &[RegisterViewId],
        ) -> Option<Result<Encoded, Error>> {
            #[allow(clippy::wildcard_enum_match_arm)]
            let (family, memory, load_base, body_op, store_base) = match kind {
                $(Kind::$fvar => (Fam::$fvar, $fmem, $fload, $fbody, $fstore),)*
                $(Kind::$svar { count } => {
                    let op = match mem_shift_body(count, $swidth, $sbase, $sleft) {
                        Ok(op) => op,
                        Err(err) => return Some(Err(err)),
                    };
                    (Fam::$svar, UNARY_16_TO_16, LDR_Q0, Some(op), STR_Q0)
                })*
                Kind::PackedRoundingShiftRightArithmeticI32x4 { count } => {
                    if count >= 32 {
                        return Some(Err(Error::EncodedFormMismatch));
                    }
                    let op = if count == 0 {
                        0x4ea0_1c00 // mov.16b v0, v0
                    } else {
                        0x4f20_2400 | (u32::from(32 - count) << 16) // srshr.4s v0, v0, #count
                    };
                    (
                        Fam::PackedRoundingShiftRightArithmeticI32x4,
                        UNARY_16_TO_16,
                        LDR_Q0,
                        Some(op),
                        STR_Q0,
                    )
                }
                _ => return None,
            };
            let body: &[u32] = match &body_op {
                Some(word) => std::slice::from_ref(word),
                None => &[],
            };
            Some(encode_unary_mem_seq(
                physical,
                alternative,
                family,
                operands,
                memory,
                load_base,
                body,
                store_base,
            ))
        }
    };
}

unary_mem_ops! {
    fixed {
        PackedAbsI16x8 => (UNARY_16_TO_16, LDR_Q0, Some(0x4e60_b800_u32), STR_Q0),
        PackedAbsI8x16 => (UNARY_16_TO_16, LDR_Q0, Some(0x4e20_b800_u32), STR_Q0),
        PackedAbsI32x4 => (UNARY_16_TO_16, LDR_Q0, Some(0x4ea0_b800_u32), STR_Q0),
        PackedSqrtF32x4 => (UNARY_16_TO_16, LDR_Q0, Some(0x6ea1_f800_u32), STR_Q0),
        PackedNegF32x4 => (UNARY_16_TO_16, LDR_Q0, Some(0x6ea0_f800_u32), STR_Q0), // fneg v0.4s, v0.4s
        PackedSqrtF64x2 => (UNARY_16_TO_16, LDR_Q0, Some(0x6ee1_f800_u32), STR_Q0),
        PackedConvertI32x4ToF32x4 => (UNARY_16_TO_16, LDR_Q0, Some(0x4e21_d800_u32), STR_Q0), // scvtf v0.4s, v0.4s
        PackedConvertF32x4ToI32x4Saturating => (UNARY_16_TO_16, LDR_Q0, Some(0x4ea1_b800_u32), STR_Q0), // fcvtzs v0.4s, v0.4s
        PackedWidenLowI16x8ToI32x4 => (UNARY_16_TO_16, LDR_Q0, Some(0x0f10_a400_u32), STR_Q0), // sshll.4s
        PackedWidenHighI16x8ToI32x4 => (UNARY_16_TO_16, LDR_Q0, Some(0x4f10_a400_u32), STR_Q0), // sshll2.4s
        PackedWidenI16x4ToI32x4 => (UNARY_8_TO_16, LDR_D0, Some(0x0f10_a400_u32), STR_Q0),
        PackedNarrowI32x4ToI16x4Saturating => (UNARY_16_TO_8, LDR_Q0, Some(0x0e61_4800_u32), STR_D0),
        PackedWidenU8x8ToI16x8 => (UNARY_8_TO_16, LDR_D0, Some(0x2f08_a400_u32), STR_Q0),
        PackedLoadI16x4ZeroExtend => (UNARY_8_TO_16, LDR_D0, None, STR_Q0),
        PackedNarrowI16x8ToU8x8Saturating => (UNARY_16_TO_8, LDR_Q0, Some(0x2e21_2800_u32), STR_D0),
        PackedWidenU8x4ToI16x8 => (UNARY_4_TO_16, LDR_S0, Some(0x2f08_a400_u32), STR_Q0),
        PackedNarrowI16x8ToU8x4Saturating => (UNARY_16_TO_4, LDR_Q0, Some(0x2e21_2800_u32), STR_S0),
    }
    shifts {
        PackedShiftRightArithmeticI16x8 => (16, 0x4f10_0400_u32, false),
        PackedShiftRightArithmeticI32x4 => (32, 0x4f20_0400_u32, false),
        PackedShiftLeftU32x4 => (32, 0x4f20_5400_u32, true), // shl v0.4s, v0.4s, #count
        PackedShiftRightLogicalU32x4 => (32, 0x6f20_0400_u32, false), // ushr v0.4s, v0.4s, #count
        PackedShiftLeftI16x8 => (16, 0x4f10_5400_u32, true), // shl v0.8h, v0.8h, #count
        PackedShiftRightLogicalI16x8 => (16, 0x6f10_0400_u32, false), // ushr v0.8h, v0.8h, #count
        PackedShiftLeftU64x2 => (64, 0x4f40_5400_u32, true), // shl v0.2d, v0.2d, #count
        PackedShiftRightLogicalU64x2 => (64, 0x6f40_0400_u32, false), // ushr v0.2d, v0.2d, #count
    }
}

fn finish_mem(
    words: &[u32],
    operands: &[RegisterViewId],
    clobbers: ScratchRegisters,
    memory: MemEff,
) -> Encoded {
    make_encoded(
        words,
        operands,
        (0..operands.len() as u16).collect(),
        Vec::new(),
        clobbers,
        memory,
        Trap::MayArchitecturalFaultV1,
    )
}

fn finish_mem_bytes(
    bytes: Vec<u8>,
    operands: &[RegisterViewId],
    clobbers: ScratchRegisters,
    memory: MemEff,
) -> Encoded {
    make_encoded_bytes(
        bytes,
        operands,
        (0..operands.len() as u16).collect(),
        Vec::new(),
        clobbers,
        memory,
        Trap::MayArchitecturalFaultV1,
    )
}

fn dot_add_fallback_words(
    signed: bool,
    left: u8,
    right: u8,
    accumulator: u8,
    destination: u8,
    first_scratch: u8,
    second_scratch: u8,
) -> [u32; 6] {
    // Baseline ARMv8.0-A NEON fallback (`linux_arm64`/`windows_arm64`).
    let (mull_lo, mull_hi, addlp) = if signed {
        (0x0e20_c000_u32, 0x4e20_c000_u32, 0x4e60_2800_u32)
    } else {
        (0x2e20_c000_u32, 0x6e20_c000_u32, 0x6e60_2800_u32)
    };
    [
        neon_rrr(mull_lo, first_scratch, left, right),
        neon_rrr(mull_hi, second_scratch, left, right),
        neon_rr(addlp, first_scratch, first_scratch),
        neon_rr(addlp, second_scratch, second_scratch),
        neon_rrr(0x4ea0_bc00, first_scratch, first_scratch, second_scratch),
        neon_rrr(0x4ea0_8400, destination, accumulator, first_scratch),
    ]
}

fn try_special_mem_op(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Option<Result<Encoded, Error>> {
    try_special_mem_op_inner(physical, kind, alternative, operands).transpose()
}

fn try_special_mem_op_inner(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<Option<Encoded>, Error> {
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    let encoded = 'handled: {
        Some(match kind {
            Kind::PackedMovemaskU8x16 | Kind::PackedMovemaskU32x4 | Kind::PackedMovemaskU64x2 => {
                let (family, movemask) = match kind {
                    Kind::PackedMovemaskU8x16 => (Fam::PackedMovemaskU8x16, MovemaskKind::U8x16),
                    Kind::PackedMovemaskU32x4 => (Fam::PackedMovemaskU32x4, MovemaskKind::U32x4),
                    Kind::PackedMovemaskU64x2 => (Fam::PackedMovemaskU64x2, MovemaskKind::U64x2),
                    _ => return Err(Error::EncodedFormMismatch),
                };
                encode_movemask_mem(physical, alternative, family, operands, movemask)?
            }
            Kind::PackedTableLookup2U8x16 => encode_ternary_mem(
                physical,
                alternative,
                Fam::PackedTableLookup2U8x16,
                operands,
                [0, 1, 2],
                neon_rrr(0x4e00_2000, 0, 0, 2), // tbl v0.16b, {v0.16b, v1.16b}, v2.16b
            )?,
            Kind::PackedFmaF32x4 => encode_ternary_mem(
                physical,
                alternative,
                Fam::PackedFmaF32x4,
                operands,
                [2, 0, 1],
                0x4e22_cc20, // fmla v0.4s, v1.4s, v2.4s
            )?,
            Kind::PackedFmaF64x2 => encode_ternary_mem(
                physical,
                alternative,
                Fam::PackedFmaF64x2,
                operands,
                [2, 0, 1],
                0x4e62_cc20, // fmla v0.2d, v1.2d, v2.2d
            )?,
            Kind::PackedBitSelectF32x4 => encode_ternary_mem(
                physical,
                alternative,
                Fam::PackedBitSelectF32x4,
                operands,
                [0, 1, 2],
                0x6e62_1c20, // bsl v0.16b, v1.16b, v2.16b
            )?,
            Kind::PackedDeinterleave3U8x16
            | Kind::PackedInterleave3U8x16
            | Kind::PackedDeinterleave4U8x16
            | Kind::PackedInterleave4U8x16
            | Kind::PackedInterleave4U8x8 => {
                #[allow(clippy::wildcard_enum_match_arm)]
                let (family, load_op, store_op, scratch_count) = match kind {
                    Kind::PackedDeinterleave3U8x16 => (
                        Fam::PackedDeinterleave3U8x16,
                        0x4c40_4000_u32,
                        0x4c00_6000_u32,
                        3_u8,
                    ),
                    Kind::PackedInterleave3U8x16 => (
                        Fam::PackedInterleave3U8x16,
                        0x4c40_6000_u32,
                        0x4c00_4000_u32,
                        3_u8,
                    ),
                    Kind::PackedDeinterleave4U8x16 => (
                        Fam::PackedDeinterleave4U8x16,
                        0x4c40_0000_u32,
                        0x4c00_2000_u32,
                        4_u8,
                    ),
                    Kind::PackedInterleave4U8x16 => (
                        Fam::PackedInterleave4U8x16,
                        0x4c40_2000_u32,
                        0x4c00_0000_u32,
                        4_u8,
                    ),
                    Kind::PackedInterleave4U8x8 => (
                        Fam::PackedInterleave4U8x8,
                        0x0c40_2000_u32,
                        0x0c00_0000_u32,
                        4_u8,
                    ),
                    _ => return Err(Error::EncodedFormMismatch),
                };
                check_alt(physical, alternative, family)?;
                let [source, destination] = resolve_exact_gprs::<2>(physical, operands)?;
                let words = [
                    load_op | (u32::from(source) << 5),
                    store_op | (u32::from(destination) << 5),
                ];
                finish_mem(
                    &words,
                    operands,
                    ScratchRegisters::vectors(0, scratch_count),
                    UNARY_16_TO_16,
                )
            }
            Kind::PackedWidenDupU8x4ToI16x8 => encode_unary_mem_seq(
                physical,
                alternative,
                Fam::PackedWidenDupU8x4ToI16x8,
                operands,
                UNARY_4_TO_16,
                LDR_S0,
                &[0x0e00_3800, 0x2f08_a400], // zip1.8b v0, v0, v0; ushll.8h v0, v0, #0
                STR_Q0,
            )?,
            Kind::PackedUsdotAddU8I8x16ToI32x4 => {
                check_alt(physical, alternative, Fam::PackedUsdotAddU8I8x16ToI32x4)?;
                let [left, right, accumulator, destination] =
                    resolve_exact_gprs::<4>(physical, operands)?;
                let mut words = enc::WordBuf::<14>::new();
                words.push(LDR_Q0 | (u32::from(left) << 5));
                words.push((LDR_Q0 | 1) | (u32::from(right) << 5));
                words.push((LDR_Q0 | 2) | (u32::from(accumulator) << 5));
                words.extend_slice(&mixed_dot_words(0, 1, 2, 2, [3, 4, 5]));
                words.push((STR_Q0 | 2) | (u32::from(destination) << 5));
                finish_mem_bytes(
                    words.into_bytes(),
                    operands,
                    ScratchRegisters::vectors(0, 6),
                    TERNARY_MEM,
                )
            }
            Kind::PackedUdotAddU8x16ToU32x4 | Kind::PackedSdotAddI8x16ToI32x4 => {
                let signed = kind == Kind::PackedSdotAddI8x16ToI32x4;
                let family = if signed {
                    Fam::PackedSdotAddI8x16ToI32x4
                } else {
                    Fam::PackedUdotAddU8x16ToU32x4
                };
                if physical.identity()
                    != crate::canonical_aarch64_physical_register_model_identity()
                    || alternative.family != family
                    || alternative.variant > 1
                {
                    return Err(Error::EncodedFormMismatch);
                }
                let registers = resolve_exact_gprs::<4>(physical, operands)?;
                let mut words = enc::WordBuf::<10>::new();
                words.push(LDR_Q0 | (u32::from(registers[0]) << 5));
                words.push((LDR_Q0 | 1) | (u32::from(registers[1]) << 5));
                words.push((LDR_Q0 | 2) | (u32::from(registers[2]) << 5));
                let scratch_count = if alternative.variant == 0 {
                    let dot_op = if signed {
                        0x4e80_9400_u32
                    } else {
                        0x6e80_9400_u32
                    };
                    words.push(neon_rrr(dot_op, 2, 0, 1)); // udot/sdot.4s v2, v0, v1
                    3
                } else {
                    words.extend_slice(&dot_add_fallback_words(signed, 0, 1, 2, 2, 3, 4));
                    5
                };
                words.push((STR_Q0 | 2) | (u32::from(registers[3]) << 5));
                finish_mem_bytes(
                    words.into_bytes(),
                    operands,
                    ScratchRegisters::vectors(0, scratch_count),
                    TERNARY_MEM,
                )
            }
            Kind::PackedClmulStepU64x2 => encode_binary_mem_seq(
                physical,
                alternative,
                Fam::PackedClmulStepU64x2,
                operands,
                LDR_Q0,
                &[0x0ee1_e002, 0x4ee1_e000, 0x6e22_1c00], // pmull.1q; pmull2.1q; eor.16b
                STR_Q0,
                3,
            )?,
            Kind::PackedShuffleI16x8 { lanes } => {
                let pattern = Fast::from_lanes(lanes).ok_or(Error::EncodedFormMismatch)?;
                check_alt(physical, alternative, Fam::PackedShuffleI16x8)?;
                let registers = resolve_exact_gprs::<3>(physical, operands)?;
                let mut words = enc::WordBuf::<8>::new();
                words.push(LDR_Q0 | (u32::from(registers[0]) << 5));
                words.push((LDR_Q0 | 1) | (u32::from(registers[1]) << 5));
                append_fast_shuffle(&mut words, pattern, 0, 0, 1);
                words.push(STR_Q0 | (u32::from(registers[2]) << 5));
                finish_mem_bytes(
                    words.into_bytes(),
                    operands,
                    ScratchRegisters::vectors(0, 2),
                    BINARY_MEM,
                )
            }
            Kind::PackedShuffleGeneralI16x8 { lanes } => {
                if lanes.iter().any(|&lane| lane >= 16) {
                    return Err(Error::EncodedFormMismatch);
                }
                check_alt(physical, alternative, Fam::PackedShuffleGeneralI16x8)?;
                let registers = resolve_exact_gprs::<4>(physical, operands)?;
                if registers[..3].contains(&registers[3]) {
                    return Err(Error::EncodedFormMismatch);
                }
                let mut words = enc::WordBuf::<12>::new();
                words.push(LDR_Q0 | (u32::from(registers[0]) << 5));
                words.push((LDR_Q0 | 1) | (u32::from(registers[1]) << 5));
                for (destination_lane, &source_lane) in lanes.iter().enumerate() {
                    let source_vec = u32::from(source_lane >= 8);
                    let source_index = u32::from(source_lane & 7);
                    words.push(
                        0x6e02_0402
                            | ((destination_lane as u32) << 18)
                            | (source_index << 12)
                            | (source_vec << 5),
                    );
                }
                words.push((STR_Q0 | 2) | (u32::from(registers[2]) << 5));
                make_encoded_bytes(
                    words.into_bytes(),
                    operands,
                    vec![0, 1, 2],
                    vec![3],
                    ScratchRegisters::vectors(0, 3),
                    BINARY_MEM,
                    Trap::MayArchitecturalFaultV1,
                )
            }
            Kind::PackedShiftLeftBytesU8x16 { count }
            | Kind::PackedShiftRightBytesU8x16 { count } => {
                if count >= 16 {
                    return Err(Error::EncodedFormMismatch);
                }
                let is_left = matches!(kind, Kind::PackedShiftLeftBytesU8x16 { .. });
                check_alt(
                    physical,
                    alternative,
                    if is_left {
                        Fam::PackedShiftLeftBytesU8x16
                    } else {
                        Fam::PackedShiftRightBytesU8x16
                    },
                )?;
                let registers = resolve_exact_gprs::<2>(physical, operands)?;
                let (vn, vm, imm4) = if is_left && count > 0 {
                    (1u32, 0u32, u32::from(16 - count))
                } else {
                    (0u32, 1u32, u32::from(count))
                };
                let words = [
                    LDR_Q0 | (u32::from(registers[0]) << 5),
                    0x6f00_e401, // movi v1.2d, #0
                    0x6e00_0000 | (vm << 16) | (imm4 << 11) | (vn << 5),
                    STR_Q0 | (u32::from(registers[1]) << 5),
                ];
                finish_mem(
                    &words,
                    operands,
                    ScratchRegisters::vectors(0, 2),
                    UNARY_16_TO_16,
                )
            }
            Kind::PackedShuffleU32x4 { control } => {
                check_alt(physical, alternative, Fam::PackedShuffleU32x4)?;
                let registers = resolve_exact_gprs::<2>(physical, operands)?;
                let mut words = enc::WordBuf::<8>::new();
                words.push(LDR_Q0 | (u32::from(registers[0]) << 5));
                append_shuffle_u32x4(&mut words, 1, 0, control);
                words.push((STR_Q0 | 1) | (u32::from(registers[1]) << 5));
                finish_mem_bytes(
                    words.into_bytes(),
                    operands,
                    ScratchRegisters::vectors(0, 2),
                    UNARY_16_TO_16,
                )
            }
            _ => break 'handled None,
        })
    };
    Ok(encoded)
}

fn append_shuffle_u32x4<const N: usize>(
    words: &mut enc::WordBuf<N>,
    destination: u8,
    source: u8,
    control: u8,
) {
    let lanes = [
        control & 3,
        (control >> 2) & 3,
        (control >> 4) & 3,
        (control >> 6) & 3,
    ];
    let destination_bits = u32::from(destination);
    let source_bits = u32::from(source);
    if lanes[0] == lanes[1] && lanes[1] == lanes[2] && lanes[2] == lanes[3] {
        // dup vd.4s, vs.s[lane]
        words.push(
            0x4e04_0400 | (u32::from(lanes[0]) << 19) | (source_bits << 5) | destination_bits,
        );
    } else if control == 0x44 {
        // dup vd.2d, vs.d[0]
        words.push(0x4e08_0400 | (source_bits << 5) | destination_bits);
    } else if control == 0xee {
        // dup vd.2d, vs.d[1]
        words.push(0x4e18_0400 | (source_bits << 5) | destination_bits);
    } else if control == 0xe4 {
        // mov vd.16b, vs.16b
        words.push(neon_rrr(0x4ea0_1c00, destination, source, source));
    } else if control == 0xb1 {
        // rev64 vd.4s, vs.4s
        words.push(0x4ea0_0800 | (source_bits << 5) | destination_bits);
    } else if control == 0x4e {
        // ext vd.16b, vs.16b, vs.16b, #8
        words.push(0x6e00_4000 | (source_bits << 16) | (source_bits << 5) | destination_bits);
    } else if control == 0x39 {
        // lanes = [1, 2, 3, 0] -> ext vd.16b, vs.16b, vs.16b, #4
        words.push(0x6e00_2000 | (source_bits << 16) | (source_bits << 5) | destination_bits);
    } else if control == 0x93 {
        // lanes = [3, 0, 1, 2] -> ext vd.16b, vs.16b, vs.16b, #12
        words.push(0x6e00_6000 | (source_bits << 16) | (source_bits << 5) | destination_bits);
    } else if control == 0x1b {
        // rev64 vd.4s, vs.4s; ext vd.16b, vd.16b, vd.16b, #8
        words.push(0x4ea0_0800 | (source_bits << 5) | destination_bits);
        words.push(
            0x6e00_4000 | (destination_bits << 16) | (destination_bits << 5) | destination_bits,
        );
    } else {
        for (destination_index, &source_index) in lanes.iter().enumerate() {
            // ins vd.s[destination_index], vs.s[source_index]
            words.push(
                0x6e04_0400
                    | ((destination_index as u32) << 19)
                    | (u32::from(source_index) << 13)
                    | (source_bits << 5)
                    | destination_bits,
            );
        }
    }
}

#[cfg(test)]
mod shuffle_tests {
    use super::{append_shuffle_u32x4, enc};

    #[test]
    fn rotate_shuffles_encode_single_ext_and_non_rotate_keeps_ins_fallback() {
        for (control, base_opcode) in [(0x39_u8, 0x6e00_2000_u32), (0x93_u8, 0x6e00_6000_u32)] {
            for (destination, source) in [(1_u8, 2_u8), (5_u8, 5_u8)] {
                let mut words = enc::WordBuf::<4>::new();
                append_shuffle_u32x4(&mut words, destination, source, control);
                let expected = base_opcode
                    | (u32::from(source) << 16)
                    | (u32::from(source) << 5)
                    | u32::from(destination);
                assert_eq!(words.into_bytes(), expected.to_le_bytes());
            }
        }

        // Control 0x27 = [3, 1, 2, 0] is not a rotation; keep 4-word `ins` sequence.
        let mut fallback = enc::WordBuf::<4>::new();
        append_shuffle_u32x4(&mut fallback, 1, 2, 0x27);
        assert_eq!(fallback.into_bytes().len(), 16);
    }
}
