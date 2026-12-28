// Encodes register-resident AArch64 NEON vector ops, indexed/pair vector
// loads/stores, F16/F32 conversions, reductions, and structure transfers.
use super::{
    BINARY_MEM, Encoded, Error, Fam, Fast, Kind, LDR_Q0, MachineAlternativeKey, MemEff,
    RegisterViewId, STR_Q0, ScratchRegisters, Trap, ValidatedPhysicalRegisterModel,
    append_fast_shuffle, append_shuffle_u32x4, check_alt, enc, encode_vector_mem_word,
    make_encoded, make_encoded_bytes, neon_rr, neon_rrr, resolve_exact_gprs, resolve_float64,
    resolve_gpr, resolve_vec,
};
use register_model::RegisterUnitId;

const NO_SCRATCH: ScratchRegisters = ScratchRegisters::vectors(0, 0);

fn finish_reg_bytes(
    bytes: Vec<u8>,
    operands: &[RegisterViewId],
    read_index: Vec<u16>,
    write_index: Vec<u16>,
    scratch: ScratchRegisters,
) -> Encoded {
    make_encoded_bytes(
        bytes,
        operands,
        read_index,
        write_index,
        scratch,
        MemEff::NoneV1,
        Trap::NeverV1,
    )
}

fn finish_reg(
    words: &[u32],
    operands: &[RegisterViewId],
    read_index: Vec<u16>,
    write_index: Vec<u16>,
    scratch: ScratchRegisters,
) -> Encoded {
    make_encoded(
        words,
        operands,
        read_index,
        write_index,
        scratch,
        MemEff::NoneV1,
        Trap::NeverV1,
    )
}

fn resolve_exact_vecs<const N: usize>(
    physical: &ValidatedPhysicalRegisterModel,
    operands: &[RegisterViewId],
) -> Result<[u8; N], Error> {
    if operands.len() != N {
        return Err(Error::OperandCountMismatch);
    }
    let mut output_bytes = [0u8; N];
    for (slot, &id) in output_bytes.iter_mut().zip(operands.iter()) {
        *slot = resolve_vec(physical, id)?;
    }
    Ok(output_bytes)
}

fn fpcr_units(physical: &ValidatedPhysicalRegisterModel) -> Result<Vec<RegisterUnitId>, Error> {
    if physical.identity() == crate::canonical_aarch64_physical_register_model_identity() {
        static CANONICAL_FPCR_UNITS: std::sync::OnceLock<Vec<RegisterUnitId>> =
            std::sync::OnceLock::new();
        let units = CANONICAL_FPCR_UNITS.get_or_init(|| {
            physical
                .model()
                .view_named("fpcr")
                .expect("canonical aarch64 fpcr view")
                .units
                .clone()
        });
        return Ok(units.clone());
    }
    Ok(physical
        .model()
        .view_named("fpcr")
        .ok_or(Error::EncodedFormMismatch)?
        .units
        .clone())
}

// NEON accumulate instructions (`fmla`, `mla`, `mls`, `umlal`, `smlal`,
// `udot`, `sdot`) overwrite their accumulator `vd`. When `d` aliases `a` or
// `b`, stage `c` in a free `v28..v31` scratch so neither input is clobbered
// before the accumulate executes.
fn emit_ternary_acc(
    acc_op: u32,
    first: u8,
    second: u8,
    accumulator: u8,
    destination: u8,
) -> enc::WordBuf<3> {
    let mut words = enc::WordBuf::<3>::new();
    if destination == accumulator {
        words.push(neon_rrr(acc_op, destination, first, second));
    } else if destination != first && destination != second {
        words.push(neon_rrr(0x4ea0_1c00, destination, accumulator, accumulator)); // mov.16b vd, vc
        words.push(neon_rrr(acc_op, destination, first, second));
    } else {
        let scratch = [31_u8, 30, 29, 28]
            .into_iter()
            .find(|&candidate| {
                candidate != first && candidate != second && candidate != accumulator
            })
            .expect("4 scratches minus at most 3 inputs");
        words.push(neon_rrr(0x4ea0_1c00, scratch, accumulator, accumulator)); // mov.16b v(scratch), vc
        words.push(neon_rrr(acc_op, scratch, first, second));
        words.push(neon_rrr(0x4ea0_1c00, destination, scratch, scratch)); // mov.16b vd, v(scratch)
    }
    words
}

// Resolves an arbitrary vector register permutation into `dst` (for AArch64
// `tbl`, `st3`, and `st4`, which require consecutive register tuples), breaking
// move cycles with a free register in `scratch_lo..=31`.
fn emit_parallel_vec_moves<const N: usize>(
    words: &mut enc::WordBuf<N>,
    current: &mut [u8],
    destination: &[u8],
    scratch_lo: u8,
) -> Result<(), Error> {
    let count = current.len();
    loop {
        while let Some(ready_index) = (0..count).find(|&slot_index| {
            current[slot_index] != destination[slot_index]
                && !current.iter().enumerate().any(|(other_index, &register)| {
                    other_index != slot_index && register == destination[slot_index]
                })
        }) {
            let target = destination[ready_index];
            let source = current[ready_index];
            words.push(neon_rrr(0x4ea0_1c00, target, source, source));
            current[ready_index] = target;
        }
        let Some(cycle_index) =
            (0..count).find(|&slot_index| current[slot_index] != destination[slot_index])
        else {
            return Ok(());
        };
        let free = (scratch_lo..=31)
            .find(|reg| !current.contains(reg))
            .ok_or(Error::EncodedFormMismatch)?;
        let displaced = current[cycle_index];
        words.push(neon_rrr(0x4ea0_1c00, free, displaced, displaced));
        for slot in current.iter_mut() {
            if *slot == displaced {
                *slot = free;
            }
        }
    }
}

/// Encode a 2-input pair-narrowing op (`narrow_lo vd, vl; narrow_hi vd, vr`)
/// safely for every `(l, r, d)` in `0..32`, clobbering at most `q30` and `q31`.
fn encode_pair_narrow_reg(
    left: u8,
    right: u8,
    destination: u8,
    lo_op: u32,
    hi_op: u32,
) -> enc::WordBuf<3> {
    let mut words = enc::WordBuf::<3>::new();
    if destination != right {
        words.push(neon_rr(lo_op, destination, left));
        words.push(neon_rr(hi_op, destination, right));
    } else if left == right {
        // Both halves narrow the same input register: narrow once into low 64 bits
        // and duplicate lane 0 into lane 1 (`dup vd.2d, vd.d[0]`).
        words.push(neon_rr(lo_op, destination, left));
        words.push(0x4e08_0400 | (u32::from(destination) << 5) | u32::from(destination));
    } else if left != 31 && right != 31 {
        words.push(neon_rrr(0x4ea0_1c00, 31, right, right)); // mov.16b v31, vr
        words.push(neon_rr(lo_op, destination, left));
        words.push(neon_rr(hi_op, destination, 31));
    } else if left == 31 {
        words.push(neon_rr(lo_op, 31, 31));
        words.push(neon_rr(hi_op, 31, right));
        words.push(neon_rrr(0x4ea0_1c00, destination, 31, 31)); // mov.16b vd, v31
    } else if left != 30 {
        words.push(neon_rrr(0x4ea0_1c00, 30, right, right)); // mov.16b v30, v31
        words.push(neon_rr(lo_op, destination, left));
        words.push(neon_rr(hi_op, destination, 30));
    } else {
        words.push(neon_rr(lo_op, 30, 30));
        words.push(neon_rr(hi_op, 30, right));
        words.push(neon_rrr(0x4ea0_1c00, destination, 30, 30)); // mov.16b v31, v30
    }
    words
}

fn encode_pair_narrow_form(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    family: Fam,
    operands: &[RegisterViewId],
    shift_bounds: Option<(u8, u8, u8)>,
    lo_op: u32,
    hi_op: u32,
) -> Result<Encoded, Error> {
    check_alt(physical, alternative, family)?;
    let immediate = if let Some((count, width, max_count)) = shift_bounds {
        if count == 0 || count > max_count {
            return Err(Error::EncodedFormMismatch);
        }
        u32::from(width - count) << 16
    } else {
        0
    };
    let [left, right, destination] = resolve_exact_vecs::<3>(physical, operands)?;
    let words = encode_pair_narrow_reg(
        left,
        right,
        destination,
        lo_op | immediate,
        hi_op | immediate,
    );
    Ok(finish_reg_bytes(
        words.into_bytes(),
        operands,
        vec![0, 1],
        vec![2],
        ScratchRegisters::vectors(30, 2),
    ))
}

fn encode_difference(
    operation: selected_instructions::PackedDifferenceOp,
    left: u8,
    right: u8,
    destination: u8,
) -> enc::WordBuf<2> {
    use selected_instructions::PackedDifferenceOp as Op;
    let mut words = enc::WordBuf::<2>::new();
    match operation {
        Op::AbsDiffU8x16 => words.push(neon_rrr(0x6e20_7400, destination, left, right)),
        Op::AbsDiffU16x8 => words.push(neon_rrr(0x6e60_7400, destination, left, right)),
        Op::AbsDiffI32x4 => words.push(neon_rrr(0x4ea0_7400, destination, left, right)),
        Op::AbsDiffU32x4 => words.push(neon_rrr(0x6ea0_7400, destination, left, right)),
        Op::AccumulatePairsU8x16 | Op::AccumulatePairsU16x8 | Op::AccumulatePairsI16x8 => {
            let (accumulate, pair_sum, add) = match operation {
                Op::AccumulatePairsU8x16 => (0x6e20_6800, 0x6e20_2800, 0x4e60_8400),
                Op::AccumulatePairsU16x8 => (0x6e60_6800, 0x6e60_2800, 0x4ea0_8400),
                Op::AccumulatePairsI16x8 => (0x4e60_6800, 0x4e60_2800, 0x4ea0_8400),
                Op::AbsDiffU8x16 | Op::AbsDiffU16x8 | Op::AbsDiffI32x4 | Op::AbsDiffU32x4 => {
                    return words;
                }
            };
            // UADALP and SADALP read the old destination; with a separate
            // accumulator the pair sum may overwrite the source before the add.
            if destination == right {
                words.push(neon_rr(accumulate, destination, left));
            } else {
                words.push(neon_rr(pair_sum, destination, left));
                words.push(neon_rrr(add, destination, destination, right));
            }
        }
    }
    words
}

fn encode_movemask_reg(
    physical: &ValidatedPhysicalRegisterModel,
    alternative: MachineAlternativeKey,
    family: Fam,
    operands: &[RegisterViewId],
    build_body: impl FnOnce(u32, u32) -> enc::WordBuf<11>,
) -> Result<Encoded, Error> {
    check_alt(physical, alternative, family)?;
    let &[src_id, dst_id] = operands else {
        return Err(Error::OperandCountMismatch);
    };
    let source = resolve_vec(physical, src_id)?;
    let destination = resolve_gpr(physical, dst_id)?;
    let words = build_body(u32::from(source), u32::from(destination));
    Ok(finish_reg_bytes(
        words.into_bytes(),
        operands,
        vec![0],
        vec![1],
        ScratchRegisters::vectors(30, 2),
    ))
}

fn mem_load_store_effects(
    is_load: bool,
    base_reads: Vec<u16>,
    destination_ops: Vec<u16>,
    byte_count: u16,
) -> (Vec<u16>, Vec<u16>, MemEff) {
    if is_load {
        (
            base_reads,
            destination_ops,
            MemEff::PackedVectorLoadBytesV1 {
                pointer_operand: 0,
                byte_count,
            },
        )
    } else {
        let mut reads = base_reads;
        reads.extend(destination_ops);
        (
            reads,
            Vec::new(),
            MemEff::PackedVectorStoreBytesV1 {
                pointer_operand: 0,
                byte_count,
            },
        )
    }
}

fn vec_shift_word(
    count: u8,
    width: u8,
    base: u32,
    is_left: bool,
    source: u8,
    destination: u8,
) -> Result<u32, Error> {
    if count >= width {
        return Err(Error::EncodedFormMismatch);
    }
    Ok(if count == 0 {
        neon_rrr(0x4ea0_1c00, destination, source, source) // mov v(d).16b, v(s).16b
    } else {
        let shift = if is_left { count } else { width - count };
        base | (u32::from(shift) << 16) | (u32::from(source) << 5) | u32::from(destination)
    })
}

fn narrow_shift_word(
    count: u8,
    zero_op: Option<u32>,
    shift_op: u32,
    source: u8,
    destination: u8,
) -> Result<u32, Error> {
    if count > 8 {
        return Err(Error::EncodedFormMismatch);
    }
    if count == 0 {
        zero_op
            .map(|opcode| neon_rr(opcode, destination, source))
            .ok_or(Error::EncodedFormMismatch)
    } else {
        Ok(shift_op
            | (u32::from(16 - count) << 16)
            | (u32::from(source) << 5)
            | u32::from(destination))
    }
}

pub(super) fn try_encode(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Option<Result<Encoded, Error>> {
    try_binary_vec_reg_op(physical, kind, alternative, operands)
        .or_else(|| try_ternary_acc_reg_op(physical, kind, alternative, operands))
        .or_else(|| try_unary_vec_reg_op(physical, kind, alternative, operands))
        .or_else(|| try_other_op(physical, kind, alternative, operands))
}

macro_rules! binary_vec_reg_ops {
    ($($variant:ident => ($opcode:expr, $swap:expr)),* $(,)?) => {
        fn try_binary_vec_reg_op(
            physical: &ValidatedPhysicalRegisterModel,
            kind: Kind,
            alternative: MachineAlternativeKey,
            operands: &[RegisterViewId],
        ) -> Option<Result<Encoded, Error>> {
            #[allow(clippy::wildcard_enum_match_arm)]
            let (family, opcode, swap, align_count) = match kind {
                $(Kind::$variant => (Fam::$variant, $opcode, $swap, None),)*
                Kind::PackedAlignRightBytesU8x16Reg { count } => {
                    (Fam::PackedAlignRightBytesU8x16Reg, 0x6e00_0000_u32, false, Some(count))
                }
                _ => return None,
            };
            Some((|| {
                check_alt(physical, alternative, family)?;
                let &[lhs_id, rhs_id, dst_id] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                if let Some(count) = align_count
                    && count >= 16
                {
                    return Err(Error::EncodedFormMismatch);
                }
                let left = resolve_vec(physical, lhs_id)?;
                let right = resolve_vec(physical, rhs_id)?;
                let destination = resolve_vec(physical, dst_id)?;
                let word = if let Some(count) = align_count {
                    // ext vd.16b, vr.16b (low=right), vl.16b (high=left), #count
                    opcode
                        | (u32::from(left) << 16)
                        | (u32::from(count) << 11)
                        | (u32::from(right) << 5)
                        | u32::from(destination)
                } else if swap {
                    neon_rrr(opcode, destination, right, left)
                } else {
                    neon_rrr(opcode, destination, left, right)
                };
                let mut encoded = finish_reg(&[word], operands, vec![0, 1], vec![2], NO_SCRATCH);
                if matches!(
                    kind,
                    Kind::PackedAddF32x4Reg | Kind::PackedSubF32x4Reg | Kind::PackedMulF32x4Reg
                ) {
                    encoded.footprint.encoded.implicit_unit_uses = fpcr_units(physical)?;
                }
                Ok(encoded)
            })())
        }
    };
}

binary_vec_reg_ops! {
    PackedAddU8x16Reg => (0x4e20_8400_u32, false),
    PackedUnpackLowBytesU8x16Reg => (0x4e00_3800_u32, false), // zip1.16b
    PackedUnpackHighBytesU8x16Reg => (0x4e00_7800_u32, false), // zip2.16b
    PackedAddI16x8Reg => (0x4e60_8400_u32, false),
    PackedSubI16x8Reg => (0x6e60_8400_u32, false),
    PackedMinI16x8Reg => (0x4e60_6c00_u32, false),
    PackedCmpGtI16x8Reg => (0x4e60_3400_u32, false),
    PackedBitAndI16x8Reg => (0x4e20_1c00_u32, false),
    // pandn(lhs, rhs) = (~lhs) & rhs = bic(rhs, lhs)
    PackedBitAndNotI16x8Reg => (0x4e60_1c00_u32, true),
    PackedAddU32x4Reg => (0x4ea0_8400_u32, false),
    PackedBitXorU64x2Reg => (0x6e20_1c00_u32, false),
    PackedAddF32x4Reg => (0x4e20_d400_u32, false),
    PackedSubF32x4Reg => (0x4ea0_d400_u32, false),
    PackedMulF32x4Reg => (0x6e20_dc00_u32, false),
    PackedAbsDiffI16x8Reg => (0x4e60_7400_u32, false),
    PackedMulI16x8Reg => (0x4e60_9c00_u32, false),
    PackedTblU8x16Reg => (0x4e00_0000_u32, false),
    PackedBitOrU8x16Reg => (0x4ea0_1c00_u32, false),
    PackedCmpEqU8x16Reg => (0x6e20_8c00_u32, false),
    PackedCmpGtI8x16Reg => (0x4e20_3400_u32, false),
    PackedBitAndU8x16Reg => (0x4e20_1c00_u32, false),
    PackedBitAndU32x4Reg => (0x4e20_1c00_u32, false),
    // pandn(mask, value) = (~mask) & value = bic(value, mask)
    PackedBitAndNotU32x4Reg => (0x4e60_1c00_u32, true),
    PackedBitXorU32x4Reg => (0x6e20_1c00_u32, false),
    PackedBitOrU32x4Reg => (0x4ea0_1c00_u32, false),
    PackedMulI32x4Reg => (0x4ea0_9c00_u32, false),
    PackedSubI32x4Reg => (0x6ea0_8400_u32, false),
    PackedSubU8x16Reg => (0x6e20_8400_u32, false),
    PackedMinU8x16Reg => (0x6e20_6c00_u32, false),
    PackedMaxU8x16Reg => (0x6e20_6400_u32, false),
    PackedCmpEqU32x4Reg => (0x6ea0_8c00_u32, false),
    PackedCmpGtI32x4Reg => (0x4ea0_3400_u32, false),
    PackedDivF32x4Reg => (0x6e20_fc00_u32, false),
    PackedAddF64x2Reg => (0x4e60_d400_u32, false),
    PackedSubF64x2Reg => (0x4ee0_d400_u32, false),
    PackedMulF64x2Reg => (0x6e60_dc00_u32, false),
    PackedDivF64x2Reg => (0x6e60_fc00_u32, false),
    PackedMinF32x4Reg => (0x4ea0_c400_u32, false),
    PackedMaxF32x4Reg => (0x4e20_c400_u32, false),
    PackedMinF64x2Reg => (0x4ee0_c400_u32, false),
    PackedMaxF64x2Reg => (0x4e60_c400_u32, false),
    PackedCmpEqF32x4Reg => (0x4e20_e400_u32, false),
    PackedCmpLtF32x4Reg => (0x6ea0_e400_u32, true),
    PackedCmpLeF32x4Reg => (0x6e20_e400_u32, true),
    PackedCmpEqF64x2Reg => (0x4e60_e400_u32, false),
    PackedCmpLtF64x2Reg => (0x6ee0_e400_u32, true),
    PackedCmpLeF64x2Reg => (0x6e60_e400_u32, true),
    PackedMulHighRoundScaleI16x8Reg => (0x6e60_b400_u32, false),
    PackedAddU64x2Reg => (0x4ee0_8400_u32, false),
    PackedSubU64x2Reg => (0x6ee0_8400_u32, false),
    PackedMaxI16x8Reg => (0x4e60_6400_u32, false),
    PackedCmpEqI16x8Reg => (0x6e60_8c00_u32, false),
    PackedSaturatingAddU8x16Reg => (0x6e20_0c00_u32, false),
    PackedSaturatingSubU8x16Reg => (0x6e20_2c00_u32, false),
    PackedSaturatingAddI8x16Reg => (0x4e20_0c00_u32, false),
    PackedSaturatingSubI8x16Reg => (0x4e20_2c00_u32, false),
    PackedSaturatingAddI16x8Reg => (0x4e60_0c00_u32, false),
    PackedSaturatingSubI16x8Reg => (0x4e60_2c00_u32, false),
    PackedSaturatingAddU16x8Reg => (0x6e60_0c00_u32, false),
    PackedSaturatingSubU16x8Reg => (0x6e60_2c00_u32, false),
    PackedMinI8x16Reg => (0x4e20_6c00_u32, false),
    PackedMaxI8x16Reg => (0x4e20_6400_u32, false),
    PackedMinU16x8Reg => (0x6e60_6c00_u32, false),
    PackedMaxU16x8Reg => (0x6e60_6400_u32, false),
    PackedMinI32x4Reg => (0x4ea0_6c00_u32, false),
    PackedMaxI32x4Reg => (0x4ea0_6400_u32, false),
    PackedMinU32x4Reg => (0x6ea0_6c00_u32, false),
    PackedMaxU32x4Reg => (0x6ea0_6400_u32, false),
    PackedAvgU8x16Reg => (0x6e20_1400_u32, false),
    PackedAvgU16x8Reg => (0x6e60_1400_u32, false),
    PackedCmpEqU64x2Reg => (0x6ee0_8c00_u32, false),
    PackedCmpGtI64x2Reg => (0x4ee0_3400_u32, false),
    PackedWidenAddU8x8ToI16x8Reg => (0x2e20_0000_u32, false), // uaddl.8h
    PackedWidenAddHighU8x16ToI16x8Reg => (0x6e20_0000_u32, false), // uaddl2.8h
    PackedWidenMulU8x8ToU16x8Reg => (0x2e20_c000_u32, false), // umull.8h
    PackedWidenMulHighU8x16ToU16x8Reg => (0x6e20_c000_u32, false), // umull2.8h
    PackedWidenMulI16x4ToI32x4Reg => (0x0e60_c000_u32, false), // smull.4s
    PackedWidenMulHighI16x8ToI32x4Reg => (0x4e60_c000_u32, false), // smull2.4s
    PackedWidenMulI32x2ToI64x2Reg => (0x0ea0_c000_u32, false), // smull.2d
    PackedWidenMulHighI32x4ToI64x2Reg => (0x4ea0_c000_u32, false), // smull2.2d
    PackedWidenMulU32x2ToU64x2Reg => (0x2ea0_c000_u32, false), // umull.2d
    PackedWidenMulHighU32x4ToU64x2Reg => (0x6ea0_c000_u32, false), // umull2.2d
    PackedCmpGeU16x8Reg => (0x6e60_3c00_u32, false), // cmhs.8h
    PackedCmpGtU16x8Reg => (0x6e60_3400_u32, false), // cmhi.8h
    PackedSubHalvingU16x8Reg => (0x6e60_2400_u32, false), // uhsub.8h
    PackedShiftLanesI16x8Reg => (0x4e60_4400_u32, false), // sshl.8h
    PackedShiftLanesU16x8Reg => (0x6e60_4400_u32, false), // ushl.8h
}

macro_rules! ternary_acc_reg_ops {
    ($($variant:ident => $opcode:expr),* $(,)?) => {
        fn try_ternary_acc_reg_op(
            physical: &ValidatedPhysicalRegisterModel,
            kind: Kind,
            alternative: MachineAlternativeKey,
            operands: &[RegisterViewId],
        ) -> Option<Result<Encoded, Error>> {
            #[allow(clippy::wildcard_enum_match_arm)]
            let (family, acc_op) = match kind {
                $(Kind::$variant => (Fam::$variant, $opcode),)*
                _ => return None,
            };
            Some((|| {
                check_alt(physical, alternative, family)?;
                let [first, second, third, destination] = resolve_exact_vecs::<4>(physical, operands)?;
                let words = emit_ternary_acc(acc_op, first, second, third, destination);
                Ok(finish_reg_bytes(
                    words.into_bytes(),
                    operands,
                    vec![0, 1, 2],
                    vec![3],
                    ScratchRegisters::vectors(28, 4),
                ))
            })())
        }
    };
}

ternary_acc_reg_ops! {
    PackedMulAddI32x4Reg => 0x4ea0_9400_u32, // mla vd.4s, va.4s, vb.4s
    PackedMulSubI32x4Reg => 0x6ea0_9400_u32, // mls vd.4s, va.4s, vb.4s
    PackedMulAddI16x8Reg => 0x4e60_9400_u32, // mla vd.8h, va.8h, vb.8h
    PackedMulSubI16x8Reg => 0x6e60_9400_u32, // mls vd.8h, va.8h, vb.8h
    PackedWidenMulAddI16x4ToI32x4Reg => 0x0e60_8000_u32, // smlal vd.4s, va.4h, vb.4h
    PackedWidenMulAddHighI16x8ToI32x4Reg => 0x4e60_8000_u32, // smlal2 vd.4s, va.8h, vb.8h
    PackedWidenMulAddI32x2ToI64x2Reg => 0x0ea0_8000_u32, // smlal vd.2d, va.2s, vb.2s
    PackedWidenMulAddHighI32x4ToI64x2Reg => 0x4ea0_8000_u32, // smlal2 vd.2d, va.4s, vb.4s
    PackedWidenMulAddU32x2ToU64x2Reg => 0x2ea0_8000_u32, // umlal vd.2d, va.2s, vb.2s
    PackedWidenMulAddHighU32x4ToU64x2Reg => 0x6ea0_8000_u32, // umlal2 vd.2d, va.4s, vb.4s
    PackedWidenMulAddU8x8ToU16x8Reg => 0x2e20_8000_u32, // umlal vd.8h, va.8b, vb.8b
    PackedWidenMulAddHighU8x16ToU16x8Reg => 0x6e20_8000_u32, // umlal2 vd.8h, va.16b, vb.16b
    PackedFmaF32x4Reg => 0x4e20_cc00_u32, // fmla vd.4s, va.4s, vb.4s
    PackedFmaF64x2Reg => 0x4e60_cc00_u32, // fmla vd.2d, va.2d, vb.2d
}

macro_rules! unary_vec_reg_ops {
    (
        fixed { $($fvar:ident => $fop:expr),* $(,)? }
        shifts { $($svar:ident => ($swidth:expr, $sbase:expr, $sleft:expr)),* $(,)? }
        narrow { $($nvar:ident => ($nzero:expr, $nshift:expr)),* $(,)? }
    ) => {
        fn try_unary_vec_reg_op(
            physical: &ValidatedPhysicalRegisterModel,
            kind: Kind,
            alternative: MachineAlternativeKey,
            operands: &[RegisterViewId],
        ) -> Option<Result<Encoded, Error>> {
            enum UnarySpec {
                Fixed(u32),
                Shift(u8, u8, u32, bool),
                Narrow(u8, Option<u32>, u32),
            }
            #[allow(clippy::wildcard_enum_match_arm)]
            let (family, spec) = match kind {
                $(Kind::$fvar => (Fam::$fvar, UnarySpec::Fixed($fop)),)*
                $(Kind::$svar { count } => (Fam::$svar, UnarySpec::Shift(count, $swidth, $sbase, $sleft)),)*
                $(Kind::$nvar { count } => (Fam::$nvar, UnarySpec::Narrow(count, $nzero, $nshift)),)*
                _ => return None,
            };
            Some((|| {
                check_alt(physical, alternative, family)?;
                let [source, destination] = resolve_exact_vecs::<2>(physical, operands)?;
                let word = match spec {
                    UnarySpec::Fixed(opcode) => neon_rr(opcode, destination, source),
                    UnarySpec::Shift(count, width, base, is_left) => {
                        vec_shift_word(count, width, base, is_left, source, destination)?
                    }
                    UnarySpec::Narrow(count, zero_op, shift_op) => {
                        narrow_shift_word(count, zero_op, shift_op, source, destination)?
                    }
                };
                Ok(finish_reg(&[word], operands, vec![0], vec![1], NO_SCRATCH))
            })())
        }
    };
}

unary_vec_reg_ops! {
    fixed {
        PackedAbsI16x8Reg => 0x4e60_b800_u32,
        PackedAbsI8x16Reg => 0x4e20_b800_u32,
        PackedAbsI32x4Reg => 0x4ea0_b800_u32,
        PackedSqrtF32x4Reg => 0x6ea1_f800_u32,
        PackedNegF32x4Reg => 0x6ea0_f800_u32,
        PackedSqrtF64x2Reg => 0x6ee1_f800_u32,
        PackedConvertI32x4ToF32x4Reg => 0x4e21_d800_u32, // scvtf v(d).4s, v(s).4s
        PackedConvertF32x4ToI32x4SaturatingReg => 0x4ea1_b800_u32, // fcvtzs v(d).4s, v(s).4s
        PackedWidenU8x8ToI16x8Reg => 0x2f08_a400_u32,
        PackedWidenHighU8x16ToI16x8Reg => 0x6f08_a400_u32,
        PackedWidenI16x4ToI32x4Reg => 0x0f10_a400_u32,
        PackedWidenLowI16x8ToI32x4Reg => 0x0f10_a400_u32,
        PackedWidenHighI16x8ToI32x4Reg => 0x4f10_a400_u32,
        PackedNarrowI16x8ToU8x8SaturatingReg => 0x2e21_2800_u32,
        PackedAbsF32x4Reg => 0x4ea0_f800_u32, // fabs v(d).4s, v(s).4s
        PackedAbsF64x2Reg => 0x4ee0_f800_u32, // fabs v(d).2d, v(s).2d
        PackedNegF64x2Reg => 0x6ee0_f800_u32, // fneg v(d).2d, v(s).2d
        PackedNarrowI32x4ToI16x4SaturatingReg => 0x0e61_4800_u32,
        PackedNarrowI32x4ToI16x4WrappingReg => 0x0e61_2800_u32, // xtn
    }
    shifts {
        PackedShiftRightArithmeticI16x8Reg => (16, 0x4f10_0400_u32, false),
        PackedShiftRightArithmeticI32x4Reg => (32, 0x4f20_0400_u32, false),
        PackedShiftLeftU32x4Reg => (32, 0x4f20_5400_u32, true),
        PackedShiftRightLogicalU32x4Reg => (32, 0x6f20_0400_u32, false),
        PackedShiftLeftI16x8Reg => (16, 0x4f10_5400_u32, true),
        PackedShiftRightLogicalI16x8Reg => (16, 0x6f10_0400_u32, false),
        PackedShiftLeftU64x2Reg => (64, 0x4f40_5400_u32, true),
        PackedShiftRightLogicalU64x2Reg => (64, 0x6f40_0400_u32, false),
        PackedRoundingShiftRightArithmeticI32x4Reg => (32, 0x4f20_2400_u32, false),
    }
    narrow {
        PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg => (None, 0x2f00_8400_u32), // sqshrun
        PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg => (Some(0x2e21_4800_u32), 0x2f00_9c00_u32), // uqxtn / uqrshrn
        PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg => (Some(0x2e21_2800_u32), 0x2f00_8c00_u32), // sqxtun / sqrshrun
    }
}

fn try_other_op(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Option<Result<Encoded, Error>> {
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    Some(match kind {
        Kind::PackedLoad128 { byte_offset }
        | Kind::PackedLoad64ZeroExtend { byte_offset }
        | Kind::PackedLoad32ZeroExtend { byte_offset }
        | Kind::PackedStore128 { byte_offset }
        | Kind::PackedStore64 { byte_offset }
        | Kind::PackedStore32 { byte_offset } => (|| {
            #[allow(clippy::wildcard_enum_match_arm)]
            let (family, byte_count, is_load) = match kind {
                Kind::PackedLoad128 { .. } => (Fam::PackedLoad128, 16_u16, true),
                Kind::PackedLoad64ZeroExtend { .. } => (Fam::PackedLoad64ZeroExtend, 8_u16, true),
                Kind::PackedLoad32ZeroExtend { .. } => (Fam::PackedLoad32ZeroExtend, 4_u16, true),
                Kind::PackedStore128 { .. } => (Fam::PackedStore128, 16_u16, false),
                Kind::PackedStore64 { .. } => (Fam::PackedStore64, 8_u16, false),
                Kind::PackedStore32 { .. } => (Fam::PackedStore32, 4_u16, false),
                _ => return Err(Error::EncodedFormMismatch),
            };
            check_alt(physical, alternative, family)?;
            let &[base_id, vec_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let base = resolve_gpr(physical, base_id)?;
            let vec = resolve_vec(physical, vec_id)?;
            let word = encode_vector_mem_word(is_load, byte_count, base, vec, byte_offset)?;
            let (reads, writes, mem) =
                mem_load_store_effects(is_load, vec![0], vec![1], byte_count);
            Ok(make_encoded(
                &[word],
                operands,
                reads,
                writes,
                NO_SCRATCH,
                mem,
                Trap::MayArchitecturalFaultV1,
            ))
        })(),
        Kind::PackedStore128Streaming { byte_offset } => (|| {
            // AArch64 has no single-Q `stnp`; emit `mov d(scratch), v(vec).d[1]` followed by
            // `stnp d(vec), d(scratch), [base, #byte_offset]`. `imm7` scales by 8 bytes (`0..=504`).
            if byte_offset % 8 != 0 || byte_offset > 504 {
                return Err(Error::EncodedFormMismatch);
            }
            check_alt(physical, alternative, Fam::PackedStore128Streaming)?;
            let &[base_id, vec_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let base = resolve_gpr(physical, base_id)?;
            let vec = resolve_vec(physical, vec_id)?;
            let scratch = if vec == 31 { 30_u8 } else { 31_u8 };
            let words = [
                0x5e18_0400_u32 | (u32::from(vec) << 5) | u32::from(scratch),
                0x6c00_0000_u32
                    | ((byte_offset / 8) << 15)
                    | (u32::from(scratch) << 10)
                    | (u32::from(base) << 5)
                    | u32::from(vec),
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                Vec::new(),
                ScratchRegisters::vectors(30, 2),
                MemEff::PackedVectorStoreBytesV1 {
                    pointer_operand: 0,
                    byte_count: 16,
                },
                Trap::MayArchitecturalFaultV1,
            ))
        })(),
        Kind::PackedLoad32ZeroExtendIndexed | Kind::PackedStore32Indexed => (|| {
            let is_load = matches!(kind, Kind::PackedLoad32ZeroExtendIndexed);
            let family = if is_load {
                Fam::PackedLoad32ZeroExtendIndexed
            } else {
                Fam::PackedStore32Indexed
            };
            check_alt(physical, alternative, family)?;
            let &[base_id, idx_id, vec_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let base = resolve_gpr(physical, base_id)?;
            let index_register = resolve_gpr(physical, idx_id)?;
            let vec = resolve_vec(physical, vec_id)?;
            let base_op = if is_load {
                0xbc60_7800_u32
            } else {
                0xbc20_7800_u32
            };
            let word = base_op
                | (u32::from(index_register) << 16)
                | (u32::from(base) << 5)
                | u32::from(vec);
            let (reads, writes, mem) = mem_load_store_effects(is_load, vec![0, 1], vec![2], 4);
            Ok(make_encoded(
                &[word],
                operands,
                reads,
                writes,
                NO_SCRATCH,
                mem,
                Trap::MayArchitecturalFaultV1,
            ))
        })(),
        Kind::PackedLoad128Indexed { byte_offset, scale }
        | Kind::PackedLoad64ZeroExtendIndexed { byte_offset, scale }
        | Kind::PackedStore128Indexed { byte_offset, scale }
        | Kind::PackedStore64Indexed { byte_offset, scale } => (|| {
            #[allow(clippy::wildcard_enum_match_arm)]
            let (family, byte_count, opcode, is_load) = match kind {
                Kind::PackedLoad128Indexed { .. } => {
                    (Fam::PackedLoad128Indexed, 16_u8, 0x3ce0_6800_u32, true)
                }
                Kind::PackedStore128Indexed { .. } => {
                    (Fam::PackedStore128Indexed, 16_u8, 0x3ca0_6800_u32, false)
                }
                Kind::PackedLoad64ZeroExtendIndexed { .. } => (
                    Fam::PackedLoad64ZeroExtendIndexed,
                    8_u8,
                    0xfc60_6800_u32,
                    true,
                ),
                Kind::PackedStore64Indexed { .. } => {
                    (Fam::PackedStore64Indexed, 8_u8, 0xfc20_6800_u32, false)
                }
                _ => return Err(Error::EncodedFormMismatch),
            };
            if byte_offset != 0 || (scale != 1 && scale != byte_count) {
                return Err(Error::EncodedFormMismatch);
            }
            check_alt(physical, alternative, family)?;
            let &[base_id, idx_id, vec_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let base = resolve_gpr(physical, base_id)?;
            let index_register = resolve_gpr(physical, idx_id)?;
            let vec = resolve_vec(physical, vec_id)?;
            let word = opcode
                | (u32::from(scale == byte_count) << 12)
                | (u32::from(index_register) << 16)
                | (u32::from(base) << 5)
                | u32::from(vec);
            let (reads, writes, mem) =
                mem_load_store_effects(is_load, vec![0, 1], vec![2], byte_count.into());
            Ok(make_encoded(
                &[word],
                operands,
                reads,
                writes,
                NO_SCRATCH,
                mem,
                Trap::MayArchitecturalFaultV1,
            ))
        })(),
        Kind::PackedLoad128Pair { byte_offset } | Kind::PackedStore128Pair { byte_offset, .. } => {
            (|| {
                if byte_offset % 16 != 0 || byte_offset > 1008 {
                    return Err(Error::EncodedFormMismatch);
                }
                let is_load = matches!(kind, Kind::PackedLoad128Pair { .. });
                let family = if is_load {
                    Fam::PackedLoad128Pair
                } else {
                    Fam::PackedStore128Pair
                };
                check_alt(physical, alternative, family)?;
                let &[base_id, vec1_id, vec2_id] = operands else {
                    return Err(Error::OperandCountMismatch);
                };
                let base = resolve_gpr(physical, base_id)?;
                let vec1 = resolve_vec(physical, vec1_id)?;
                let vec2 = resolve_vec(physical, vec2_id)?;
                if is_load && vec1 == vec2 {
                    return Err(Error::EncodedFormMismatch);
                }
                #[allow(clippy::wildcard_enum_match_arm)]
                let base_op = match kind {
                    Kind::PackedLoad128Pair { .. } => 0xad40_0000_u32,
                    Kind::PackedStore128Pair {
                        streaming: true, ..
                    } => 0xac00_0000_u32,
                    _ => 0xad00_0000_u32,
                };
                let word = base_op
                    | ((byte_offset / 16) << 15)
                    | (u32::from(vec2) << 10)
                    | (u32::from(base) << 5)
                    | u32::from(vec1);
                let (reads, writes, mem) = mem_load_store_effects(is_load, vec![0], vec![1, 2], 32);
                Ok(make_encoded(
                    &[word],
                    operands,
                    reads,
                    writes,
                    NO_SCRATCH,
                    mem,
                    Trap::MayArchitecturalFaultV1,
                ))
            })()
        }
        Kind::PackedMaterializeZero => (|| {
            check_alt(physical, alternative, Fam::PackedMaterializeZero)?;
            let [destination] = resolve_exact_vecs::<1>(physical, operands)?;
            Ok(finish_reg(
                &[0x6f00_e400 | u32::from(destination)],
                operands,
                Vec::new(),
                vec![0],
                NO_SCRATCH,
            ))
        })(),
        Kind::PackedFromGpr64ZeroExtend => (|| {
            check_alt(physical, alternative, Fam::PackedFromGpr64ZeroExtend)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source = resolve_gpr(physical, src_id)?;
            let destination = resolve_vec(physical, dst_id)?;
            Ok(finish_reg(
                &[neon_rr(0x9e67_0000, destination, source)],
                operands,
                vec![0],
                vec![1],
                NO_SCRATCH,
            ))
        })(),
        Kind::PackedBroadcastGpr {
            lane_bytes,
            half_width,
        } => (|| {
            check_alt(physical, alternative, Fam::PackedBroadcastGpr)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source = resolve_gpr(physical, src_id)?;
            let destination = resolve_vec(physical, dst_id)?;
            let opcode = match (lane_bytes, half_width) {
                (1, false) => 0x4e01_0c00,
                (2, false) => 0x4e02_0c00,
                (4, false) => 0x4e04_0c00,
                (8, false) => 0x4e08_0c00,
                (1, true) => 0x0e01_0c00,
                (2, true) => 0x0e02_0c00,
                (4, true) => 0x0e04_0c00,
                _ => return Err(Error::MalformedEncoding),
            };
            Ok(finish_reg(
                &[neon_rr(opcode, destination, source)],
                operands,
                vec![0],
                vec![1],
                NO_SCRATCH,
            ))
        })(),
        Kind::PackedToGpr64 | Kind::PackedHighToGpr64 => (|| {
            let is_high = matches!(kind, Kind::PackedHighToGpr64);
            let family = if is_high {
                Fam::PackedHighToGpr64
            } else {
                Fam::PackedToGpr64
            };
            check_alt(physical, alternative, family)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source = resolve_vec(physical, src_id)?;
            let destination = resolve_gpr(physical, dst_id)?;
            let word = if is_high {
                0x4e18_3c00 | (u32::from(source) << 5) | u32::from(destination)
            } else {
                enc::fmov_to_g(true, destination, source)
            };
            Ok(finish_reg(&[word], operands, vec![0], vec![1], NO_SCRATCH))
        })(),
        Kind::PackedLaneToGpr {
            lane_bytes,
            lane_index,
            sign_extend,
        } => (|| {
            check_alt(physical, alternative, Fam::PackedLaneToGpr)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source = resolve_vec(physical, src_id)?;
            let destination = resolve_gpr(physical, dst_id)?;
            let word = lane_to_gpr_word(lane_bytes, lane_index, sign_extend)
                .ok_or(Error::EncodedFormMismatch)?
                | (u32::from(source) << 5)
                | u32::from(destination);
            Ok(finish_reg(&[word], operands, vec![0], vec![1], NO_SCRATCH))
        })(),
        Kind::CountOnesU64 | Kind::CountOnesU32 => (|| {
            let is_64 = matches!(kind, Kind::CountOnesU64);
            check_alt(
                physical,
                alternative,
                if is_64 {
                    Fam::CountOnesU64
                } else {
                    Fam::CountOnesU32
                },
            )?;
            let [source, destination] = resolve_exact_gprs::<2>(physical, operands)?;
            let fmov_to_v31 = if is_64 {
                0x9e67_0000_u32
            } else {
                0x1e27_0000_u32
            } | (u32::from(source) << 5)
                | 31;
            let words = [
                fmov_to_v31,
                0x0e20_5bff_u32,                          // cnt v31.8b, v31.8b
                0x0e31_bbff_u32,                          // addv b31, v31.8b
                0x0e01_3fe0_u32 | u32::from(destination), // umov wd, v31.b[0]
            ];
            Ok(finish_reg(
                &words,
                operands,
                vec![0],
                vec![1],
                ScratchRegisters::vectors(31, 1),
            ))
        })(),
        Kind::PackedMovemaskU8x16Reg => {
            encode_movemask_reg(
                physical,
                alternative,
                Fam::PackedMovemaskU8x16Reg,
                operands,
                |s, d| {
                    let mut w = enc::WordBuf::<11>::new();
                    w.extend_slice(&[
                        0x4f09_0400 | (s << 5) | 31,       // sshr v31.16b, v(s).16b, #7
                        0xd280_0000 | (0x0201 << 5) | d,   // movz x(d), #0x0201
                        0xf2a0_0000 | (0x0804 << 5) | d,   // movk x(d), #0x0804, lsl #16
                        0xf2c0_0000 | (0x2010 << 5) | d,   // movk x(d), #0x2010, lsl #32
                        0xf2e0_0000 | (0x8040 << 5) | d,   // movk x(d), #0x8040, lsl #48
                        0x4e08_0c00 | (d << 5) | 30,       // dup v30.2d, x(d)
                        neon_rrr(0x4e20_1c00, 31, 31, 30), // and
                        neon_rrr(0x4e20_bc00, 31, 31, 31), // addp
                        neon_rrr(0x4e20_bc00, 31, 31, 31), // addp
                        neon_rrr(0x4e20_bc00, 31, 31, 31), // addp
                        0x0e02_3c00 | (31 << 5) | d,       // umov w(d), v31.h[0]
                    ]);
                    w
                },
            )
        }
        Kind::PackedMovemaskU32x4Reg => {
            encode_movemask_reg(
                physical,
                alternative,
                Fam::PackedMovemaskU32x4Reg,
                operands,
                |s, d| {
                    let mut w = enc::WordBuf::<11>::new();
                    w.extend_slice(&[
                        0x4f21_0400 | (s << 5) | 31,       // sshr v31.4s, v(s).4s, #31
                        0xd280_0000 | (1 << 5) | d,        // movz x(d), #1
                        0xf2c0_0000 | (2 << 5) | d,        // movk x(d), #2, lsl #32
                        0x4e08_1c00 | (d << 5) | 30,       // ins v30.d[0], x(d)
                        0xd280_0000 | (4 << 5) | d,        // movz x(d), #4
                        0xf2c0_0000 | (8 << 5) | d,        // movk x(d), #8, lsl #32
                        0x4e18_1c00 | (d << 5) | 30,       // ins v30.d[1], x(d)
                        neon_rrr(0x4e20_1c00, 31, 31, 30), // and
                        0x4eb1_b800 | (31 << 5) | 31,      // addv s31, v31.4s
                        0x0e04_3c00 | (31 << 5) | d,       // umov w(d), v31.s[0]
                    ]);
                    w
                },
            )
        }
        Kind::PackedMovemaskU64x2Reg => {
            encode_movemask_reg(
                physical,
                alternative,
                Fam::PackedMovemaskU64x2Reg,
                operands,
                |s, d| {
                    let mut w = enc::WordBuf::<11>::new();
                    w.extend_slice(&[
                        0x4f41_0400 | (s << 5) | 31,       // sshr v31.2d, v(s).2d, #63
                        0xd280_0000 | (1 << 5) | d,        // movz x(d), #1
                        0x4e08_1c00 | (d << 5) | 30,       // ins v30.d[0], x(d)
                        0xd280_0000 | (2 << 5) | d,        // movz x(d), #2
                        0x4e18_1c00 | (d << 5) | 30,       // ins v30.d[1], x(d)
                        neon_rrr(0x4e20_1c00, 31, 31, 30), // and
                        neon_rrr(0x4ee0_bc00, 31, 31, 31), // addp v31.2d, v31.2d, v31.2d
                        0x0e04_3c00 | (31 << 5) | d,       // umov w(d), v31.s[0]
                    ]);
                    w
                },
            )
        }
        Kind::Float64ToVector128 | Kind::Vector128ToFloat64 | Kind::CopyFloat64 => (|| {
            #[allow(clippy::wildcard_enum_match_arm)]
            let (family, src_vec, dst_vec) = match kind {
                Kind::Float64ToVector128 => (Fam::Float64ToVector128, false, true),
                Kind::Vector128ToFloat64 => (Fam::Vector128ToFloat64, true, false),
                Kind::CopyFloat64 => (Fam::CopyFloat64, false, false),
                _ => return Err(Error::EncodedFormMismatch),
            };
            check_alt(physical, alternative, family)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source = if src_vec {
                resolve_vec(physical, src_id)?
            } else {
                resolve_float64(physical, src_id)?
            };
            let destination = if dst_vec {
                resolve_vec(physical, dst_id)?
            } else {
                resolve_float64(physical, dst_id)?
            };
            let word = 0x1e60_4000 | (u32::from(source) << 5) | u32::from(destination);
            let words: &[u32] = if destination == source { &[] } else { &[word] };
            Ok(finish_reg(words, operands, vec![0], vec![1], NO_SCRATCH))
        })(),
        Kind::MaterializeScalarFloatImmediate { format, bits } => (|| {
            check_alt(physical, alternative, Fam::MaterializeScalarFloatImmediate)?;
            let &[dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let destination = resolve_float64(physical, dst_id)?;
            let immediate =
                selected_instructions::instructions::aarch64_scalar_float_immediate_encoding(
                    format, bits,
                )
                .ok_or(Error::EncodedFormMismatch)?;
            let word = match immediate {
                selected_instructions::instructions::Aarch64ScalarFloatImmediate::Zero => {
                    0x2f00_e400 | u32::from(destination)
                }
                selected_instructions::instructions::Aarch64ScalarFloatImmediate::FmovImm8(
                    imm8,
                ) => {
                    let base = match format {
                        semantic_vocabulary::IeeeFloatFormat::Binary64 => 0x1e60_1000_u32,
                        semantic_vocabulary::IeeeFloatFormat::Binary32 => 0x1e20_1000_u32,
                    };
                    base | (u32::from(imm8) << 13) | u32::from(destination)
                }
            };
            Ok(finish_reg(&[word], operands, vec![], vec![0], NO_SCRATCH))
        })(),
        Kind::PackedFromGpr64Pair => (|| {
            check_alt(physical, alternative, Fam::PackedFromGpr64Pair)?;
            let &[lo_id, hi_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let low_input = resolve_gpr(physical, lo_id)?;
            let high_input = resolve_gpr(physical, hi_id)?;
            let destination = resolve_vec(physical, dst_id)?;
            Ok(finish_reg(
                &[
                    neon_rr(0x9e67_0000, destination, low_input),
                    neon_rr(0x4e18_1c00, destination, high_input),
                ],
                operands,
                vec![0, 1],
                vec![2],
                NO_SCRATCH,
            ))
        })(),
        Kind::PackedTblU8x16RawReg => (|| {
            check_alt(physical, alternative, Fam::PackedTblU8x16RawReg)?;
            let [table, indices, destination] = resolve_exact_vecs::<3>(physical, operands)?;
            let scratch = [31_u8, 30, 29]
                .into_iter()
                .find(|&candidate| candidate != table && candidate != indices)
                .expect("3 scratches minus at most 2 inputs");
            let words = [
                0x4f04_e5e0 | u32::from(scratch), // movi v(scratch).16b, #0x8f
                neon_rrr(0x4e20_1c00, scratch, indices, scratch),
                neon_rrr(0x4e00_0000, destination, table, scratch),
            ];
            Ok(finish_reg(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                ScratchRegisters::vectors(29, 3),
            ))
        })(),
        Kind::PackedDifferenceReg { op: difference_op } => (|| {
            check_alt(physical, alternative, Fam::PackedDifferenceReg)?;
            let [left, right, destination] = resolve_exact_vecs::<3>(physical, operands)?;
            let words = encode_difference(difference_op, left, right, destination);
            Ok(finish_reg_bytes(
                words.into_bytes(),
                operands,
                vec![0, 1],
                vec![2],
                NO_SCRATCH,
            ))
        })(),
        Kind::PackedTableLookup2U8x16Reg => (|| {
            check_alt(physical, alternative, Fam::PackedTableLookup2U8x16Reg)?;
            let [t0, t1, index_register, destination] =
                resolve_exact_vecs::<4>(physical, operands)?;
            let mut words = enc::WordBuf::<8>::new();
            if t1 == (t0 + 1) % 32 {
                words.push(neon_rrr(0x4e00_2000, destination, t0, index_register));
            } else {
                let mut current = [t0, t1, index_register];
                let target_registers = [
                    29_u8,
                    30,
                    if index_register == 29 || index_register == 30 {
                        28
                    } else {
                        index_register
                    },
                ];
                emit_parallel_vec_moves(&mut words, &mut current, &target_registers, 28)?;
                words.push(neon_rrr(0x4e00_2000, destination, 29, current[2]));
            }
            Ok(finish_reg_bytes(
                words.into_bytes(),
                operands,
                vec![0, 1, 2],
                vec![3],
                ScratchRegisters::vectors(28, 4),
            ))
        })(),
        Kind::PackedConvertF16x8ToF32x8Reg => (|| {
            check_alt(physical, alternative, Fam::PackedConvertF16x8ToF32x8Reg)?;
            let [source, low, high] = resolve_exact_vecs::<3>(physical, operands)?;
            if low == high {
                return Err(Error::EncodedFormMismatch);
            }
            let widen_low = neon_rr(0x0e21_7800, low, source);
            let widen_high = neon_rr(0x4e21_7800, high, source);
            let (first, second) = if low == source {
                (widen_high, widen_low)
            } else {
                (widen_low, widen_high)
            };
            let words = [
                0xd53b_4409, // mrs x9, fpcr
                0xb400_00c9, // cbz x9, +24
                0xd51b_441f, // msr fpcr, xzr
                first,
                second,
                0xd51b_4409, // msr fpcr, x9
                0x1400_0003, // b +12
                first,
                second,
            ];
            Ok(finish_reg(
                &words,
                operands,
                vec![0],
                vec![1, 2],
                ScratchRegisters::X9,
            ))
        })(),
        Kind::PackedConvertF16x4ToF32x4Reg | Kind::PackedConvertF32x4ToF16x4Reg => (|| {
            let widen = kind == Kind::PackedConvertF16x4ToF32x4Reg;
            check_alt(
                physical,
                alternative,
                if widen {
                    Fam::PackedConvertF16x4ToF32x4Reg
                } else {
                    Fam::PackedConvertF32x4ToF16x4Reg
                },
            )?;
            let [source, destination] = resolve_exact_vecs::<2>(physical, operands)?;
            let conversion = if widen { 0x0e21_7800 } else { 0x0e21_6800 };
            let words = [
                0xd53b_4409, // mrs x9, fpcr
                0xd51b_441f, // msr fpcr, xzr
                neon_rr(conversion, destination, source),
                0xd51b_4409, // msr fpcr, x9
            ];
            Ok(finish_reg(
                &words,
                operands,
                vec![0],
                vec![1],
                ScratchRegisters::X9,
            ))
        })(),
        Kind::PackedUsdotAddU8I8x16ToI32x4Reg => (|| {
            check_alt(physical, alternative, Fam::PackedUsdotAddU8I8x16ToI32x4Reg)?;
            let [first, second, accumulator, destination] =
                resolve_exact_vecs::<4>(physical, operands)?;
            let mut free =
                (26..=31).filter(|candidate| ![first, second, accumulator].contains(candidate));
            let scratch = std::array::from_fn(|_| free.next().expect("three scratch registers"));
            let words = super::mixed_dot_words(first, second, accumulator, destination, scratch);
            Ok(finish_reg(
                &words,
                operands,
                vec![0, 1, 2],
                vec![3],
                ScratchRegisters::vectors(26, 6),
            ))
        })(),
        Kind::PackedUdotAddU8x16ToU32x4Reg | Kind::PackedSdotAddI8x16ToI32x4Reg => (|| {
            let signed = kind == Kind::PackedSdotAddI8x16ToI32x4Reg;
            let fam = if signed {
                Fam::PackedSdotAddI8x16ToI32x4Reg
            } else {
                Fam::PackedUdotAddU8x16ToU32x4Reg
            };
            if physical.identity() != crate::canonical_aarch64_physical_register_model_identity()
                || alternative.family != fam
                || alternative.variant > 1
            {
                return Err(Error::EncodedFormMismatch);
            }
            let [first, second, third, destination] = resolve_exact_vecs::<4>(physical, operands)?;
            if alternative.variant == 0 {
                let acc_op = if signed {
                    0x4e80_9400_u32
                } else {
                    0x6e80_9400_u32
                };
                let words = emit_ternary_acc(acc_op, first, second, third, destination);
                Ok(finish_reg_bytes(
                    words.into_bytes(),
                    operands,
                    vec![0, 1, 2],
                    vec![3],
                    ScratchRegisters::vectors(28, 4),
                ))
            } else {
                let mut free = (27_u8..=31).filter(|&candidate| {
                    candidate != first && candidate != second && candidate != third
                });
                let t0 = free
                    .next()
                    .expect("five scratch candidates minus at most three inputs");
                let t1 = free
                    .next()
                    .expect("five scratch candidates minus at most three inputs");
                let (mull_lo, mull_hi, addlp) = if signed {
                    (0x0e20_c000_u32, 0x4e20_c000_u32, 0x4e60_2800_u32)
                } else {
                    (0x2e20_c000_u32, 0x6e20_c000_u32, 0x6e60_2800_u32)
                };
                let words = [
                    neon_rrr(mull_lo, t0, first, second),
                    neon_rrr(mull_hi, t1, first, second),
                    neon_rr(addlp, t0, t0),
                    neon_rr(addlp, t1, t1),
                    neon_rrr(0x4ea0_bc00, t0, t0, t1),
                    neon_rrr(0x4ea0_8400, destination, third, t0),
                ];
                Ok(finish_reg(
                    &words,
                    operands,
                    vec![0, 1, 2],
                    vec![3],
                    ScratchRegisters::vectors(27, 5),
                ))
            }
        })(),
        Kind::PackedBitSelectF32x4Reg | Kind::PackedBitSelectI16x8Reg => (|| {
            let fam = if matches!(kind, Kind::PackedBitSelectF32x4Reg) {
                Fam::PackedBitSelectF32x4Reg
            } else {
                Fam::PackedBitSelectI16x8Reg
            };
            check_alt(physical, alternative, fam)?;
            let [mask, when_true, when_false, destination] =
                resolve_exact_vecs::<4>(physical, operands)?;
            let mut words = enc::WordBuf::<2>::new();
            if destination == mask {
                words.push(neon_rrr(0x6e60_1c00, destination, when_true, when_false)); // bsl
            } else if destination == when_false {
                words.push(neon_rrr(0x6ea0_1c00, destination, when_true, mask)); // bit
            } else if destination == when_true {
                words.push(neon_rrr(0x6ee0_1c00, destination, when_false, mask)); // bif
            } else {
                words.push(neon_rrr(0x4ea0_1c00, destination, mask, mask));
                words.push(neon_rrr(0x6e60_1c00, destination, when_true, when_false));
            }
            Ok(finish_reg_bytes(
                words.into_bytes(),
                operands,
                vec![0, 1, 2],
                vec![3],
                NO_SCRATCH,
            ))
        })(),
        Kind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { count } => {
            encode_pair_narrow_form(
                physical,
                alternative,
                Fam::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg,
                operands,
                Some((count, 32, 16)),
                0x0f00_9c00,
                0x4f00_9c00,
            )
        }
        Kind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { count } => {
            encode_pair_narrow_form(
                physical,
                alternative,
                Fam::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg,
                operands,
                Some((count, 16, 8)),
                0x2f00_8400,
                0x6f00_8400,
            )
        }
        Kind::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg { count } => {
            encode_pair_narrow_form(
                physical,
                alternative,
                Fam::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg,
                operands,
                Some((count, 16, 8)),
                0x2f00_8c00,
                0x6f00_8c00,
            )
        }
        Kind::PackedPackI32x4PairToI16x8SaturatingReg => encode_pair_narrow_form(
            physical,
            alternative,
            Fam::PackedPackI32x4PairToI16x8SaturatingReg,
            operands,
            None,
            0x0e61_4800,
            0x4e61_4800,
        ),
        Kind::PackedNarrowPairI16x8ToU8x16SaturatingReg => encode_pair_narrow_form(
            physical,
            alternative,
            Fam::PackedNarrowPairI16x8ToU8x16SaturatingReg,
            operands,
            None,
            0x2e21_2800,
            0x6e21_2800,
        ),
        Kind::PackedMulHighI16x8 | Kind::PackedMulHighU16x8 | Kind::PackedMulAddWordsToI32x4 => {
            (|| {
                #[allow(clippy::wildcard_enum_match_arm)]
                let (fam, lo_op, hi_op, combine_op) = match kind {
                    Kind::PackedMulHighI16x8 => (
                        Fam::PackedMulHighI16x8,
                        0x0e60_c000,
                        0x4e60_c000,
                        0x4e40_5800,
                    ),
                    Kind::PackedMulHighU16x8 => (
                        Fam::PackedMulHighU16x8,
                        0x2e60_c000,
                        0x6e60_c000,
                        0x4e40_5800,
                    ),
                    Kind::PackedMulAddWordsToI32x4 => (
                        Fam::PackedMulAddWordsToI32x4,
                        0x0e60_c000,
                        0x4e60_c000,
                        0x4ea0_bc00,
                    ),
                    _ => return Err(Error::EncodedFormMismatch),
                };
                check_alt(physical, alternative, fam)?;
                let [left, right, destination] = resolve_exact_gprs::<3>(physical, operands)?;
                let words = [
                    LDR_Q0 | (u32::from(left) << 5),
                    (LDR_Q0 | 1) | (u32::from(right) << 5),
                    neon_rrr(lo_op, 2, 0, 1),
                    neon_rrr(hi_op, 3, 0, 1),
                    neon_rrr(combine_op, 0, 2, 3),
                    STR_Q0 | (u32::from(destination) << 5),
                ];
                Ok(make_encoded(
                    &words,
                    operands,
                    vec![0, 1, 2],
                    vec![],
                    ScratchRegisters::vectors(0, 4),
                    BINARY_MEM,
                    Trap::MayArchitecturalFaultV1,
                ))
            })()
        }
        Kind::PackedMulHighI16x8Reg
        | Kind::PackedMulHighU16x8Reg
        | Kind::PackedMulAddWordsToI32x4Reg => (|| {
            #[allow(clippy::wildcard_enum_match_arm)]
            let (fam, lo_op, hi_op, combine_op) = match kind {
                Kind::PackedMulHighI16x8Reg => (
                    Fam::PackedMulHighI16x8Reg,
                    0x0e60_c000,
                    0x4e60_c000,
                    0x4e40_5800,
                ),
                Kind::PackedMulHighU16x8Reg => (
                    Fam::PackedMulHighU16x8Reg,
                    0x2e60_c000,
                    0x6e60_c000,
                    0x4e40_5800,
                ),
                Kind::PackedMulAddWordsToI32x4Reg => (
                    Fam::PackedMulAddWordsToI32x4Reg,
                    0x0e60_c000,
                    0x4e60_c000,
                    0x4ea0_bc00,
                ),
                _ => return Err(Error::EncodedFormMismatch),
            };
            check_alt(physical, alternative, fam)?;
            let [left, right, destination] = resolve_exact_vecs::<3>(physical, operands)?;
            let mut scratches = [28u8, 29, 30, 31]
                .into_iter()
                .filter(|&reg| reg != left && reg != right);
            let t1 = scratches
                .next()
                .expect("4 scratches minus at most 2 inputs");
            let t2 = scratches
                .next()
                .expect("4 scratches minus at most 2 inputs");
            let words = [
                neon_rrr(lo_op, t1, left, right),
                neon_rrr(hi_op, t2, left, right),
                neon_rrr(combine_op, destination, t1, t2),
            ];
            Ok(finish_reg(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                ScratchRegisters::vectors(28, 4),
            ))
        })(),
        Kind::PackedMulAddBytesU8I8SatToI16x8 => (|| {
            check_alt(physical, alternative, Fam::PackedMulAddBytesU8I8SatToI16x8)?;
            let [left, right, destination] = resolve_exact_gprs::<3>(physical, operands)?;
            let words = [
                LDR_Q0 | (u32::from(left) << 5),
                (LDR_Q0 | 1) | (u32::from(right) << 5),
                neon_rr(0x2f08_a400, 2, 0),
                neon_rr(0x0f08_a400, 3, 1),
                neon_rrr(0x4e60_9c00, 2, 2, 3),
                neon_rr(0x6f08_a400, 3, 0),
                neon_rr(0x4f08_a400, 0, 1),
                neon_rrr(0x4e60_9c00, 3, 3, 0),
                neon_rrr(0x4e40_1800, 0, 2, 3),
                neon_rrr(0x4e40_5800, 1, 2, 3),
                neon_rrr(0x4e60_0c00, 0, 0, 1),
                STR_Q0 | (u32::from(destination) << 5),
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2],
                vec![],
                ScratchRegisters::vectors(0, 4),
                BINARY_MEM,
                Trap::MayArchitecturalFaultV1,
            ))
        })(),
        Kind::PackedMulAddBytesU8I8SatToI16x8Reg => (|| {
            check_alt(
                physical,
                alternative,
                Fam::PackedMulAddBytesU8I8SatToI16x8Reg,
            )?;
            let [left, right, destination] = resolve_exact_vecs::<3>(physical, operands)?;
            let mut scratches = [28u8, 29, 30, 31]
                .into_iter()
                .filter(|&reg| reg != left && reg != right);
            let t1 = scratches
                .next()
                .expect("4 scratches minus at most 2 inputs");
            let t2 = scratches
                .next()
                .expect("4 scratches minus at most 2 inputs");
            // When both l and r occupy distinct scratch regs in q28..q31, l is last read by `uxtl2`.
            let t3 = scratches.next().unwrap_or(left);
            let words = [
                neon_rr(0x2f08_a400, t1, left),
                neon_rr(0x0f08_a400, t2, right),
                neon_rrr(0x4e60_9c00, t1, t1, t2),
                neon_rr(0x6f08_a400, t2, left),
                neon_rr(0x4f08_a400, t3, right),
                neon_rrr(0x4e60_9c00, t2, t2, t3),
                neon_rrr(0x4e40_1800, t3, t1, t2),
                neon_rrr(0x4e40_5800, t2, t1, t2),
                neon_rrr(0x4e60_0c00, destination, t3, t2),
            ];
            Ok(finish_reg(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                ScratchRegisters::vectors(28, 4),
            ))
        })(),
        Kind::PackedUdotU8x16ToU32x4Reg => (|| {
            check_alt(physical, alternative, Fam::PackedUdotU8x16ToU32x4Reg)?;
            let [left, right, destination] = resolve_exact_vecs::<3>(physical, operands)?;
            let words = [
                0x4f00_0400 | u32::from(destination),
                neon_rrr(0x6e80_9400, destination, left, right),
            ];
            Ok(finish_reg(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                NO_SCRATCH,
            ))
        })(),
        Kind::PackedClmulStepU64x2Reg => (|| {
            check_alt(physical, alternative, Fam::PackedClmulStepU64x2Reg)?;
            let [left_register, right_register, destination_register] =
                resolve_exact_vecs::<3>(physical, operands)?;
            let scratch_register = pick_clmul_scratch_register(
                left_register,
                &[left_register, right_register, destination_register],
            )?;
            let words = [
                neon_rrr(0x0ee0_e000, scratch_register, left_register, right_register),
                neon_rrr(
                    0x4ee0_e000,
                    destination_register,
                    left_register,
                    right_register,
                ),
                neon_rrr(
                    0x6e20_1c00,
                    destination_register,
                    destination_register,
                    scratch_register,
                ),
            ];
            Ok(finish_reg(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                ScratchRegisters::vectors(16, 8),
            ))
        })(),
        Kind::PackedClmulXorU64x2Reg => (|| {
            check_alt(physical, alternative, Fam::PackedClmulXorU64x2Reg)?;
            let [
                left_register,
                right_register,
                xor_register,
                destination_register,
            ] = resolve_exact_vecs::<4>(physical, operands)?;
            let low_product_register = pick_clmul_scratch_register(
                left_register,
                &[
                    left_register,
                    right_register,
                    xor_register,
                    destination_register,
                ],
            )?;
            let high_product_register = if destination_register == xor_register {
                pick_clmul_scratch_register(
                    low_product_register.wrapping_add(1),
                    &[
                        left_register,
                        right_register,
                        xor_register,
                        low_product_register,
                    ],
                )?
            } else {
                destination_register
            };
            let eor3_word = 0xce00_0000
                | (u32::from(low_product_register & 31) << 16)
                | (u32::from(xor_register & 31) << 10)
                | (u32::from(high_product_register & 31) << 5)
                | u32::from(destination_register & 31);
            let words = [
                neon_rrr(
                    0x0ee0_e000,
                    low_product_register,
                    left_register,
                    right_register,
                ),
                neon_rrr(
                    0x4ee0_e000,
                    high_product_register,
                    left_register,
                    right_register,
                ),
                eor3_word,
            ];
            Ok(finish_reg(
                &words,
                operands,
                vec![0, 1, 2],
                vec![3],
                ScratchRegisters::vectors(16, 8),
            ))
        })(),
        Kind::PackedShuffleI16x8Reg { lanes } => (|| {
            let pattern = Fast::from_lanes(lanes).ok_or(Error::EncodedFormMismatch)?;
            check_alt(physical, alternative, Fam::PackedShuffleI16x8Reg)?;
            let [left, right, destination] = resolve_exact_vecs::<3>(physical, operands)?;
            let mut words = enc::WordBuf::<4>::new();
            append_fast_shuffle(&mut words, pattern, destination, left, right);
            Ok(finish_reg_bytes(
                words.into_bytes(),
                operands,
                vec![0, 1],
                vec![2],
                NO_SCRATCH,
            ))
        })(),
        Kind::PackedShiftLeftBytesU8x16Reg { count }
        | Kind::PackedShiftRightBytesU8x16Reg { count } => (|| {
            if count >= 16 {
                return Err(Error::EncodedFormMismatch);
            }
            let is_left = matches!(kind, Kind::PackedShiftLeftBytesU8x16Reg { .. });
            check_alt(
                physical,
                alternative,
                if is_left {
                    Fam::PackedShiftLeftBytesU8x16Reg
                } else {
                    Fam::PackedShiftRightBytesU8x16Reg
                },
            )?;
            let [source, destination] = resolve_exact_vecs::<2>(physical, operands)?;
            let zero = if source == 31 { 30_u32 } else { 31_u32 };
            let (vn, vm, imm4) = if is_left && count > 0 {
                (zero, u32::from(source), u32::from(16 - count))
            } else {
                (u32::from(source), zero, u32::from(count))
            };
            let words = [
                0x6f00_e400 | zero, // movi v(zero).2d, #0
                0x6e00_0000 | (vm << 16) | (imm4 << 11) | (vn << 5) | u32::from(destination),
            ];
            Ok(finish_reg(
                &words,
                operands,
                vec![0],
                vec![1],
                ScratchRegisters::vectors(30, 2),
            ))
        })(),
        Kind::PackedShuffleU32x4Reg { control } => (|| {
            check_alt(physical, alternative, Fam::PackedShuffleU32x4Reg)?;
            let [source, destination] = resolve_exact_vecs::<2>(physical, operands)?;
            if destination == source {
                return Err(Error::EncodedFormMismatch);
            }
            let mut words = enc::WordBuf::<4>::new();
            append_shuffle_u32x4(&mut words, destination, source, control);
            Ok(finish_reg_bytes(
                words.into_bytes(),
                operands,
                vec![0],
                vec![1],
                NO_SCRATCH,
            ))
        })(),
        Kind::PackedWidenDupU8x4ToI16x8Reg => (|| {
            check_alt(physical, alternative, Fam::PackedWidenDupU8x4ToI16x8Reg)?;
            let [source, destination] = resolve_exact_vecs::<2>(physical, operands)?;
            let words = [
                neon_rrr(0x0e00_3800, destination, source, source),
                neon_rr(0x2f08_a400, destination, destination),
            ];
            Ok(finish_reg(&words, operands, vec![0], vec![1], NO_SCRATCH))
        })(),
        Kind::PackedReduceIntReg { op: reduce_op } => (|| {
            use selected_instructions::PackedIntReduceOp as R;
            check_alt(physical, alternative, Fam::PackedReduceIntReg)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source = resolve_vec(physical, src_id)?;
            let destination = resolve_gpr(physical, dst_id)?;
            let (reduce_base, extract_base) = match reduce_op {
                R::AddU8x16 => (0x4e31_b800_u32, 0x0e01_3c00_u32),
                R::MinU8x16 => (0x6e31_a800_u32, 0x0e01_3c00_u32),
                R::MaxU8x16 => (0x6e30_a800_u32, 0x0e01_3c00_u32),
                R::AddI16x8 => (0x4e71_b800_u32, 0x0e02_3c00_u32),
                R::MinI16x8 => (0x4e71_a800_u32, 0x0e02_3c00_u32),
                R::MaxI16x8 => (0x4e70_a800_u32, 0x0e02_3c00_u32),
                R::MinU16x8 => (0x6e71_a800_u32, 0x0e02_3c00_u32),
                R::MaxU16x8 => (0x6e70_a800_u32, 0x0e02_3c00_u32),
                R::WidenAddU16x8 => (0x6e70_3800_u32, 0x1e26_0000_u32),
                R::SseAddI32x4 => return Err(Error::EncodedFormMismatch),
                R::AddI32x4 => (0x4eb1_b800_u32, 0x1e26_0000_u32),
                R::MinI32x4 => (0x4eb1_a800_u32, 0x1e26_0000_u32),
                R::MaxI32x4 => (0x4eb0_a800_u32, 0x1e26_0000_u32),
                R::MinU32x4 => (0x6eb1_a800_u32, 0x1e26_0000_u32),
                R::MaxU32x4 => (0x6eb0_a800_u32, 0x1e26_0000_u32),
            };
            let words = [
                neon_rr(reduce_base, 31, source),
                neon_rr(extract_base, destination, 31),
            ];
            Ok(finish_reg(
                &words,
                operands,
                vec![0],
                vec![1],
                ScratchRegisters::vectors(31, 1),
            ))
        })(),
        Kind::PackedReduceFloatReg { op: reduce_op } => (|| {
            use selected_instructions::PackedFloatReduceOp as R;
            check_alt(physical, alternative, Fam::PackedReduceFloatReg)?;
            let [source, destination] = resolve_exact_vecs::<2>(physical, operands)?;
            let mut words = enc::WordBuf::<2>::new();
            match reduce_op {
                R::SumF32x4 => {
                    words.push(neon_rrr(0x6e20_d400, destination, source, source));
                    words.push(neon_rr(0x7e30_d800, destination, destination));
                }
                R::MinF32x4 => words.push(neon_rr(0x6eb0_c800, destination, source)),
                R::MaxF32x4 => words.push(neon_rr(0x6e30_c800, destination, source)),
                R::SumF64x2 => words.push(neon_rr(0x7e70_d800, destination, source)),
                R::MinF64x2 => words.push(neon_rr(0x7ef0_c800, destination, source)),
                R::MaxF64x2 => words.push(neon_rr(0x7e70_c800, destination, source)),
            }
            Ok(finish_reg_bytes(
                words.into_bytes(),
                operands,
                vec![0],
                vec![1],
                NO_SCRATCH,
            ))
        })(),
        Kind::PackedCopy128Reg => (|| {
            check_alt(physical, alternative, Fam::PackedCopy128Reg)?;
            let [source, destination] = resolve_exact_vecs::<2>(physical, operands)?;
            let word = neon_rrr(0x4ea0_1c00, destination, source, source);
            let words: &[u32] = if destination == source { &[] } else { &[word] };
            Ok(finish_reg(words, operands, vec![0], vec![1], NO_SCRATCH))
        })(),
        Kind::PackedConcatU8x8Reg => (|| {
            check_alt(physical, alternative, Fam::PackedConcatU8x8Reg)?;
            let [low_input, high_input, destination] = resolve_exact_vecs::<3>(physical, operands)?;
            if destination == low_input || destination == high_input {
                return Err(Error::EncodedFormMismatch);
            }
            let words = [
                neon_rrr(0x4ea0_1c00, destination, low_input, low_input),
                0x6e18_0400 | (u32::from(high_input) << 5) | u32::from(destination),
            ];
            Ok(finish_reg(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                NO_SCRATCH,
            ))
        })(),
        Kind::PackedShuffleGeneralI16x8Reg { lanes } => (|| {
            if lanes.iter().any(|&lane| lane >= 16) {
                return Err(Error::EncodedFormMismatch);
            }
            check_alt(physical, alternative, Fam::PackedShuffleGeneralI16x8Reg)?;
            let [in0, in1, destination] = resolve_exact_vecs::<3>(physical, operands)?;
            if destination == in0 || destination == in1 {
                return Err(Error::EncodedFormMismatch);
            }
            let mut words = [0u32; 8];
            for (dst_lane, &src_lane) in lanes.iter().enumerate() {
                let source_register = u32::from(if src_lane >= 8 { in1 } else { in0 });
                let source_index = u32::from(src_lane & 7);
                words[dst_lane] = 0x6e02_0400
                    | ((dst_lane as u32) << 18)
                    | (source_index << 12)
                    | (source_register << 5)
                    | u32::from(destination);
            }
            Ok(finish_reg(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                NO_SCRATCH,
            ))
        })(),
        Kind::PackedDeinterleave3U8x16MemToRegs | Kind::PackedDeinterleave4U8x16MemToRegs => {
            (|| {
                let (fam, opcode, count, byte_count) =
                    if matches!(kind, Kind::PackedDeinterleave3U8x16MemToRegs) {
                        (
                            Fam::PackedDeinterleave3U8x16MemToRegs,
                            0x4c40_4000_u32,
                            3_usize,
                            48_u16,
                        )
                    } else {
                        (
                            Fam::PackedDeinterleave4U8x16MemToRegs,
                            0x4c40_0000_u32,
                            4_usize,
                            64_u16,
                        )
                    };
                check_alt(physical, alternative, fam)?;
                if operands.len() != 1 + count {
                    return Err(Error::OperandCountMismatch);
                }
                let base = resolve_gpr(physical, operands[0])?;
                let mut outs_buf = [0u8; 4];
                for (slot_index, &op_id) in operands[1..].iter().enumerate() {
                    let register = resolve_vec(physical, op_id)?;
                    if register >= 28 || outs_buf[..slot_index].contains(&register) {
                        return Err(Error::EncodedFormMismatch);
                    }
                    outs_buf[slot_index] = register;
                }
                let outs = &outs_buf[..count];
                let consecutive = outs
                    .iter()
                    .enumerate()
                    .all(|(i, &r)| r == (outs[0] + i as u8) % 32);
                let mut words = enc::WordBuf::<8>::new();
                if consecutive {
                    words.push(opcode | (u32::from(base) << 5) | u32::from(outs[0]));
                } else {
                    words.push(opcode | (u32::from(base) << 5) | 28);
                    for (i, &out) in outs.iter().enumerate() {
                        let scratch = 28 + i as u8;
                        words.push(neon_rrr(0x4ea0_1c00, out, scratch, scratch));
                    }
                }
                Ok(make_encoded_bytes(
                    words.into_bytes(),
                    operands,
                    vec![0],
                    (1..=count as u16).collect(),
                    ScratchRegisters::vectors(28, count as u8),
                    MemEff::PackedVectorLoadBytesV1 {
                        pointer_operand: 0,
                        byte_count,
                    },
                    Trap::MayArchitecturalFaultV1,
                ))
            })()
        }
        Kind::PackedInterleave3U8x16RegsToMem
        | Kind::PackedInterleave4U8x16RegsToMem
        | Kind::PackedInterleave4U8x8RegsToMem => (|| {
            #[allow(clippy::wildcard_enum_match_arm)]
            let (fam, opcode, count, byte_count) = match kind {
                Kind::PackedInterleave3U8x16RegsToMem => (
                    Fam::PackedInterleave3U8x16RegsToMem,
                    0x4c00_4000_u32,
                    3_usize,
                    48_u16,
                ),
                Kind::PackedInterleave4U8x16RegsToMem => (
                    Fam::PackedInterleave4U8x16RegsToMem,
                    0x4c00_0000_u32,
                    4_usize,
                    64_u16,
                ),
                Kind::PackedInterleave4U8x8RegsToMem => (
                    Fam::PackedInterleave4U8x8RegsToMem,
                    0x0c00_0000_u32,
                    4_usize,
                    32_u16,
                ),
                _ => return Err(Error::EncodedFormMismatch),
            };
            check_alt(physical, alternative, fam)?;
            if operands.len() != 1 + count {
                return Err(Error::OperandCountMismatch);
            }
            let base = resolve_gpr(physical, operands[0])?;
            let mut cur_buf = [0u8; 4];
            for (slot_index, &op_id) in operands[1..].iter().enumerate() {
                cur_buf[slot_index] = resolve_vec(physical, op_id)?;
            }
            let current = &mut cur_buf[..count];
            let consecutive = current
                .iter()
                .enumerate()
                .all(|(i, &r)| r == (current[0] + i as u8) % 32);
            let mut words = enc::WordBuf::<12>::new();
            if consecutive {
                words.push(opcode | (u32::from(base) << 5) | u32::from(current[0]));
            } else {
                let destination_buffer = [28_u8, 29, 30, 31];
                emit_parallel_vec_moves(&mut words, current, &destination_buffer[..count], 27)?;
                words.push(opcode | (u32::from(base) << 5) | 28);
            }
            Ok(make_encoded_bytes(
                words.into_bytes(),
                operands,
                (0..=count as u16).collect(),
                Vec::new(),
                ScratchRegisters::vectors(27, 5),
                MemEff::PackedVectorStoreBytesV1 {
                    pointer_operand: 0,
                    byte_count,
                },
                Trap::MayArchitecturalFaultV1,
            ))
        })(),
        _ => return None,
    })
}

fn pick_clmul_scratch_register(preferred_seed: u8, forbidden: &[u8]) -> Result<u8, Error> {
    let base_offset = preferred_seed & 7;
    for step in 0..8_u8 {
        let candidate = 16 + ((base_offset + step) & 7);
        if !forbidden.contains(&candidate) {
            return Ok(candidate);
        }
    }
    Err(Error::EncodedFormMismatch)
}

/// Returns the `umov` / `smov` opcode word, without register fields, that copies
/// lane `lane_index` of a `lane_bytes`-wide 128-bit vector arrangement into a GPR.
///
/// `umov wD, vN.{b,h,s}[k]` zero-extends into the full 64-bit register,
/// `umov xD, vN.d[k]` copies a doubleword, and `smov xD, vN.{b,h,s}[k]`
/// sign-extends to 64 bits. There is no sign-extending doubleword form, and the
/// lane must lie inside the 16-byte register; both cases refuse.
pub(crate) const fn lane_to_gpr_word(
    lane_bytes: u8,
    lane_index: u8,
    sign_extend: bool,
) -> Option<u32> {
    // imm5 places a one-hot size marker below the lane index:
    // xxxx1 = byte, xxx10 = halfword, xx100 = word, x1000 = doubleword.
    let (size_marker, index_shift) = match lane_bytes {
        1 => (0b0_0001_u32, 1_u32),
        2 => (0b0_0010, 2),
        4 => (0b0_0100, 3),
        8 => (0b0_1000, 4),
        _ => return None,
    };
    if (lane_index as u32) * (lane_bytes as u32) >= 16 || (sign_extend && lane_bytes == 8) {
        return None;
    }
    let imm5 = size_marker | ((lane_index as u32) << index_shift);
    // UMOV: 0 Q 0 01110000 imm5 0 0111 1 Rn Rd; SMOV: ... 0 0101 1 Rn Rd.
    // Q selects the 64-bit destination: required for `umov x` (doubleword lane)
    // and for every 64-bit sign extension.
    let base = if sign_extend {
        0x4e00_2c00_u32
    } else if lane_bytes == 8 {
        0x4e00_3c00
    } else {
        0x0e00_3c00
    };
    Some(base | (imm5 << 16))
}
