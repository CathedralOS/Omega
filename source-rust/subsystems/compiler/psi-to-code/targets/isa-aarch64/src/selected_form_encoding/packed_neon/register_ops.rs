// Encodes register-resident AArch64 NEON vector ops, indexed/pair vector
// loads/stores, F16/F32 conversions, reductions, and structure transfers.
use super::{
    Encoded, Error, Fam, Fast, Kind, MachineAlternativeKey, MemEff, RegisterViewId,
    ScratchRegisters, Trap, ValidatedPhysicalRegisterModel, append_fast_shuffle,
    append_shuffle_u32x4, check_alt, enc, encode_vector_mem_word, make_encoded, make_encoded_bytes,
    neon_rr, neon_rrr, resolve_exact_gprs, resolve_float64, resolve_gpr, resolve_vec,
};
use register_model::RegisterUnitId;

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
    make_lo: impl Fn(u8, u8) -> u32,
    make_hi: impl Fn(u8, u8) -> u32,
) -> enc::WordBuf<3> {
    let mut words = enc::WordBuf::<3>::new();
    if destination != right {
        words.push(make_lo(destination, left));
        words.push(make_hi(destination, right));
    } else if left == right {
        // Both halves narrow the same input register: narrow once into low 64 bits
        // and duplicate lane 0 into lane 1 (`dup vd.2d, vd.d[0]`).
        words.push(make_lo(destination, left));
        words.push(0x4e08_0400 | (u32::from(destination) << 5) | u32::from(destination));
    } else if left != 31 && right != 31 {
        words.push(neon_rrr(0x4ea0_1c00, 31, right, right)); // mov.16b v31, vr
        words.push(make_lo(destination, left));
        words.push(make_hi(destination, 31));
    } else if left == 31 {
        // `l` occupies `v31` while `r == d != 31`: assemble result in `v31` without clobbering `r`.
        words.push(make_lo(31, 31));
        words.push(make_hi(31, right));
        words.push(neon_rrr(0x4ea0_1c00, destination, 31, 31)); // mov.16b vd, v31
    } else if left != 30 {
        // `r == d == 31` and `l != 30`: save `r` into `v30`.
        words.push(neon_rrr(0x4ea0_1c00, 30, right, right)); // mov.16b v30, v31
        words.push(make_lo(destination, left));
        words.push(make_hi(destination, 30));
    } else {
        // `l == 30` and `r == d == 31`: assemble result in `v30` then move to `v31`.
        words.push(make_lo(30, 30));
        words.push(make_hi(30, right));
        words.push(neon_rrr(0x4ea0_1c00, destination, 30, 30)); // mov.16b v31, v30
    }
    words
}

fn encode_difference(
    operation: selected_instructions::PackedDifferenceOp,
    left: u8,
    right: u8,
    destination: u8,
) -> enc::WordBuf<2> {
    use selected_instructions::PackedDifferenceOp;
    let mut words = enc::WordBuf::<2>::new();
    let mut accumulate_pairs = |accumulate, pair_sum, add| {
        // UADALP and SADALP read the old destination. With a separate
        // accumulator the pair sum may overwrite the source before the add.
        if destination == right {
            words.push(neon_rr(accumulate, destination, left));
        } else {
            words.push(neon_rr(pair_sum, destination, left));
            words.push(neon_rrr(add, destination, destination, right));
        }
    };
    match operation {
        PackedDifferenceOp::AbsDiffU8x16 => {
            words.push(neon_rrr(0x6e20_7400, destination, left, right))
        }
        PackedDifferenceOp::AbsDiffU16x8 => {
            words.push(neon_rrr(0x6e60_7400, destination, left, right))
        }
        PackedDifferenceOp::AbsDiffI32x4 => {
            words.push(neon_rrr(0x4ea0_7400, destination, left, right))
        }
        PackedDifferenceOp::AbsDiffU32x4 => {
            words.push(neon_rrr(0x6ea0_7400, destination, left, right))
        }
        PackedDifferenceOp::AccumulatePairsU8x16 => {
            accumulate_pairs(0x6e20_6800, 0x6e20_2800, 0x4e60_8400)
        }
        PackedDifferenceOp::AccumulatePairsU16x8 => {
            accumulate_pairs(0x6e60_6800, 0x6e60_2800, 0x4ea0_8400)
        }
        PackedDifferenceOp::AccumulatePairsI16x8 => {
            accumulate_pairs(0x4e60_6800, 0x4e60_2800, 0x4ea0_8400)
        }
    }
    words
}

pub(super) fn encode(
    physical: &ValidatedPhysicalRegisterModel,
    kind: Kind,
    alternative: MachineAlternativeKey,
    operands: &[RegisterViewId],
) -> Result<Encoded, Error> {
    // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
    #[allow(clippy::wildcard_enum_match_arm)]
    match kind {
        Kind::PackedLoad128 { byte_offset }
        | Kind::PackedLoad64ZeroExtend { byte_offset }
        | Kind::PackedLoad32ZeroExtend { byte_offset }
        | Kind::PackedStore128 { byte_offset }
        | Kind::PackedStore64 { byte_offset }
        | Kind::PackedStore32 { byte_offset } => {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let (family, byte_count, is_load) = match kind {
                Kind::PackedLoad128 { .. } => (Fam::PackedLoad128, 16_u16, true),
                Kind::PackedLoad64ZeroExtend { .. } => (Fam::PackedLoad64ZeroExtend, 8_u16, true),
                Kind::PackedLoad32ZeroExtend { .. } => (Fam::PackedLoad32ZeroExtend, 4_u16, true),
                Kind::PackedStore128 { .. } => (Fam::PackedStore128, 16_u16, false),
                Kind::PackedStore64 { .. } => (Fam::PackedStore64, 8_u16, false),
                _ => (Fam::PackedStore32, 4_u16, false),
            };
            check_alt(physical, alternative, family)?;
            let &[base_id, vec_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let base = resolve_gpr(physical, base_id)?;
            let vec = resolve_vec(physical, vec_id)?;
            let word = encode_vector_mem_word(is_load, byte_count, base, vec, byte_offset)?;
            let (reads, writes, mem) = if is_load {
                (
                    vec![0],
                    vec![1],
                    MemEff::PackedVectorLoadBytesV1 {
                        pointer_operand: 0,
                        byte_count,
                    },
                )
            } else {
                (
                    vec![0, 1],
                    Vec::new(),
                    MemEff::PackedVectorStoreBytesV1 {
                        pointer_operand: 0,
                        byte_count,
                    },
                )
            };
            Ok(make_encoded(
                &[word],
                operands,
                reads,
                writes,
                ScratchRegisters::vectors(0, 0),
                mem,
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedStore128Streaming { byte_offset } => {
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
            let imm7 = byte_offset / 8;
            let words = [
                0x5e18_0400_u32 | (u32::from(vec) << 5) | u32::from(scratch), // mov d(scratch), v(vec).d[1]
                0x6c00_0000_u32
                    | (imm7 << 15)
                    | (u32::from(scratch) << 10)
                    | (u32::from(base) << 5)
                    | u32::from(vec), // stnp d(vec), d(scratch), [x(base), #byte_offset]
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
        }
        Kind::PackedLoad32ZeroExtendIndexed | Kind::PackedStore32Indexed => {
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
            // LDR St, [Xn, Xm, LSL #2] = 0xbc60_7800 | (rm << 16) | (rn << 5) | rt
            // STR St, [Xn, Xm, LSL #2] = 0xbc20_7800 | (rm << 16) | (rn << 5) | rt
            let base_op = if is_load {
                0xbc60_7800_u32
            } else {
                0xbc20_7800_u32
            };
            let word = base_op
                | (u32::from(index_register) << 16)
                | (u32::from(base) << 5)
                | u32::from(vec);
            let (reads, writes, mem) = if is_load {
                (
                    vec![0, 1],
                    vec![2],
                    MemEff::PackedVectorLoadBytesV1 {
                        pointer_operand: 0,
                        byte_count: 4,
                    },
                )
            } else {
                (
                    vec![0, 1, 2],
                    Vec::new(),
                    MemEff::PackedVectorStoreBytesV1 {
                        pointer_operand: 0,
                        byte_count: 4,
                    },
                )
            };
            Ok(make_encoded(
                &[word],
                operands,
                reads,
                writes,
                ScratchRegisters::vectors(0, 0),
                mem,
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedLoad128Indexed { byte_offset, scale }
        | Kind::PackedLoad64ZeroExtendIndexed { byte_offset, scale }
        | Kind::PackedStore128Indexed { byte_offset, scale }
        | Kind::PackedStore64Indexed { byte_offset, scale } => {
            // Register offsets are unscaled or shifted by log2(access bytes).
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let (family, byte_count, opcode) = match kind {
                Kind::PackedLoad128Indexed { .. } => {
                    (Fam::PackedLoad128Indexed, 16, 0x3ce0_6800_u32)
                }
                Kind::PackedStore128Indexed { .. } => {
                    (Fam::PackedStore128Indexed, 16, 0x3ca0_6800_u32)
                }
                Kind::PackedLoad64ZeroExtendIndexed { .. } => {
                    (Fam::PackedLoad64ZeroExtendIndexed, 8, 0xfc60_6800_u32)
                }
                Kind::PackedStore64Indexed { .. } => {
                    (Fam::PackedStore64Indexed, 8, 0xfc20_6800_u32)
                }
                _ => unreachable!(),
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
            let scale_bit = u32::from(scale == byte_count) << 12;
            let word = opcode
                | scale_bit
                | (u32::from(index_register) << 16)
                | (u32::from(base) << 5)
                | u32::from(vec);
            let (reads, writes, mem) = if matches!(
                kind,
                Kind::PackedLoad128Indexed { .. } | Kind::PackedLoad64ZeroExtendIndexed { .. }
            ) {
                (
                    vec![0, 1],
                    vec![2],
                    MemEff::PackedVectorLoadBytesV1 {
                        pointer_operand: 0,
                        byte_count: byte_count.into(),
                    },
                )
            } else {
                (
                    vec![0, 1, 2],
                    Vec::new(),
                    MemEff::PackedVectorStoreBytesV1 {
                        pointer_operand: 0,
                        byte_count: byte_count.into(),
                    },
                )
            };
            Ok(make_encoded(
                &[word],
                operands,
                reads,
                writes,
                ScratchRegisters::vectors(0, 0),
                mem,
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedLoad128Pair { byte_offset } | Kind::PackedStore128Pair { byte_offset, .. } => {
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
            let imm7 = byte_offset / 16;
            // LDP Qt1, Qt2, [Xn, #imm] = 0xad40_0000 | (imm7 << 15) | (rt2 << 10) | (rn << 5) | rt1
            // STP Qt1, Qt2, [Xn, #imm] = 0xad00_0000 | (imm7 << 15) | (rt2 << 10) | (rn << 5) | rt1
            // STNP has the same operands, scaled offset and memory footprint as STP.
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let base_op = match kind {
                Kind::PackedLoad128Pair { .. } => 0xad40_0000_u32,
                Kind::PackedStore128Pair {
                    streaming: true, ..
                } => 0xac00_0000_u32,
                _ => 0xad00_0000_u32,
            };
            let word = base_op
                | (imm7 << 15)
                | (u32::from(vec2) << 10)
                | (u32::from(base) << 5)
                | u32::from(vec1);
            let (reads, writes, mem) = if is_load {
                (
                    vec![0],
                    vec![1, 2],
                    MemEff::PackedVectorLoadBytesV1 {
                        pointer_operand: 0,
                        byte_count: 32,
                    },
                )
            } else {
                (
                    vec![0, 1, 2],
                    Vec::new(),
                    MemEff::PackedVectorStoreBytesV1 {
                        pointer_operand: 0,
                        byte_count: 32,
                    },
                )
            };
            Ok(make_encoded(
                &[word],
                operands,
                reads,
                writes,
                ScratchRegisters::vectors(0, 0),
                mem,
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedMaterializeZero => {
            check_alt(physical, alternative, Fam::PackedMaterializeZero)?;
            let &[dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let destination = resolve_vec(physical, dst_id)?;
            // movi v(d).2d, #0
            Ok(make_encoded(
                &[0x6f00_e400 | u32::from(destination)],
                operands,
                Vec::new(),
                vec![0],
                ScratchRegisters::vectors(0, 0),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedFromGpr64ZeroExtend => {
            check_alt(physical, alternative, Fam::PackedFromGpr64ZeroExtend)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source = resolve_gpr(physical, src_id)?;
            let destination = resolve_vec(physical, dst_id)?;
            // fmov d(d), x(s) — writes low 64 bits and zeroes upper 64 bits
            Ok(make_encoded(
                &[neon_rr(0x9e67_0000, destination, source)],
                operands,
                vec![0],
                vec![1],
                ScratchRegisters::vectors(0, 0),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedBroadcastGpr {
            lane_bytes,
            half_width,
        } => {
            check_alt(physical, alternative, Fam::PackedBroadcastGpr)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source = resolve_gpr(physical, src_id)?;
            let destination = resolve_vec(physical, dst_id)?;
            // dup v(d).<16b|8h|4s|2d> (Q=1) or <8b|4h|2s> (Q=0, zero-extending high 64 bits)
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
            Ok(make_encoded(
                &[neon_rr(opcode, destination, source)],
                operands,
                vec![0],
                vec![1],
                ScratchRegisters::vectors(0, 0),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedToGpr64 => {
            check_alt(physical, alternative, Fam::PackedToGpr64)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source = resolve_vec(physical, src_id)?;
            let destination = resolve_gpr(physical, dst_id)?;
            // fmov x(d), d(s) — copies low 64 bits from NEON register to GPR
            Ok(make_encoded(
                &[enc::fmov_to_g(true, destination, source)],
                operands,
                vec![0],
                vec![1],
                ScratchRegisters::vectors(0, 0),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedHighToGpr64 => {
            check_alt(physical, alternative, Fam::PackedHighToGpr64)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source = resolve_vec(physical, src_id)?;
            let destination = resolve_gpr(physical, dst_id)?;
            // umov x(d), v(s).d[1] — copies high 64 bits from NEON register to GPR
            Ok(make_encoded(
                &[0x4e18_3c00 | ((source as u32) << 5) | (destination as u32)],
                operands,
                vec![0],
                vec![1],
                ScratchRegisters::vectors(0, 0),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedLaneToGpr {
            lane_bytes,
            lane_index,
            sign_extend,
        } => {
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
            Ok(make_encoded(
                &[word],
                operands,
                vec![0],
                vec![1],
                ScratchRegisters::vectors(0, 0),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::CountOnesU64 | Kind::CountOnesU32 => {
            let is_64 = matches!(kind, Kind::CountOnesU64);
            let family = if is_64 {
                Fam::CountOnesU64
            } else {
                Fam::CountOnesU32
            };
            check_alt(physical, alternative, family)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source = resolve_gpr(physical, src_id)?;
            let destination = resolve_gpr(physical, dst_id)?;
            let fmov_to_v31 = if is_64 {
                0x9e67_0000_u32 | (u32::from(source) << 5) | 31 // fmov d31, xs
            } else {
                0x1e27_0000_u32 | (u32::from(source) << 5) | 31 // fmov s31, ws (zeros upper 96 bits of v31)
            };
            let words = [
                fmov_to_v31,
                0x0e20_5bff_u32,                          // cnt v31.8b, v31.8b
                0x0e31_bbff_u32,                          // addv b31, v31.8b
                0x0e01_3fe0_u32 | u32::from(destination), // umov wd, v31.b[0]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0],
                vec![1],
                ScratchRegisters::vectors(31, 1),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedMovemaskU8x16Reg => {
            check_alt(physical, alternative, Fam::PackedMovemaskU8x16Reg)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source = resolve_vec(physical, src_id)?;
            let destination = resolve_gpr(physical, dst_id)?;
            let d32 = u32::from(destination);
            let words = [
                0x4f09_0400 | (u32::from(source) << 5) | 31, // sshr v31.16b, v(s).16b, #7
                0xd280_0000 | (0x0201 << 5) | d32,           // movz x(d), #0x0201
                0xf2a0_0000 | (0x0804 << 5) | d32,           // movk x(d), #0x0804, lsl #16
                0xf2c0_0000 | (0x2010 << 5) | d32,           // movk x(d), #0x2010, lsl #32
                0xf2e0_0000 | (0x8040 << 5) | d32,           // movk x(d), #0x8040, lsl #48
                0x4e08_0c00 | (d32 << 5) | 30,               // dup v30.2d, x(d)
                neon_rrr(0x4e20_1c00, 31, 31, 30),           // and v31.16b, v31.16b, v30.16b
                neon_rrr(0x4e20_bc00, 31, 31, 31),           // addp v31.16b, v31.16b, v31.16b
                neon_rrr(0x4e20_bc00, 31, 31, 31),           // addp v31.16b, v31.16b, v31.16b
                neon_rrr(0x4e20_bc00, 31, 31, 31),           // addp v31.16b, v31.16b, v31.16b
                0x0e02_3c00 | (31 << 5) | d32,               // umov w(d), v31.h[0]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0],
                vec![1],
                ScratchRegisters::vectors(30, 2),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedMovemaskU32x4Reg => {
            check_alt(physical, alternative, Fam::PackedMovemaskU32x4Reg)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source = resolve_vec(physical, src_id)?;
            let destination = resolve_gpr(physical, dst_id)?;
            let d32 = u32::from(destination);
            let words = [
                0x4f21_0400 | (u32::from(source) << 5) | 31, // sshr v31.4s, v(s).4s, #31
                0xd280_0000 | (1 << 5) | d32,                // movz x(d), #1
                0xf2c0_0000 | (2 << 5) | d32,                // movk x(d), #2, lsl #32
                0x4e08_1c00 | (d32 << 5) | 30,               // ins v30.d[0], x(d)
                0xd280_0000 | (4 << 5) | d32,                // movz x(d), #4
                0xf2c0_0000 | (8 << 5) | d32,                // movk x(d), #8, lsl #32
                0x4e18_1c00 | (d32 << 5) | 30,               // ins v30.d[1], x(d)
                neon_rrr(0x4e20_1c00, 31, 31, 30),           // and v31.16b, v31.16b, v30.16b
                0x4eb1_b800 | (31 << 5) | 31,                // addv s31, v31.4s
                0x0e04_3c00 | (31 << 5) | d32,               // umov w(d), v31.s[0]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0],
                vec![1],
                ScratchRegisters::vectors(30, 2),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedMovemaskU64x2Reg => {
            check_alt(physical, alternative, Fam::PackedMovemaskU64x2Reg)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source = resolve_vec(physical, src_id)?;
            let destination = resolve_gpr(physical, dst_id)?;
            let d32 = u32::from(destination);
            let words = [
                0x4f41_0400 | (u32::from(source) << 5) | 31, // sshr v31.2d, v(s).2d, #63
                0xd280_0000 | (1 << 5) | d32,                // movz x(d), #1
                0x4e08_1c00 | (d32 << 5) | 30,               // ins v30.d[0], x(d)
                0xd280_0000 | (2 << 5) | d32,                // movz x(d), #2
                0x4e18_1c00 | (d32 << 5) | 30,               // ins v30.d[1], x(d)
                neon_rrr(0x4e20_1c00, 31, 31, 30),           // and v31.16b, v31.16b, v30.16b
                neon_rrr(0x4ee0_bc00, 31, 31, 31),           // addp v31.2d, v31.2d, v31.2d
                0x0e04_3c00 | (31 << 5) | d32,               // umov w(d), v31.s[0]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0],
                vec![1],
                ScratchRegisters::vectors(30, 2),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::Float64ToVector128 | Kind::Vector128ToFloat64 | Kind::CopyFloat64 => {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let family = match kind {
                Kind::Float64ToVector128 => Fam::Float64ToVector128,
                Kind::Vector128ToFloat64 => Fam::Vector128ToFloat64,
                _ => Fam::CopyFloat64,
            };
            check_alt(physical, alternative, family)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let (source, destination) = match kind {
                Kind::Float64ToVector128 => (
                    resolve_float64(physical, src_id)?,
                    resolve_vec(physical, dst_id)?,
                ),
                Kind::Vector128ToFloat64 => (
                    resolve_vec(physical, src_id)?,
                    resolve_float64(physical, dst_id)?,
                ),
                _ => (
                    resolve_float64(physical, src_id)?,
                    resolve_float64(physical, dst_id)?,
                ),
            };
            // `dN` is the low 64 bits of `qN`; same register number elides to 0 bytes,
            // otherwise `fmov d(d), d(s)` copies within the FP register bank.
            let word = 0x1e60_4000 | ((source as u32) << 5) | (destination as u32);
            let words: &[u32] = if destination == source { &[] } else { &[word] };
            Ok(make_encoded(
                words,
                operands,
                vec![0],
                vec![1],
                ScratchRegisters::vectors(0, 0),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::MaterializeScalarFloatImmediate { format, bits } => {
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
                    // `movi d(d), #0` zeros both the low 64-bit scalar lane and upper 64 bits.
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
            Ok(make_encoded(
                &[word],
                operands,
                vec![],
                vec![0],
                ScratchRegisters::vectors(0, 0),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedFromGpr64Pair => {
            check_alt(physical, alternative, Fam::PackedFromGpr64Pair)?;
            let &[lo_id, hi_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let low_input = resolve_gpr(physical, lo_id)?;
            let high_input = resolve_gpr(physical, hi_id)?;
            let destination = resolve_vec(physical, dst_id)?;
            // fmov d(d), x(lo); ins v(d).d[1], x(hi)
            Ok(make_encoded(
                &[
                    neon_rr(0x9e67_0000, destination, low_input),
                    neon_rr(0x4e18_1c00, destination, high_input),
                ],
                operands,
                vec![0, 1],
                vec![2],
                ScratchRegisters::vectors(0, 0),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedTblU8x16RawReg => {
            check_alt(physical, alternative, Fam::PackedTblU8x16RawReg)?;
            let &[table, indices, destination] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let table = resolve_vec(physical, table)?;
            let indices = resolve_vec(physical, indices)?;
            let destination = resolve_vec(physical, destination)?;
            let scratch = [31_u8, 30, 29]
                .into_iter()
                .find(|&candidate| candidate != table && candidate != indices)
                .expect("3 scratches minus at most 2 inputs");
            let words = [
                0x4f04_e5e0 | u32::from(scratch), // movi v(scratch).16b, #0x8f
                neon_rrr(0x4e20_1c00, scratch, indices, scratch),
                neon_rrr(0x4e00_0000, destination, table, scratch),
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                ScratchRegisters::vectors(29, 3),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedDifferenceReg { op: difference_op } => {
            check_alt(physical, alternative, Fam::PackedDifferenceReg)?;
            let &[left, right, destination] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let words = encode_difference(
                difference_op,
                resolve_vec(physical, left)?,
                resolve_vec(physical, right)?,
                resolve_vec(physical, destination)?,
            );
            Ok(make_encoded_bytes(
                words.into_bytes(),
                operands,
                vec![0, 1],
                vec![2],
                ScratchRegisters::vectors(0, 0),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedAddI16x8Reg
        | Kind::PackedSubI16x8Reg
        | Kind::PackedAddU8x16Reg
        | Kind::PackedUnpackLowBytesU8x16Reg
        | Kind::PackedUnpackHighBytesU8x16Reg
        | Kind::PackedMinI16x8Reg
        | Kind::PackedCmpGtI16x8Reg
        | Kind::PackedBitAndI16x8Reg
        | Kind::PackedBitAndNotI16x8Reg
        | Kind::PackedAddU32x4Reg
        | Kind::PackedBitXorU64x2Reg
        | Kind::PackedAddF32x4Reg
        | Kind::PackedSubF32x4Reg
        | Kind::PackedMulF32x4Reg
        | Kind::PackedAbsDiffI16x8Reg
        | Kind::PackedMulI16x8Reg
        | Kind::PackedTblU8x16Reg
        | Kind::PackedBitOrU8x16Reg
        | Kind::PackedMulI32x4Reg
        | Kind::PackedSubI32x4Reg
        | Kind::PackedCmpEqU8x16Reg
        | Kind::PackedCmpGtI8x16Reg
        | Kind::PackedBitAndU8x16Reg
        | Kind::PackedBitAndU32x4Reg
        | Kind::PackedBitAndNotU32x4Reg
        | Kind::PackedBitXorU32x4Reg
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
        | Kind::PackedMinF32x4Reg
        | Kind::PackedMaxF32x4Reg
        | Kind::PackedMinF64x2Reg
        | Kind::PackedMaxF64x2Reg
        | Kind::PackedCmpEqF32x4Reg
        | Kind::PackedCmpLtF32x4Reg
        | Kind::PackedCmpLeF32x4Reg
        | Kind::PackedCmpEqF64x2Reg
        | Kind::PackedCmpLtF64x2Reg
        | Kind::PackedCmpLeF64x2Reg
        | Kind::PackedMulHighRoundScaleI16x8Reg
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
        | Kind::PackedCmpEqU64x2Reg
        | Kind::PackedCmpGtI64x2Reg
        | Kind::PackedWidenAddU8x8ToI16x8Reg
        | Kind::PackedWidenAddHighU8x16ToI16x8Reg
        | Kind::PackedWidenMulU8x8ToU16x8Reg
        | Kind::PackedWidenMulHighU8x16ToU16x8Reg
        | Kind::PackedWidenMulI16x4ToI32x4Reg
        | Kind::PackedWidenMulHighI16x8ToI32x4Reg
        | Kind::PackedWidenMulI32x2ToI64x2Reg
        | Kind::PackedWidenMulHighI32x4ToI64x2Reg
        | Kind::PackedWidenMulU32x2ToU64x2Reg
        | Kind::PackedWidenMulHighU32x4ToU64x2Reg
        | Kind::PackedCmpGeU16x8Reg
        | Kind::PackedCmpGtU16x8Reg
        | Kind::PackedSubHalvingU16x8Reg
        | Kind::PackedShiftLanesI16x8Reg
        | Kind::PackedShiftLanesU16x8Reg
        | Kind::PackedAlignRightBytesU8x16Reg { .. } => {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let family = match kind {
                Kind::PackedAddI16x8Reg => Fam::PackedAddI16x8Reg,
                Kind::PackedSubI16x8Reg => Fam::PackedSubI16x8Reg,
                Kind::PackedAddU8x16Reg => Fam::PackedAddU8x16Reg,
                Kind::PackedUnpackLowBytesU8x16Reg => Fam::PackedUnpackLowBytesU8x16Reg,
                Kind::PackedUnpackHighBytesU8x16Reg => Fam::PackedUnpackHighBytesU8x16Reg,
                Kind::PackedMinI16x8Reg => Fam::PackedMinI16x8Reg,
                Kind::PackedCmpGtI16x8Reg => Fam::PackedCmpGtI16x8Reg,
                Kind::PackedBitAndI16x8Reg => Fam::PackedBitAndI16x8Reg,
                Kind::PackedAddU32x4Reg => Fam::PackedAddU32x4Reg,
                Kind::PackedBitXorU64x2Reg => Fam::PackedBitXorU64x2Reg,
                Kind::PackedAddF32x4Reg => Fam::PackedAddF32x4Reg,
                Kind::PackedSubF32x4Reg => Fam::PackedSubF32x4Reg,
                Kind::PackedMulF32x4Reg => Fam::PackedMulF32x4Reg,
                Kind::PackedAbsDiffI16x8Reg => Fam::PackedAbsDiffI16x8Reg,
                Kind::PackedMulI16x8Reg => Fam::PackedMulI16x8Reg,
                Kind::PackedTblU8x16Reg => Fam::PackedTblU8x16Reg,
                Kind::PackedBitOrU8x16Reg => Fam::PackedBitOrU8x16Reg,
                Kind::PackedCmpEqU8x16Reg => Fam::PackedCmpEqU8x16Reg,
                Kind::PackedCmpGtI8x16Reg => Fam::PackedCmpGtI8x16Reg,
                Kind::PackedBitAndU8x16Reg => Fam::PackedBitAndU8x16Reg,
                Kind::PackedBitAndU32x4Reg => Fam::PackedBitAndU32x4Reg,
                Kind::PackedBitAndNotU32x4Reg => Fam::PackedBitAndNotU32x4Reg,
                Kind::PackedBitXorU32x4Reg => Fam::PackedBitXorU32x4Reg,
                Kind::PackedBitOrU32x4Reg => Fam::PackedBitOrU32x4Reg,
                Kind::PackedMulI32x4Reg => Fam::PackedMulI32x4Reg,
                Kind::PackedSubI32x4Reg => Fam::PackedSubI32x4Reg,
                Kind::PackedSubU8x16Reg => Fam::PackedSubU8x16Reg,
                Kind::PackedMinU8x16Reg => Fam::PackedMinU8x16Reg,
                Kind::PackedMaxU8x16Reg => Fam::PackedMaxU8x16Reg,
                Kind::PackedCmpEqU32x4Reg => Fam::PackedCmpEqU32x4Reg,
                Kind::PackedCmpGtI32x4Reg => Fam::PackedCmpGtI32x4Reg,
                Kind::PackedDivF32x4Reg => Fam::PackedDivF32x4Reg,
                Kind::PackedAddF64x2Reg => Fam::PackedAddF64x2Reg,
                Kind::PackedSubF64x2Reg => Fam::PackedSubF64x2Reg,
                Kind::PackedMulF64x2Reg => Fam::PackedMulF64x2Reg,
                Kind::PackedDivF64x2Reg => Fam::PackedDivF64x2Reg,
                Kind::PackedMinF32x4Reg => Fam::PackedMinF32x4Reg,
                Kind::PackedMaxF32x4Reg => Fam::PackedMaxF32x4Reg,
                Kind::PackedMinF64x2Reg => Fam::PackedMinF64x2Reg,
                Kind::PackedMaxF64x2Reg => Fam::PackedMaxF64x2Reg,
                Kind::PackedCmpEqF32x4Reg => Fam::PackedCmpEqF32x4Reg,
                Kind::PackedCmpLtF32x4Reg => Fam::PackedCmpLtF32x4Reg,
                Kind::PackedCmpLeF32x4Reg => Fam::PackedCmpLeF32x4Reg,
                Kind::PackedCmpEqF64x2Reg => Fam::PackedCmpEqF64x2Reg,
                Kind::PackedCmpLtF64x2Reg => Fam::PackedCmpLtF64x2Reg,
                Kind::PackedCmpLeF64x2Reg => Fam::PackedCmpLeF64x2Reg,
                Kind::PackedMulHighRoundScaleI16x8Reg => Fam::PackedMulHighRoundScaleI16x8Reg,
                Kind::PackedAddU64x2Reg => Fam::PackedAddU64x2Reg,
                Kind::PackedSubU64x2Reg => Fam::PackedSubU64x2Reg,
                Kind::PackedMaxI16x8Reg => Fam::PackedMaxI16x8Reg,
                Kind::PackedCmpEqI16x8Reg => Fam::PackedCmpEqI16x8Reg,
                Kind::PackedSaturatingAddU8x16Reg => Fam::PackedSaturatingAddU8x16Reg,
                Kind::PackedSaturatingSubU8x16Reg => Fam::PackedSaturatingSubU8x16Reg,
                Kind::PackedSaturatingAddI8x16Reg => Fam::PackedSaturatingAddI8x16Reg,
                Kind::PackedSaturatingSubI8x16Reg => Fam::PackedSaturatingSubI8x16Reg,
                Kind::PackedSaturatingAddI16x8Reg => Fam::PackedSaturatingAddI16x8Reg,
                Kind::PackedSaturatingSubI16x8Reg => Fam::PackedSaturatingSubI16x8Reg,
                Kind::PackedSaturatingAddU16x8Reg => Fam::PackedSaturatingAddU16x8Reg,
                Kind::PackedSaturatingSubU16x8Reg => Fam::PackedSaturatingSubU16x8Reg,
                Kind::PackedMinI8x16Reg => Fam::PackedMinI8x16Reg,
                Kind::PackedMaxI8x16Reg => Fam::PackedMaxI8x16Reg,
                Kind::PackedMinU16x8Reg => Fam::PackedMinU16x8Reg,
                Kind::PackedMaxU16x8Reg => Fam::PackedMaxU16x8Reg,
                Kind::PackedMinI32x4Reg => Fam::PackedMinI32x4Reg,
                Kind::PackedMaxI32x4Reg => Fam::PackedMaxI32x4Reg,
                Kind::PackedMinU32x4Reg => Fam::PackedMinU32x4Reg,
                Kind::PackedMaxU32x4Reg => Fam::PackedMaxU32x4Reg,
                Kind::PackedAvgU8x16Reg => Fam::PackedAvgU8x16Reg,
                Kind::PackedAvgU16x8Reg => Fam::PackedAvgU16x8Reg,
                Kind::PackedCmpEqU64x2Reg => Fam::PackedCmpEqU64x2Reg,
                Kind::PackedCmpGtI64x2Reg => Fam::PackedCmpGtI64x2Reg,
                Kind::PackedWidenAddU8x8ToI16x8Reg => Fam::PackedWidenAddU8x8ToI16x8Reg,
                Kind::PackedWidenAddHighU8x16ToI16x8Reg => Fam::PackedWidenAddHighU8x16ToI16x8Reg,
                Kind::PackedWidenMulU8x8ToU16x8Reg => Fam::PackedWidenMulU8x8ToU16x8Reg,
                Kind::PackedWidenMulHighU8x16ToU16x8Reg => Fam::PackedWidenMulHighU8x16ToU16x8Reg,
                Kind::PackedWidenMulI16x4ToI32x4Reg => Fam::PackedWidenMulI16x4ToI32x4Reg,
                Kind::PackedWidenMulHighI16x8ToI32x4Reg => Fam::PackedWidenMulHighI16x8ToI32x4Reg,
                Kind::PackedWidenMulI32x2ToI64x2Reg => Fam::PackedWidenMulI32x2ToI64x2Reg,
                Kind::PackedWidenMulHighI32x4ToI64x2Reg => Fam::PackedWidenMulHighI32x4ToI64x2Reg,
                Kind::PackedWidenMulU32x2ToU64x2Reg => Fam::PackedWidenMulU32x2ToU64x2Reg,
                Kind::PackedWidenMulHighU32x4ToU64x2Reg => Fam::PackedWidenMulHighU32x4ToU64x2Reg,
                Kind::PackedCmpGeU16x8Reg => Fam::PackedCmpGeU16x8Reg,
                Kind::PackedCmpGtU16x8Reg => Fam::PackedCmpGtU16x8Reg,
                Kind::PackedSubHalvingU16x8Reg => Fam::PackedSubHalvingU16x8Reg,
                Kind::PackedShiftLanesI16x8Reg => Fam::PackedShiftLanesI16x8Reg,
                Kind::PackedShiftLanesU16x8Reg => Fam::PackedShiftLanesU16x8Reg,
                Kind::PackedAlignRightBytesU8x16Reg { .. } => Fam::PackedAlignRightBytesU8x16Reg,
                _ => Fam::PackedBitAndNotI16x8Reg,
            };
            check_alt(physical, alternative, family)?;
            let &[lhs_id, rhs_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            if matches!(kind, Kind::PackedAlignRightBytesU8x16Reg { count } if count >= 16) {
                return Err(Error::EncodedFormMismatch);
            }
            let left = resolve_vec(physical, lhs_id)?;
            let right = resolve_vec(physical, rhs_id)?;
            let destination = resolve_vec(physical, dst_id)?;
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let word = match kind {
                Kind::PackedAddU8x16Reg => neon_rrr(0x4e20_8400, destination, left, right),
                Kind::PackedUnpackLowBytesU8x16Reg => {
                    neon_rrr(0x4e00_3800, destination, left, right)
                } // zip1.16b
                Kind::PackedUnpackHighBytesU8x16Reg => {
                    neon_rrr(0x4e00_7800, destination, left, right)
                } // zip2.16b
                Kind::PackedAddI16x8Reg => neon_rrr(0x4e60_8400, destination, left, right),
                Kind::PackedSubI16x8Reg => neon_rrr(0x6e60_8400, destination, left, right),
                Kind::PackedMinI16x8Reg => neon_rrr(0x4e60_6c00, destination, left, right),
                Kind::PackedCmpGtI16x8Reg => neon_rrr(0x4e60_3400, destination, left, right),
                Kind::PackedBitAndI16x8Reg => neon_rrr(0x4e20_1c00, destination, left, right),
                // pandn(lhs, rhs) = (~lhs) & rhs = bic(rhs, lhs)
                Kind::PackedBitAndNotI16x8Reg => neon_rrr(0x4e60_1c00, destination, right, left),
                Kind::PackedAddU32x4Reg => neon_rrr(0x4ea0_8400, destination, left, right),
                Kind::PackedBitXorU64x2Reg => neon_rrr(0x6e20_1c00, destination, left, right),
                Kind::PackedAddF32x4Reg => neon_rrr(0x4e20_d400, destination, left, right),
                Kind::PackedSubF32x4Reg => neon_rrr(0x4ea0_d400, destination, left, right),
                Kind::PackedMulF32x4Reg => neon_rrr(0x6e20_dc00, destination, left, right),
                Kind::PackedAbsDiffI16x8Reg => neon_rrr(0x4e60_7400, destination, left, right),
                Kind::PackedMulI16x8Reg => neon_rrr(0x4e60_9c00, destination, left, right),
                Kind::PackedTblU8x16Reg => neon_rrr(0x4e00_0000, destination, left, right),
                Kind::PackedBitOrU8x16Reg => neon_rrr(0x4ea0_1c00, destination, left, right),
                Kind::PackedCmpEqU8x16Reg => neon_rrr(0x6e20_8c00, destination, left, right),
                Kind::PackedCmpGtI8x16Reg => neon_rrr(0x4e20_3400, destination, left, right),
                Kind::PackedBitAndU8x16Reg | Kind::PackedBitAndU32x4Reg => {
                    neon_rrr(0x4e20_1c00, destination, left, right)
                }
                // pandn(mask, value) = (~mask) & value = bic(value, mask)
                Kind::PackedBitAndNotU32x4Reg => neon_rrr(0x4e60_1c00, destination, right, left),
                Kind::PackedBitXorU32x4Reg => neon_rrr(0x6e20_1c00, destination, left, right),
                Kind::PackedBitOrU32x4Reg => neon_rrr(0x4ea0_1c00, destination, left, right),
                Kind::PackedMulI32x4Reg => neon_rrr(0x4ea0_9c00, destination, left, right),
                Kind::PackedSubI32x4Reg => neon_rrr(0x6ea0_8400, destination, left, right),
                Kind::PackedSubU8x16Reg => neon_rrr(0x6e20_8400, destination, left, right),
                Kind::PackedMinU8x16Reg => neon_rrr(0x6e20_6c00, destination, left, right),
                Kind::PackedMaxU8x16Reg => neon_rrr(0x6e20_6400, destination, left, right),
                Kind::PackedCmpEqU32x4Reg => neon_rrr(0x6ea0_8c00, destination, left, right),
                Kind::PackedCmpGtI32x4Reg => neon_rrr(0x4ea0_3400, destination, left, right),
                Kind::PackedDivF32x4Reg => neon_rrr(0x6e20_fc00, destination, left, right),
                Kind::PackedAddF64x2Reg => neon_rrr(0x4e60_d400, destination, left, right),
                Kind::PackedSubF64x2Reg => neon_rrr(0x4ee0_d400, destination, left, right),
                Kind::PackedMulF64x2Reg => neon_rrr(0x6e60_dc00, destination, left, right),
                Kind::PackedDivF64x2Reg => neon_rrr(0x6e60_fc00, destination, left, right),
                Kind::PackedMinF32x4Reg => neon_rrr(0x4ea0_c400, destination, left, right),
                Kind::PackedMaxF32x4Reg => neon_rrr(0x4e20_c400, destination, left, right),
                Kind::PackedMinF64x2Reg => neon_rrr(0x4ee0_c400, destination, left, right),
                Kind::PackedMaxF64x2Reg => neon_rrr(0x4e60_c400, destination, left, right),
                Kind::PackedCmpEqF32x4Reg => neon_rrr(0x4e20_e400, destination, left, right),
                Kind::PackedCmpLtF32x4Reg => neon_rrr(0x6ea0_e400, destination, right, left),
                Kind::PackedCmpLeF32x4Reg => neon_rrr(0x6e20_e400, destination, right, left),
                Kind::PackedCmpEqF64x2Reg => neon_rrr(0x4e60_e400, destination, left, right),
                Kind::PackedCmpLtF64x2Reg => neon_rrr(0x6ee0_e400, destination, right, left),
                Kind::PackedCmpLeF64x2Reg => neon_rrr(0x6e60_e400, destination, right, left),
                Kind::PackedMulHighRoundScaleI16x8Reg => {
                    neon_rrr(0x6e60_b400, destination, left, right)
                }
                Kind::PackedAddU64x2Reg => neon_rrr(0x4ee0_8400, destination, left, right),
                Kind::PackedSubU64x2Reg => neon_rrr(0x6ee0_8400, destination, left, right),
                Kind::PackedMaxI16x8Reg => neon_rrr(0x4e60_6400, destination, left, right),
                Kind::PackedCmpEqI16x8Reg => neon_rrr(0x6e60_8c00, destination, left, right),
                Kind::PackedSaturatingAddU8x16Reg => {
                    neon_rrr(0x6e20_0c00, destination, left, right)
                }
                Kind::PackedSaturatingSubU8x16Reg => {
                    neon_rrr(0x6e20_2c00, destination, left, right)
                }
                Kind::PackedSaturatingAddI8x16Reg => {
                    neon_rrr(0x4e20_0c00, destination, left, right)
                }
                Kind::PackedSaturatingSubI8x16Reg => {
                    neon_rrr(0x4e20_2c00, destination, left, right)
                }
                Kind::PackedSaturatingAddI16x8Reg => {
                    neon_rrr(0x4e60_0c00, destination, left, right)
                }
                Kind::PackedSaturatingSubI16x8Reg => {
                    neon_rrr(0x4e60_2c00, destination, left, right)
                }
                Kind::PackedSaturatingAddU16x8Reg => {
                    neon_rrr(0x6e60_0c00, destination, left, right)
                }
                Kind::PackedSaturatingSubU16x8Reg => {
                    neon_rrr(0x6e60_2c00, destination, left, right)
                }
                Kind::PackedMinI8x16Reg => neon_rrr(0x4e20_6c00, destination, left, right),
                Kind::PackedMaxI8x16Reg => neon_rrr(0x4e20_6400, destination, left, right),
                Kind::PackedMinU16x8Reg => neon_rrr(0x6e60_6c00, destination, left, right),
                Kind::PackedMaxU16x8Reg => neon_rrr(0x6e60_6400, destination, left, right),
                Kind::PackedMinI32x4Reg => neon_rrr(0x4ea0_6c00, destination, left, right),
                Kind::PackedMaxI32x4Reg => neon_rrr(0x4ea0_6400, destination, left, right),
                Kind::PackedMinU32x4Reg => neon_rrr(0x6ea0_6c00, destination, left, right),
                Kind::PackedMaxU32x4Reg => neon_rrr(0x6ea0_6400, destination, left, right),
                Kind::PackedAvgU8x16Reg => neon_rrr(0x6e20_1400, destination, left, right),
                Kind::PackedAvgU16x8Reg => neon_rrr(0x6e60_1400, destination, left, right),
                Kind::PackedCmpEqU64x2Reg => neon_rrr(0x6ee0_8c00, destination, left, right),
                Kind::PackedCmpGtI64x2Reg => neon_rrr(0x4ee0_3400, destination, left, right),
                // uaddl.8h vd, vl.8b, vr.8b
                Kind::PackedWidenAddU8x8ToI16x8Reg => {
                    neon_rrr(0x2e20_0000, destination, left, right)
                }
                // uaddl2.8h vd, vl.16b, vr.16b
                Kind::PackedWidenAddHighU8x16ToI16x8Reg => {
                    neon_rrr(0x6e20_0000, destination, left, right)
                }
                // umull.8h vd, vl.8b, vr.8b
                Kind::PackedWidenMulU8x8ToU16x8Reg => {
                    neon_rrr(0x2e20_c000, destination, left, right)
                }
                Kind::PackedWidenMulHighU8x16ToU16x8Reg => {
                    neon_rrr(0x6e20_c000, destination, left, right)
                }
                // smull vd.4s, vl.4h, vr.4h
                Kind::PackedWidenMulI16x4ToI32x4Reg => {
                    neon_rrr(0x0e60_c000, destination, left, right)
                }
                Kind::PackedWidenMulHighI16x8ToI32x4Reg => {
                    neon_rrr(0x4e60_c000, destination, left, right)
                }
                // smull vd.2d, vl.2s, vr.2s
                Kind::PackedWidenMulI32x2ToI64x2Reg => {
                    neon_rrr(0x0ea0_c000, destination, left, right)
                }
                // smull2 vd.2d, vl.4s, vr.4s
                Kind::PackedWidenMulHighI32x4ToI64x2Reg => {
                    neon_rrr(0x4ea0_c000, destination, left, right)
                }
                // umull vd.2d, vl.2s, vr.2s
                Kind::PackedWidenMulU32x2ToU64x2Reg => {
                    neon_rrr(0x2ea0_c000, destination, left, right)
                }
                // umull2 vd.2d, vl.4s, vr.4s
                Kind::PackedWidenMulHighU32x4ToU64x2Reg => {
                    neon_rrr(0x6ea0_c000, destination, left, right)
                }
                // cmhs.8h vd, vl.8h, vr.8h
                Kind::PackedCmpGeU16x8Reg => neon_rrr(0x6e60_3c00, destination, left, right),
                // cmhi.8h vd, vl.8h, vr.8h
                Kind::PackedCmpGtU16x8Reg => neon_rrr(0x6e60_3400, destination, left, right),
                // uhsub.8h vd, vl.8h, vr.8h
                Kind::PackedSubHalvingU16x8Reg => neon_rrr(0x6e60_2400, destination, left, right),
                // sshl.8h vd, vl.8h, vr.8h
                Kind::PackedShiftLanesI16x8Reg => neon_rrr(0x4e60_4400, destination, left, right),
                // ushl.8h vd, vl.8h, vr.8h
                Kind::PackedShiftLanesU16x8Reg => neon_rrr(0x6e60_4400, destination, left, right),
                // ext vd.16b, vr.16b (low=right), vl.16b (high=left), #count
                Kind::PackedAlignRightBytesU8x16Reg { count } => {
                    0x6e00_0000
                        | (u32::from(left) << 16)
                        | (u32::from(count) << 11)
                        | (u32::from(right) << 5)
                        | u32::from(destination)
                }
                _ => unreachable!(),
            };
            let mut encoded = make_encoded(
                &[word],
                operands,
                vec![0, 1],
                vec![2],
                ScratchRegisters::vectors(0, 0),
                MemEff::NoneV1,
                Trap::NeverV1,
            );
            if matches!(
                kind,
                Kind::PackedAddF32x4Reg | Kind::PackedSubF32x4Reg | Kind::PackedMulF32x4Reg
            ) {
                encoded.footprint.encoded.implicit_unit_uses = fpcr_units(physical)?;
            }
            Ok(encoded)
        }
        Kind::PackedTableLookup2U8x16Reg => {
            check_alt(physical, alternative, Fam::PackedTableLookup2U8x16Reg)?;
            let &[t0_id, t1_id, idx_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let t0 = resolve_vec(physical, t0_id)?;
            let t1 = resolve_vec(physical, t1_id)?;
            let index_register = resolve_vec(physical, idx_id)?;
            let destination = resolve_vec(physical, dst_id)?;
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
            Ok(make_encoded_bytes(
                words.into_bytes(),
                operands,
                vec![0, 1, 2],
                vec![3],
                ScratchRegisters::vectors(28, 4),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedFmaF32x4Reg
        | Kind::PackedFmaF64x2Reg
        | Kind::PackedMulAddI32x4Reg
        | Kind::PackedMulSubI32x4Reg
        | Kind::PackedMulAddI16x8Reg
        | Kind::PackedMulSubI16x8Reg
        | Kind::PackedWidenMulAddU8x8ToU16x8Reg
        | Kind::PackedWidenMulAddHighU8x16ToU16x8Reg
        | Kind::PackedWidenMulAddHighI16x8ToI32x4Reg
        | Kind::PackedWidenMulAddI32x2ToI64x2Reg
        | Kind::PackedWidenMulAddHighI32x4ToI64x2Reg
        | Kind::PackedWidenMulAddU32x2ToU64x2Reg
        | Kind::PackedWidenMulAddHighU32x4ToU64x2Reg
        | Kind::PackedWidenMulAddI16x4ToI32x4Reg => {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let (fam, acc_op) = match kind {
                Kind::PackedMulAddI32x4Reg => (Fam::PackedMulAddI32x4Reg, 0x4ea0_9400_u32), // mla vd.4s, va.4s, vb.4s
                Kind::PackedMulSubI32x4Reg => (Fam::PackedMulSubI32x4Reg, 0x6ea0_9400_u32), // mls vd.4s, va.4s, vb.4s
                Kind::PackedMulAddI16x8Reg => (Fam::PackedMulAddI16x8Reg, 0x4e60_9400_u32), // mla vd.8h, va.8h, vb.8h
                Kind::PackedMulSubI16x8Reg => (Fam::PackedMulSubI16x8Reg, 0x6e60_9400_u32), // mls vd.8h, va.8h, vb.8h
                Kind::PackedWidenMulAddI16x4ToI32x4Reg => {
                    (Fam::PackedWidenMulAddI16x4ToI32x4Reg, 0x0e60_8000_u32) // smlal vd.4s, va.4h, vb.4h
                }
                Kind::PackedWidenMulAddHighI16x8ToI32x4Reg => {
                    (Fam::PackedWidenMulAddHighI16x8ToI32x4Reg, 0x4e60_8000_u32) // smlal2 vd.4s, va.8h, vb.8h
                }
                Kind::PackedWidenMulAddI32x2ToI64x2Reg => {
                    (Fam::PackedWidenMulAddI32x2ToI64x2Reg, 0x0ea0_8000_u32) // smlal vd.2d, va.2s, vb.2s
                }
                Kind::PackedWidenMulAddHighI32x4ToI64x2Reg => {
                    (Fam::PackedWidenMulAddHighI32x4ToI64x2Reg, 0x4ea0_8000_u32) // smlal2 vd.2d, va.4s, vb.4s
                }
                Kind::PackedWidenMulAddU32x2ToU64x2Reg => {
                    (Fam::PackedWidenMulAddU32x2ToU64x2Reg, 0x2ea0_8000_u32) // umlal vd.2d, va.2s, vb.2s
                }
                Kind::PackedWidenMulAddHighU32x4ToU64x2Reg => {
                    (Fam::PackedWidenMulAddHighU32x4ToU64x2Reg, 0x6ea0_8000_u32) // umlal2 vd.2d, va.4s, vb.4s
                }
                Kind::PackedWidenMulAddU8x8ToU16x8Reg => {
                    (Fam::PackedWidenMulAddU8x8ToU16x8Reg, 0x2e20_8000_u32) // umlal vd.8h, va.8b, vb.8b
                }
                Kind::PackedWidenMulAddHighU8x16ToU16x8Reg => {
                    (Fam::PackedWidenMulAddHighU8x16ToU16x8Reg, 0x6e20_8000_u32) // umlal2 vd.8h, va.16b, vb.16b
                }
                Kind::PackedFmaF32x4Reg => (Fam::PackedFmaF32x4Reg, 0x4e20_cc00_u32), // fmla vd.4s, va.4s, vb.4s
                Kind::PackedFmaF64x2Reg => (Fam::PackedFmaF64x2Reg, 0x4e60_cc00_u32), // fmla vd.2d, va.2d, vb.2d
                _ => unreachable!(),
            };
            check_alt(physical, alternative, fam)?;
            let &[a_id, b_id, c_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let first = resolve_vec(physical, a_id)?;
            let second = resolve_vec(physical, b_id)?;
            let third = resolve_vec(physical, c_id)?;
            let destination = resolve_vec(physical, dst_id)?;
            let words = emit_ternary_acc(acc_op, first, second, third, destination);
            Ok(make_encoded_bytes(
                words.into_bytes(),
                operands,
                vec![0, 1, 2],
                vec![3],
                ScratchRegisters::vectors(28, 4),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedConvertF16x8ToF32x8Reg => {
            check_alt(physical, alternative, Fam::PackedConvertF16x8ToF32x8Reg)?;
            let &[source, low, high] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source = resolve_vec(physical, source)?;
            let low = resolve_vec(physical, low)?;
            let high = resolve_vec(physical, high)?;
            if low == high {
                return Err(Error::EncodedFormMismatch);
            }
            // Both instructions read the same Q register. Write an overlapping
            // result last so the other conversion sees the original lanes.
            let widen_low = neon_rr(0x0e21_7800, low, source);
            let widen_high = neon_rr(0x4e21_7800, high, source);
            let (first, second) = if low == source {
                (widen_high, widen_low)
            } else {
                (widen_low, widen_high)
            };
            // The common zero-control path takes one branch straight to
            // the pair. Only the nonzero path changes and restores FPCR.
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
            Ok(make_encoded(
                &words,
                operands,
                vec![0],
                vec![1, 2],
                ScratchRegisters::X9,
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedConvertF16x4ToF32x4Reg | Kind::PackedConvertF32x4ToF16x4Reg => {
            let widen = kind == Kind::PackedConvertF16x4ToF32x4Reg;
            let family = if widen {
                Fam::PackedConvertF16x4ToF32x4Reg
            } else {
                Fam::PackedConvertF32x4ToF16x4Reg
            };
            check_alt(physical, alternative, family)?;
            let &[source, destination] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source = resolve_vec(physical, source)?;
            let destination = resolve_vec(physical, destination)?;
            let conversion = if widen { 0x0e21_7800 } else { 0x0e21_6800 };
            let words = [
                0xd53b_4409, // mrs x9, fpcr
                0xd51b_441f, // msr fpcr, xzr: IEEE half, nearest-even, no flushing
                neon_rr(conversion, destination, source),
                0xd51b_4409, // msr fpcr, x9
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0],
                vec![1],
                ScratchRegisters::X9,
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedUsdotAddU8I8x16ToI32x4Reg => {
            check_alt(physical, alternative, Fam::PackedUsdotAddU8I8x16ToI32x4Reg)?;
            let &[a_id, b_id, acc_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let first = resolve_vec(physical, a_id)?;
            let second = resolve_vec(physical, b_id)?;
            let accumulator = resolve_vec(physical, acc_id)?;
            let destination = resolve_vec(physical, dst_id)?;
            let mut free =
                (26..=31).filter(|candidate| ![first, second, accumulator].contains(candidate));
            let scratch = std::array::from_fn(|_| free.next().expect("three scratch registers"));
            let words = super::mixed_dot_words(first, second, accumulator, destination, scratch);
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2],
                vec![3],
                ScratchRegisters::vectors(26, 6),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedUdotAddU8x16ToU32x4Reg | Kind::PackedSdotAddI8x16ToI32x4Reg => {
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
            let &[a_id, b_id, c_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let first = resolve_vec(physical, a_id)?;
            let second = resolve_vec(physical, b_id)?;
            let third = resolve_vec(physical, c_id)?;
            let destination = resolve_vec(physical, dst_id)?;
            if alternative.variant == 0 {
                // DotProd hardware path (`macos_arm64`): udot.4s / sdot.4s
                let acc_op = if signed {
                    0x4e80_9400_u32
                } else {
                    0x6e80_9400_u32
                };
                let words = emit_ternary_acc(acc_op, first, second, third, destination);
                Ok(make_encoded_bytes(
                    words.into_bytes(),
                    operands,
                    vec![0, 1, 2],
                    vec![3],
                    ScratchRegisters::vectors(28, 4),
                    MemEff::NoneV1,
                    Trap::NeverV1,
                ))
            } else {
                // Baseline ARMv8.0-A NEON fallback (`linux_arm64`/`windows_arm64`):
                // Pick two scratch registers from q27..=q31 disjoint from {a, b, c}.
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
                    neon_rrr(mull_lo, t0, first, second), // {u,s}mull.8h  vt0, va, vb
                    neon_rrr(mull_hi, t1, first, second), // {u,s}mull2.8h vt1, va, vb
                    neon_rr(addlp, t0, t0),               // {u,s}addlp.4s vt0, vt0
                    neon_rr(addlp, t1, t1),               // {u,s}addlp.4s vt1, vt1
                    neon_rrr(0x4ea0_bc00, t0, t0, t1),    // addp.4s      vt0, vt0, vt1
                    neon_rrr(0x4ea0_8400, destination, third, t0), // add.4s        vd, vc, vt0
                ];
                Ok(make_encoded(
                    &words,
                    operands,
                    vec![0, 1, 2],
                    vec![3],
                    ScratchRegisters::vectors(27, 5),
                    MemEff::NoneV1,
                    Trap::NeverV1,
                ))
            }
        }
        Kind::PackedBitSelectF32x4Reg | Kind::PackedBitSelectI16x8Reg => {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let fam = match kind {
                Kind::PackedBitSelectF32x4Reg => Fam::PackedBitSelectF32x4Reg,
                _ => Fam::PackedBitSelectI16x8Reg,
            };
            check_alt(physical, alternative, fam)?;
            let &[m_id, t_id, f_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let mask = resolve_vec(physical, m_id)?;
            let when_true = resolve_vec(physical, t_id)?;
            let when_false = resolve_vec(physical, f_id)?;
            let destination = resolve_vec(physical, dst_id)?;
            let mut words = enc::WordBuf::<2>::new();
            if destination == mask {
                // bsl vd.16b, vt.16b, vf.16b: (vd & vt) | (~vd & vf)
                words.push(neon_rrr(0x6e60_1c00, destination, when_true, when_false));
            } else if destination == when_false {
                // bit vd.16b, vt.16b, vm.16b: (vm & vt) | (~vm & vd)
                words.push(neon_rrr(0x6ea0_1c00, destination, when_true, mask));
            } else if destination == when_true {
                // bif vd.16b, vf.16b, vm.16b: (vm & vd) | (~vm & vf)
                words.push(neon_rrr(0x6ee0_1c00, destination, when_false, mask));
            } else {
                words.push(neon_rrr(0x4ea0_1c00, destination, mask, mask)); // mov vd.16b, vm.16b
                words.push(neon_rrr(0x6e60_1c00, destination, when_true, when_false)); // bsl vd.16b, vt.16b, vf.16b
            }
            Ok(make_encoded_bytes(
                words.into_bytes(),
                operands,
                vec![0, 1, 2],
                vec![3],
                ScratchRegisters::vectors(0, 0),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg { count } => {
            check_alt(
                physical,
                alternative,
                Fam::PackedRoundingShiftRightNarrowI32x4PairToI16x8Reg,
            )?;
            if count == 0 || count > 16 {
                return Err(Error::EncodedFormMismatch);
            }
            let &[left_id, right_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let left = resolve_vec(physical, left_id)?;
            let right = resolve_vec(physical, right_id)?;
            let destination = resolve_vec(physical, dst_id)?;
            let imm = u32::from(32 - count) << 16;
            let words = encode_pair_narrow_reg(
                left,
                right,
                destination,
                |destination, source| {
                    0x0f00_9c00 | imm | (u32::from(source) << 5) | u32::from(destination)
                },
                |destination, source| {
                    0x4f00_9c00 | imm | (u32::from(source) << 5) | u32::from(destination)
                },
            );
            Ok(make_encoded_bytes(
                words.into_bytes(),
                operands,
                vec![0, 1],
                vec![2],
                ScratchRegisters::vectors(30, 2),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg { count }
        | Kind::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg { count } => {
            let (family, lo_opcode, hi_opcode) = if matches!(
                kind,
                Kind::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg { .. }
            ) {
                (
                    Fam::PackedRoundingShiftRightNarrowI16x8PairToU8x16UnsignedSaturatingReg,
                    0x2f00_8c00_u32,
                    0x6f00_8c00_u32,
                )
            } else {
                (
                    Fam::PackedShiftRightNarrowPairI16x8ToU8x16UnsignedSaturatingReg,
                    0x2f00_8400_u32,
                    0x6f00_8400_u32,
                )
            };
            check_alt(physical, alternative, family)?;
            if count == 0 || count > 8 {
                return Err(Error::EncodedFormMismatch);
            }
            let &[left_id, right_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let left = resolve_vec(physical, left_id)?;
            let right = resolve_vec(physical, right_id)?;
            let destination = resolve_vec(physical, dst_id)?;
            let imm = u32::from(16 - count) << 16;
            let words = encode_pair_narrow_reg(
                left,
                right,
                destination,
                |destination, source| {
                    lo_opcode | imm | (u32::from(source) << 5) | u32::from(destination)
                },
                |destination, source| {
                    hi_opcode | imm | (u32::from(source) << 5) | u32::from(destination)
                },
            );
            Ok(make_encoded_bytes(
                words.into_bytes(),
                operands,
                vec![0, 1],
                vec![2],
                ScratchRegisters::vectors(30, 2),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedMulHighI16x8 | Kind::PackedMulHighU16x8 | Kind::PackedMulAddWordsToI32x4 => {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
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
                _ => unreachable!(),
            };
            check_alt(physical, alternative, fam)?;
            let [left, right, destination] = resolve_exact_gprs::<3>(physical, operands)?;
            let words = [
                0x3dc0_0000 | (u32::from(left) << 5),
                0x3dc0_0001 | (u32::from(right) << 5),
                neon_rrr(lo_op, 2, 0, 1),
                neon_rrr(hi_op, 3, 0, 1),
                neon_rrr(combine_op, 0, 2, 3),
                0x3d80_0000 | (u32::from(destination) << 5),
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2],
                vec![],
                ScratchRegisters::vectors(0, 4),
                MemEff::PackedBinary16BytesV1 {
                    left_pointer_operand: 0,
                    right_pointer_operand: 1,
                    destination_pointer_operand: 2,
                },
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedMulHighI16x8Reg
        | Kind::PackedMulHighU16x8Reg
        | Kind::PackedMulAddWordsToI32x4Reg => {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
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
                _ => unreachable!(),
            };
            check_alt(physical, alternative, fam)?;
            let &[lhs_id, rhs_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let left = resolve_vec(physical, lhs_id)?;
            let right = resolve_vec(physical, rhs_id)?;
            let destination = resolve_vec(physical, dst_id)?;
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
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                ScratchRegisters::vectors(28, 4),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedMulAddBytesU8I8SatToI16x8 => {
            check_alt(physical, alternative, Fam::PackedMulAddBytesU8I8SatToI16x8)?;
            let [left, right, destination] = resolve_exact_gprs::<3>(physical, operands)?;
            let words = [
                0x3dc0_0000 | (u32::from(left) << 5),        // ldr q0, [left]
                0x3dc0_0001 | (u32::from(right) << 5),       // ldr q1, [right]
                neon_rr(0x2f08_a400, 2, 0),                  // uxtl  v2.8h, v0.8b
                neon_rr(0x0f08_a400, 3, 1),                  // sxtl  v3.8h, v1.8b
                neon_rrr(0x4e60_9c00, 2, 2, 3),              // mul   v2.8h, v2.8h, v3.8h
                neon_rr(0x6f08_a400, 3, 0),                  // uxtl2 v3.8h, v0.16b
                neon_rr(0x4f08_a400, 0, 1),                  // sxtl2 v0.8h, v1.16b
                neon_rrr(0x4e60_9c00, 3, 3, 0),              // mul   v3.8h, v3.8h, v0.8h
                neon_rrr(0x4e40_1800, 0, 2, 3),              // uzp1  v0.8h, v2.8h, v3.8h
                neon_rrr(0x4e40_5800, 1, 2, 3),              // uzp2  v1.8h, v2.8h, v3.8h
                neon_rrr(0x4e60_0c00, 0, 0, 1),              // sqadd v0.8h, v0.8h, v1.8h
                0x3d80_0000 | (u32::from(destination) << 5), // str q0, [dst]
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2],
                vec![],
                ScratchRegisters::vectors(0, 4),
                MemEff::PackedBinary16BytesV1 {
                    left_pointer_operand: 0,
                    right_pointer_operand: 1,
                    destination_pointer_operand: 2,
                },
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedMulAddBytesU8I8SatToI16x8Reg => {
            check_alt(
                physical,
                alternative,
                Fam::PackedMulAddBytesU8I8SatToI16x8Reg,
            )?;
            let &[lhs_id, rhs_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let left = resolve_vec(physical, lhs_id)?;
            let right = resolve_vec(physical, rhs_id)?;
            let destination = resolve_vec(physical, dst_id)?;
            let mut scratches = [28u8, 29, 30, 31]
                .into_iter()
                .filter(|&reg| reg != left && reg != right);
            let t1 = scratches
                .next()
                .expect("4 scratches minus at most 2 inputs");
            let t2 = scratches
                .next()
                .expect("4 scratches minus at most 2 inputs");
            // When both l and r occupy distinct scratch regs in q28..q31, l is last read by
            // `uxtl2 t2.8h, l.16b` and is declared clobbered, so reusing l as t3 is safe and
            // distinct from r, t1, and t2.
            let t3 = scratches.next().unwrap_or(left);
            let words = [
                neon_rr(0x2f08_a400, t1, left),             // uxtl  t1.8h, l.8b
                neon_rr(0x0f08_a400, t2, right),            // sxtl  t2.8h, r.8b
                neon_rrr(0x4e60_9c00, t1, t1, t2),          // mul   t1.8h, t1.8h, t2.8h
                neon_rr(0x6f08_a400, t2, left),             // uxtl2 t2.8h, l.16b (last read of l)
                neon_rr(0x4f08_a400, t3, right),            // sxtl2 t3.8h, r.16b (last read of r)
                neon_rrr(0x4e60_9c00, t2, t2, t3),          // mul   t2.8h, t2.8h, t3.8h
                neon_rrr(0x4e40_1800, t3, t1, t2),          // uzp1  t3.8h, t1.8h, t2.8h
                neon_rrr(0x4e40_5800, t2, t1, t2),          // uzp2  t2.8h, t1.8h, t2.8h
                neon_rrr(0x4e60_0c00, destination, t3, t2), // sqadd d.8h,  t3.8h, t2.8h
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                ScratchRegisters::vectors(28, 4),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedPackI32x4PairToI16x8SaturatingReg => {
            check_alt(
                physical,
                alternative,
                Fam::PackedPackI32x4PairToI16x8SaturatingReg,
            )?;
            let &[left_id, right_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let left = resolve_vec(physical, left_id)?;
            let right = resolve_vec(physical, right_id)?;
            let destination = resolve_vec(physical, dst_id)?;
            let words = encode_pair_narrow_reg(
                left,
                right,
                destination,
                |destination, source| neon_rr(0x0e61_4800, destination, source),
                |destination, source| neon_rr(0x4e61_4800, destination, source),
            );
            Ok(make_encoded_bytes(
                words.into_bytes(),
                operands,
                vec![0, 1],
                vec![2],
                ScratchRegisters::vectors(30, 2),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedUdotU8x16ToU32x4Reg => {
            check_alt(physical, alternative, Fam::PackedUdotU8x16ToU32x4Reg)?;
            let &[lhs_id, rhs_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let left = resolve_vec(physical, lhs_id)?;
            let right = resolve_vec(physical, rhs_id)?;
            let destination = resolve_vec(physical, dst_id)?;
            let words = [
                0x4f00_0400 | u32::from(destination), // movi.4s vd, #0
                neon_rrr(0x6e80_9400, destination, left, right), // udot.4s vd, vl, vr
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                ScratchRegisters::vectors(0, 0),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedClmulStepU64x2Reg => {
            check_alt(physical, alternative, Fam::PackedClmulStepU64x2Reg)?;
            let &[left_operand, right_operand, destination_operand] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let left_register = resolve_vec(physical, left_operand)?;
            let right_register = resolve_vec(physical, right_operand)?;
            let destination_register = resolve_vec(physical, destination_operand)?;
            // Pick a scratch register in `v16..v23` seeded by `left_register & 7` so
            // back-to-back steps on distinct lanes avoid WAR stalls, while skipping
            // any register aliased by `left_register`, `right_register`, or `destination_register`.
            let scratch_register = pick_clmul_scratch_register(
                left_register,
                &[left_register, right_register, destination_register],
            )?;
            let words = [
                neon_rrr(0x0ee0_e000, scratch_register, left_register, right_register), // pmull.1q  v_scratch, v_left, v_right
                neon_rrr(
                    0x4ee0_e000,
                    destination_register,
                    left_register,
                    right_register,
                ), // pmull2.1q v_dst, v_left, v_right
                neon_rrr(
                    0x6e20_1c00,
                    destination_register,
                    destination_register,
                    scratch_register,
                ), // eor.16b   v_dst, v_dst, v_scratch
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                ScratchRegisters::vectors(16, 8),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedClmulXorU64x2Reg => {
            check_alt(physical, alternative, Fam::PackedClmulXorU64x2Reg)?;
            let &[
                left_operand,
                right_operand,
                xor_operand,
                destination_operand,
            ] = operands
            else {
                return Err(Error::OperandCountMismatch);
            };
            let left_register = resolve_vec(physical, left_operand)?;
            let right_register = resolve_vec(physical, right_operand)?;
            let xor_register = resolve_vec(physical, xor_operand)?;
            let destination_register = resolve_vec(physical, destination_operand)?;
            // Pick scratch register(s) in `v16..v23` distinct from all live operands.
            // When `destination_register == xor_register`, `pmull2` must not clobber
            // `xor_register` before `eor3` reads it, so stage the high product in a second scratch.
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
                ), // pmull.1q  v_low, v_left, v_right
                neon_rrr(
                    0x4ee0_e000,
                    high_product_register,
                    left_register,
                    right_register,
                ), // pmull2.1q v_high, v_left, v_right
                eor3_word, // eor3.16b  v_dst, v_high, v_low, v_xor
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1, 2],
                vec![3],
                ScratchRegisters::vectors(16, 8),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedShuffleI16x8Reg { lanes } => {
            let pattern = Fast::from_lanes(lanes).ok_or(Error::EncodedFormMismatch)?;
            check_alt(physical, alternative, Fam::PackedShuffleI16x8Reg)?;
            let &[lhs_id, rhs_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let left = resolve_vec(physical, lhs_id)?;
            let right = resolve_vec(physical, rhs_id)?;
            let destination = resolve_vec(physical, dst_id)?;
            let mut words = enc::WordBuf::<4>::new();
            append_fast_shuffle(&mut words, pattern, destination, left, right);
            Ok(make_encoded_bytes(
                words.into_bytes(),
                operands,
                vec![0, 1],
                vec![2],
                ScratchRegisters::vectors(0, 0),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedNarrowPairI16x8ToU8x16SaturatingReg => {
            check_alt(
                physical,
                alternative,
                Fam::PackedNarrowPairI16x8ToU8x16SaturatingReg,
            )?;
            let &[lhs_id, rhs_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let left = resolve_vec(physical, lhs_id)?;
            let right = resolve_vec(physical, rhs_id)?;
            let destination = resolve_vec(physical, dst_id)?;
            let words = encode_pair_narrow_reg(
                left,
                right,
                destination,
                |destination, source| neon_rr(0x2e21_2800, destination, source),
                |destination, source| neon_rr(0x6e21_2800, destination, source),
            );
            Ok(make_encoded_bytes(
                words.into_bytes(),
                operands,
                vec![0, 1],
                vec![2],
                ScratchRegisters::vectors(30, 2),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedShiftLeftBytesU8x16Reg { count }
        | Kind::PackedShiftRightBytesU8x16Reg { count } => {
            if count >= 16 {
                return Err(Error::EncodedFormMismatch);
            }
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let (family, is_left) = match kind {
                Kind::PackedShiftLeftBytesU8x16Reg { .. } => {
                    (Fam::PackedShiftLeftBytesU8x16Reg, true)
                }
                _ => (Fam::PackedShiftRightBytesU8x16Reg, false),
            };
            check_alt(physical, alternative, family)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source = resolve_vec(physical, src_id)?;
            let destination = resolve_vec(physical, dst_id)?;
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
            Ok(make_encoded(
                &words,
                operands,
                vec![0],
                vec![1],
                ScratchRegisters::vectors(30, 2),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedShuffleU32x4Reg { control } => {
            check_alt(physical, alternative, Fam::PackedShuffleU32x4Reg)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source = resolve_vec(physical, src_id)?;
            let destination = resolve_vec(physical, dst_id)?;
            if destination == source {
                return Err(Error::EncodedFormMismatch);
            }
            let mut words = enc::WordBuf::<4>::new();
            append_shuffle_u32x4(&mut words, destination, source, control);
            Ok(make_encoded_bytes(
                words.into_bytes(),
                operands,
                vec![0],
                vec![1],
                ScratchRegisters::vectors(0, 0),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedWidenDupU8x4ToI16x8Reg => {
            check_alt(physical, alternative, Fam::PackedWidenDupU8x4ToI16x8Reg)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source = resolve_vec(physical, src_id)?;
            let destination = resolve_vec(physical, dst_id)?;
            let words = [
                neon_rrr(0x0e00_3800, destination, source, source), // zip1.8b vd, vs, vs
                neon_rr(0x2f08_a400, destination, destination),     // ushll.8h vd, vd, #0
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0],
                vec![1],
                ScratchRegisters::vectors(0, 0),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedAbsI16x8Reg
        | Kind::PackedAbsI8x16Reg
        | Kind::PackedAbsI32x4Reg
        | Kind::PackedSqrtF32x4Reg
        | Kind::PackedNegF32x4Reg
        | Kind::PackedSqrtF64x2Reg
        | Kind::PackedConvertI32x4ToF32x4Reg
        | Kind::PackedConvertF32x4ToI32x4SaturatingReg
        | Kind::PackedShiftRightArithmeticI16x8Reg { .. }
        | Kind::PackedShiftRightArithmeticI32x4Reg { .. }
        | Kind::PackedRoundingShiftRightArithmeticI32x4Reg { .. }
        | Kind::PackedShiftLeftU32x4Reg { .. }
        | Kind::PackedShiftRightLogicalU32x4Reg { .. }
        | Kind::PackedShiftLeftI16x8Reg { .. }
        | Kind::PackedShiftRightLogicalI16x8Reg { .. }
        | Kind::PackedShiftLeftU64x2Reg { .. }
        | Kind::PackedShiftRightLogicalU64x2Reg { .. }
        | Kind::PackedWidenU8x8ToI16x8Reg
        | Kind::PackedWidenHighU8x16ToI16x8Reg
        | Kind::PackedWidenI16x4ToI32x4Reg
        | Kind::PackedWidenLowI16x8ToI32x4Reg
        | Kind::PackedWidenHighI16x8ToI32x4Reg
        | Kind::PackedNarrowI16x8ToU8x8SaturatingReg
        | Kind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
        | Kind::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { .. }
        | Kind::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. }
        | Kind::PackedAbsF32x4Reg
        | Kind::PackedAbsF64x2Reg
        | Kind::PackedNegF64x2Reg
        | Kind::PackedNarrowI32x4ToI16x4SaturatingReg
        | Kind::PackedNarrowI32x4ToI16x4WrappingReg => {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let family = match kind {
                Kind::PackedAbsI16x8Reg => Fam::PackedAbsI16x8Reg,
                Kind::PackedAbsI8x16Reg => Fam::PackedAbsI8x16Reg,
                Kind::PackedAbsI32x4Reg => Fam::PackedAbsI32x4Reg,
                Kind::PackedSqrtF32x4Reg => Fam::PackedSqrtF32x4Reg,
                Kind::PackedNegF32x4Reg => Fam::PackedNegF32x4Reg,
                Kind::PackedSqrtF64x2Reg => Fam::PackedSqrtF64x2Reg,
                Kind::PackedConvertI32x4ToF32x4Reg => Fam::PackedConvertI32x4ToF32x4Reg,
                Kind::PackedConvertF32x4ToI32x4SaturatingReg => {
                    Fam::PackedConvertF32x4ToI32x4SaturatingReg
                }
                Kind::PackedShiftRightArithmeticI16x8Reg { .. } => {
                    Fam::PackedShiftRightArithmeticI16x8Reg
                }
                Kind::PackedShiftRightArithmeticI32x4Reg { .. } => {
                    Fam::PackedShiftRightArithmeticI32x4Reg
                }
                Kind::PackedRoundingShiftRightArithmeticI32x4Reg { .. } => {
                    Fam::PackedRoundingShiftRightArithmeticI32x4Reg
                }
                Kind::PackedShiftLeftU32x4Reg { .. } => Fam::PackedShiftLeftU32x4Reg,
                Kind::PackedShiftRightLogicalU32x4Reg { .. } => {
                    Fam::PackedShiftRightLogicalU32x4Reg
                }
                Kind::PackedShiftLeftI16x8Reg { .. } => Fam::PackedShiftLeftI16x8Reg,
                Kind::PackedShiftRightLogicalI16x8Reg { .. } => {
                    Fam::PackedShiftRightLogicalI16x8Reg
                }
                Kind::PackedShiftLeftU64x2Reg { .. } => Fam::PackedShiftLeftU64x2Reg,
                Kind::PackedShiftRightLogicalU64x2Reg { .. } => {
                    Fam::PackedShiftRightLogicalU64x2Reg
                }
                Kind::PackedWidenU8x8ToI16x8Reg => Fam::PackedWidenU8x8ToI16x8Reg,
                Kind::PackedWidenHighU8x16ToI16x8Reg => Fam::PackedWidenHighU8x16ToI16x8Reg,
                Kind::PackedWidenI16x4ToI32x4Reg => Fam::PackedWidenI16x4ToI32x4Reg,
                Kind::PackedWidenLowI16x8ToI32x4Reg => Fam::PackedWidenLowI16x8ToI32x4Reg,
                Kind::PackedWidenHighI16x8ToI32x4Reg => Fam::PackedWidenHighI16x8ToI32x4Reg,
                Kind::PackedNarrowI16x8ToU8x8SaturatingReg => {
                    Fam::PackedNarrowI16x8ToU8x8SaturatingReg
                }
                Kind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. } => {
                    Fam::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg
                }
                Kind::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { .. } => {
                    Fam::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg
                }
                Kind::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { .. } => {
                    Fam::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg
                }
                Kind::PackedAbsF32x4Reg => Fam::PackedAbsF32x4Reg,
                Kind::PackedAbsF64x2Reg => Fam::PackedAbsF64x2Reg,
                Kind::PackedNegF64x2Reg => Fam::PackedNegF64x2Reg,
                Kind::PackedNarrowI32x4ToI16x4WrappingReg => {
                    Fam::PackedNarrowI32x4ToI16x4WrappingReg
                }
                _ => Fam::PackedNarrowI32x4ToI16x4SaturatingReg,
            };
            check_alt(physical, alternative, family)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source = resolve_vec(physical, src_id)?;
            let destination = resolve_vec(physical, dst_id)?;
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let word = match kind {
                Kind::PackedAbsI16x8Reg => neon_rr(0x4e60_b800, destination, source),
                Kind::PackedAbsI8x16Reg => neon_rr(0x4e20_b800, destination, source),
                Kind::PackedAbsI32x4Reg => neon_rr(0x4ea0_b800, destination, source),
                Kind::PackedSqrtF32x4Reg => neon_rr(0x6ea1_f800, destination, source),
                Kind::PackedNegF32x4Reg => neon_rr(0x6ea0_f800, destination, source),
                Kind::PackedSqrtF64x2Reg => neon_rr(0x6ee1_f800, destination, source),
                // scvtf v(d).4s, v(s).4s
                Kind::PackedConvertI32x4ToF32x4Reg => neon_rr(0x4e21_d800, destination, source),
                // fcvtzs v(d).4s, v(s).4s
                Kind::PackedConvertF32x4ToI32x4SaturatingReg => {
                    neon_rr(0x4ea1_b800, destination, source)
                }
                Kind::PackedShiftRightArithmeticI16x8Reg { count } => {
                    if count >= 16 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    if count == 0 {
                        // orr v(d).16b, v(s).16b, v(s).16b (mov v(d).16b, v(s).16b)
                        neon_rrr(0x4ea0_1c00, destination, source, source)
                    } else {
                        // sshr v(d).8h, v(s).8h, #count
                        0x4f10_0400
                            | (u32::from(16 - count) << 16)
                            | (u32::from(source) << 5)
                            | u32::from(destination)
                    }
                }
                Kind::PackedShiftRightArithmeticI32x4Reg { count } => {
                    if count >= 32 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    if count == 0 {
                        neon_rrr(0x4ea0_1c00, destination, source, source)
                    } else {
                        // sshr v(d).4s, v(s).4s, #count
                        0x4f20_0400
                            | (u32::from(32 - count) << 16)
                            | (u32::from(source) << 5)
                            | u32::from(destination)
                    }
                }
                Kind::PackedShiftLeftU32x4Reg { count } => {
                    if count >= 32 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    if count == 0 {
                        // mov v(d).16b, v(s).16b
                        neon_rrr(0x4ea0_1c00, destination, source, source)
                    } else {
                        // shl v(d).4s, v(s).4s, #count
                        0x4f20_5400
                            | (u32::from(count) << 16)
                            | (u32::from(source) << 5)
                            | u32::from(destination)
                    }
                }
                Kind::PackedShiftRightLogicalU32x4Reg { count } => {
                    if count >= 32 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    if count == 0 {
                        // mov v(d).16b, v(s).16b
                        neon_rrr(0x4ea0_1c00, destination, source, source)
                    } else {
                        // ushr v(d).4s, v(s).4s, #count
                        0x6f20_0400
                            | (u32::from(32 - count) << 16)
                            | (u32::from(source) << 5)
                            | u32::from(destination)
                    }
                }
                Kind::PackedShiftLeftI16x8Reg { count } => {
                    if count >= 16 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    if count == 0 {
                        neon_rrr(0x4ea0_1c00, destination, source, source)
                    } else {
                        // shl v(d).8h, v(s).8h, #count
                        0x4f10_5400
                            | (u32::from(count) << 16)
                            | (u32::from(source) << 5)
                            | u32::from(destination)
                    }
                }
                Kind::PackedShiftRightLogicalI16x8Reg { count } => {
                    if count >= 16 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    if count == 0 {
                        neon_rrr(0x4ea0_1c00, destination, source, source)
                    } else {
                        // ushr v(d).8h, v(s).8h, #count
                        0x6f10_0400
                            | (u32::from(16 - count) << 16)
                            | (u32::from(source) << 5)
                            | u32::from(destination)
                    }
                }
                Kind::PackedShiftLeftU64x2Reg { count } => {
                    if count >= 64 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    if count == 0 {
                        neon_rrr(0x4ea0_1c00, destination, source, source)
                    } else {
                        // shl v(d).2d, v(s).2d, #count
                        0x4f40_5400
                            | (u32::from(count) << 16)
                            | (u32::from(source) << 5)
                            | u32::from(destination)
                    }
                }
                Kind::PackedShiftRightLogicalU64x2Reg { count } => {
                    if count >= 64 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    if count == 0 {
                        neon_rrr(0x4ea0_1c00, destination, source, source)
                    } else {
                        // ushr v(d).2d, v(s).2d, #count
                        0x6f40_0400
                            | (u32::from(64 - count) << 16)
                            | (u32::from(source) << 5)
                            | u32::from(destination)
                    }
                }
                Kind::PackedRoundingShiftRightArithmeticI32x4Reg { count } => {
                    if count >= 32 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    if count == 0 {
                        neon_rrr(0x4ea0_1c00, destination, source, source)
                    } else {
                        // srshr v(d).4s, v(s).4s, #count
                        0x4f20_2400
                            | (u32::from(32 - count) << 16)
                            | (u32::from(source) << 5)
                            | u32::from(destination)
                    }
                }
                Kind::PackedWidenU8x8ToI16x8Reg => neon_rr(0x2f08_a400, destination, source),
                Kind::PackedWidenHighU8x16ToI16x8Reg => neon_rr(0x6f08_a400, destination, source),
                Kind::PackedWidenI16x4ToI32x4Reg | Kind::PackedWidenLowI16x8ToI32x4Reg => {
                    neon_rr(0x0f10_a400, destination, source)
                }
                Kind::PackedWidenHighI16x8ToI32x4Reg => neon_rr(0x4f10_a400, destination, source),
                Kind::PackedNarrowI16x8ToU8x8SaturatingReg => {
                    neon_rr(0x2e21_2800, destination, source)
                }
                Kind::PackedShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { count } => {
                    if count == 0 || count > 8 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    // sqshrun v(d).8b, v(s).8h, #count
                    0x2f00_8400
                        | (u32::from(16 - count) << 16)
                        | (u32::from(source) << 5)
                        | u32::from(destination)
                }
                Kind::PackedRoundingShiftRightNarrowU16x8ToU8x8UnsignedSaturatingReg { count } => {
                    if count > 8 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    if count == 0 {
                        // uqxtn v(d).8b, v(s).8h
                        neon_rr(0x2e21_4800, destination, source)
                    } else {
                        // uqrshrn v(d).8b, v(s).8h, #count
                        0x2f00_9c00
                            | (u32::from(16 - count) << 16)
                            | (u32::from(source) << 5)
                            | u32::from(destination)
                    }
                }
                Kind::PackedRoundingShiftRightNarrowI16x8ToU8x8UnsignedSaturatingReg { count } => {
                    if count > 8 {
                        return Err(Error::EncodedFormMismatch);
                    }
                    if count == 0 {
                        // sqxtun v(d).8b, v(s).8h
                        neon_rr(0x2e21_2800, destination, source)
                    } else {
                        // sqrshrun v(d).8b, v(s).8h, #count
                        0x2f00_8c00
                            | (u32::from(16 - count) << 16)
                            | (u32::from(source) << 5)
                            | u32::from(destination)
                    }
                }
                // fabs v(d).4s, v(s).4s
                Kind::PackedAbsF32x4Reg => neon_rr(0x4ea0_f800, destination, source),
                // fabs v(d).2d, v(s).2d
                Kind::PackedAbsF64x2Reg => neon_rr(0x4ee0_f800, destination, source),
                // fneg v(d).2d, v(s).2d
                Kind::PackedNegF64x2Reg => neon_rr(0x6ee0_f800, destination, source),
                Kind::PackedNarrowI32x4ToI16x4SaturatingReg => {
                    neon_rr(0x0e61_4800, destination, source)
                }
                // XTN copies the low half of each word without clamping.
                Kind::PackedNarrowI32x4ToI16x4WrappingReg => {
                    neon_rr(0x0e61_2800, destination, source)
                }
                _ => unreachable!(),
            };
            Ok(make_encoded(
                &[word],
                operands,
                vec![0],
                vec![1],
                ScratchRegisters::vectors(0, 0),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedReduceIntReg { op: reduce_op } => {
            use selected_instructions::PackedIntReduceOp as R;
            check_alt(physical, alternative, Fam::PackedReduceIntReg)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source = resolve_vec(physical, src_id)?;
            let destination = resolve_gpr(physical, dst_id)?;
            let (reduce_base, extract_base) = match reduce_op {
                R::AddU8x16 => (0x4e31_b800_u32, 0x0e01_3c00_u32), // addv b31, vs.16b; umov wd, v31.b[0]
                R::MinU8x16 => (0x6e31_a800_u32, 0x0e01_3c00_u32), // uminv b31, vs.16b
                R::MaxU8x16 => (0x6e30_a800_u32, 0x0e01_3c00_u32), // umaxv b31, vs.16b
                R::AddI16x8 => (0x4e71_b800_u32, 0x0e02_3c00_u32), // addv h31, vs.8h; umov wd, v31.h[0]
                R::MinI16x8 => (0x4e71_a800_u32, 0x0e02_3c00_u32), // sminv h31, vs.8h
                R::MaxI16x8 => (0x4e70_a800_u32, 0x0e02_3c00_u32), // smaxv h31, vs.8h
                R::MinU16x8 => (0x6e71_a800_u32, 0x0e02_3c00_u32), // uminv h31, vs.8h
                R::MaxU16x8 => (0x6e70_a800_u32, 0x0e02_3c00_u32), // umaxv h31, vs.8h
                R::WidenAddU16x8 => (0x6e70_3800_u32, 0x1e26_0000_u32), // uaddlv s31, vs.8h; fmov wd, s31
                R::SseAddI32x4 => return Err(Error::EncodedFormMismatch),
                R::AddI32x4 => (0x4eb1_b800_u32, 0x1e26_0000_u32), // addv s31, vs.4s; fmov wd, s31
                R::MinI32x4 => (0x4eb1_a800_u32, 0x1e26_0000_u32), // sminv s31, vs.4s
                R::MaxI32x4 => (0x4eb0_a800_u32, 0x1e26_0000_u32), // smaxv s31, vs.4s
                R::MinU32x4 => (0x6eb1_a800_u32, 0x1e26_0000_u32), // uminv s31, vs.4s
                R::MaxU32x4 => (0x6eb0_a800_u32, 0x1e26_0000_u32), // umaxv s31, vs.4s
            };
            let words = [
                neon_rr(reduce_base, 31, source),
                neon_rr(extract_base, destination, 31),
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0],
                vec![1],
                ScratchRegisters::vectors(31, 1),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedReduceFloatReg { op: reduce_op } => {
            use selected_instructions::PackedFloatReduceOp as R;
            check_alt(physical, alternative, Fam::PackedReduceFloatReg)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source = resolve_vec(physical, src_id)?;
            let destination = resolve_vec(physical, dst_id)?;
            let mut words = enc::WordBuf::<2>::new();
            match reduce_op {
                // faddp vd.4s, vs.4s, vs.4s; faddp sd, vd.2s
                R::SumF32x4 => {
                    words.push(neon_rrr(0x6e20_d400, destination, source, source));
                    words.push(neon_rr(0x7e30_d800, destination, destination));
                }
                // fminnmv sd, vs.4s
                R::MinF32x4 => words.push(neon_rr(0x6eb0_c800, destination, source)),
                // fmaxnmv sd, vs.4s
                R::MaxF32x4 => words.push(neon_rr(0x6e30_c800, destination, source)),
                // faddp dd, vs.2d
                R::SumF64x2 => words.push(neon_rr(0x7e70_d800, destination, source)),
                // fminnmp dd, vs.2d
                R::MinF64x2 => words.push(neon_rr(0x7ef0_c800, destination, source)),
                // fmaxnmp dd, vs.2d
                R::MaxF64x2 => words.push(neon_rr(0x7e70_c800, destination, source)),
            }
            Ok(make_encoded_bytes(
                words.into_bytes(),
                operands,
                vec![0],
                vec![1],
                ScratchRegisters::vectors(0, 0),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedCopy128Reg => {
            check_alt(physical, alternative, Fam::PackedCopy128Reg)?;
            let &[src_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let source = resolve_vec(physical, src_id)?;
            let destination = resolve_vec(physical, dst_id)?;
            let word = neon_rrr(0x4ea0_1c00, destination, source, source);
            let words: &[u32] = if destination == source { &[] } else { &[word] };
            Ok(make_encoded(
                words,
                operands,
                vec![0],
                vec![1],
                ScratchRegisters::vectors(0, 0),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedConcatU8x8Reg => {
            check_alt(physical, alternative, Fam::PackedConcatU8x8Reg)?;
            let &[lo_id, hi_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let low_input = resolve_vec(physical, lo_id)?;
            let high_input = resolve_vec(physical, hi_id)?;
            let destination = resolve_vec(physical, dst_id)?;
            if destination == low_input || destination == high_input {
                return Err(Error::EncodedFormMismatch);
            }
            let words = [
                neon_rrr(0x4ea0_1c00, destination, low_input, low_input),
                0x6e18_0400 | (u32::from(high_input) << 5) | u32::from(destination),
            ];
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                ScratchRegisters::vectors(0, 0),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedShuffleGeneralI16x8Reg { lanes } => {
            if lanes.iter().any(|&lane| lane >= 16) {
                return Err(Error::EncodedFormMismatch);
            }
            check_alt(physical, alternative, Fam::PackedShuffleGeneralI16x8Reg)?;
            let &[in0_id, in1_id, dst_id] = operands else {
                return Err(Error::OperandCountMismatch);
            };
            let in0 = resolve_vec(physical, in0_id)?;
            let in1 = resolve_vec(physical, in1_id)?;
            let destination = resolve_vec(physical, dst_id)?;
            if destination == in0 || destination == in1 {
                return Err(Error::EncodedFormMismatch);
            }
            let mut words = [0u32; 8];
            for (dst_lane, &src_lane) in lanes.iter().enumerate() {
                let src_reg = u32::from(if src_lane >= 8 { in1 } else { in0 });
                let src_idx = u32::from(src_lane & 7);
                let dst_idx = dst_lane as u32;
                words[dst_lane] = 0x6e02_0400
                    | (dst_idx << 18)
                    | (src_idx << 12)
                    | (src_reg << 5)
                    | u32::from(destination);
            }
            Ok(make_encoded(
                &words,
                operands,
                vec![0, 1],
                vec![2],
                ScratchRegisters::vectors(0, 0),
                MemEff::NoneV1,
                Trap::NeverV1,
            ))
        }
        Kind::PackedDeinterleave3U8x16MemToRegs | Kind::PackedDeinterleave4U8x16MemToRegs => {
            let (fam, opcode, count, byte_count, clobbers): (
                Fam,
                u32,
                usize,
                u16,
                ScratchRegisters,
            ) = if matches!(kind, Kind::PackedDeinterleave3U8x16MemToRegs) {
                (
                    Fam::PackedDeinterleave3U8x16MemToRegs,
                    0x4c40_4000,
                    3,
                    48,
                    ScratchRegisters::vectors(28, 3),
                )
            } else {
                (
                    Fam::PackedDeinterleave4U8x16MemToRegs,
                    0x4c40_0000,
                    4,
                    64,
                    ScratchRegisters::vectors(28, 4),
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
            // AArch64 `ld3`/`ld4` require consecutive vector register numbers;
            // emit directly when the allocator gave consecutive outputs, else
            // load into `v28..` and copy out.
            let consecutive = outs
                .iter()
                .enumerate()
                .all(|(slot_index, &register)| register == (outs[0] + slot_index as u8) % 32);
            let mut words = enc::WordBuf::<8>::new();
            if consecutive {
                words.push(opcode | (u32::from(base) << 5) | u32::from(outs[0]));
            } else {
                words.push(opcode | (u32::from(base) << 5) | 28);
                for (slot_index, &out) in outs.iter().enumerate() {
                    let scratch = 28 + slot_index as u8;
                    words.push(neon_rrr(0x4ea0_1c00, out, scratch, scratch));
                }
            }
            Ok(make_encoded_bytes(
                words.into_bytes(),
                operands,
                vec![0],
                (1..=count as u16).collect(),
                clobbers,
                MemEff::PackedVectorLoadBytesV1 {
                    pointer_operand: 0,
                    byte_count,
                },
                Trap::MayArchitecturalFaultV1,
            ))
        }
        Kind::PackedInterleave3U8x16RegsToMem
        | Kind::PackedInterleave4U8x16RegsToMem
        | Kind::PackedInterleave4U8x8RegsToMem => {
            // Subset dispatch over the 600+ variant ISA instruction/alternative catalog.
            #[allow(clippy::wildcard_enum_match_arm)]
            let (fam, opcode, count, byte_count) = match kind {
                Kind::PackedInterleave3U8x16RegsToMem => {
                    (Fam::PackedInterleave3U8x16RegsToMem, 0x4c00_4000, 3, 48_u16)
                }
                Kind::PackedInterleave4U8x16RegsToMem => {
                    (Fam::PackedInterleave4U8x16RegsToMem, 0x4c00_0000, 4, 64_u16)
                }
                _ => (Fam::PackedInterleave4U8x8RegsToMem, 0x0c00_0000, 4, 32_u16),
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
                .all(|(slot_index, &register)| register == (current[0] + slot_index as u8) % 32);
            let mut words = enc::WordBuf::<12>::new();
            if consecutive {
                words.push(opcode | (u32::from(base) << 5) | u32::from(current[0]));
            } else {
                let dst_buf = [28_u8, 29, 30, 31];
                emit_parallel_vec_moves(&mut words, current, &dst_buf[..count], 27)?;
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
        }
        _ => Err(Error::EncodedFormMismatch),
    }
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
