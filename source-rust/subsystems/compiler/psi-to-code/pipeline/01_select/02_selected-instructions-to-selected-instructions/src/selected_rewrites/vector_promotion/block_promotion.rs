// Per-function and per-block packed SIMD promotion, BMI2/AVX feature-proven
// rewrites, and `PackedRegKeys` / `PackedOpSpec` tables. Mirrors the Omega
// `block-promotion/` and `block-state/` modules.

use super::*;

/// Visit only blocks where every incoming path establishes the feature.
/// Compute call-site proofs before mutating the selected functions.
pub(super) fn for_each_proven_x86_block(
    functions: &mut [SelectedFunction],
    entries: &[target::X86FeatureSet],
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
    environment: &ValidatedTargetRegisterEnvironment,
    feature: target::X86TargetFeature,
    promote: impl Fn(&mut selected_instructions::SelectedBlock) + Sync,
) {
    let Some(contracts) = contracts else { return };
    if environment.target().architecture != target::Architecture::X86_64 {
        return;
    }
    debug_assert_eq!(functions.len(), entries.len());
    let run = |machines: &mut MachineContexts<'_>,
               (function, &entry): (&mut SelectedFunction, &target::X86FeatureSet)| {
        if is_checked_assembly_function(Some(contracts), function.machine) {
            return;
        }
        let Some(machine) = machines.for_feature(function, entry, feature) else {
            return;
        };
        for index in 0..function.blocks.len() {
            if machine
                .x86_features_at_block(function.blocks[index].id)
                .contains(feature)
            {
                promote(&mut function.blocks[index]);
            }
        }
    };
    let mut machines = MachineContexts::new(contracts, environment);
    for item in functions.iter_mut().zip(entries.iter()) {
        run(&mut machines, item);
    }
}

/// Upgrade surviving variable 64-bit shifts to 3-operand zero-clobber BMI2
/// `shlx`/`shrx`/`sarx` where BMI2 is proved.
/// Runs after all scalar immediate/strength-reduction passes so constant-count
/// shifts still fold to immediate shifts first.
#[cfg(test)]
pub(super) fn promote_bmi2_shifts(
    functions: &mut [SelectedFunction],
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
) {
    let entries = FunctionMachineContext::entry_features(
        functions,
        contracts,
        &[target::X86TargetFeature::Bmi2],
    );
    promote_bmi2_shifts_with_entries(functions, &entries, contracts, environment, keys);
}

pub(super) fn promote_bmi2_shifts_with_entries(
    functions: &mut [SelectedFunction],
    entries: &[target::X86FeatureSet],
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
) {
    // The x86 add constraint describes the untied GPR use/use/def shape
    // shared with LEA. Flag effects belong to the selected operation.
    let Some(shift_row) = environment.constraint(keys.add_i64) else {
        return;
    };
    use selected_instructions::instructions::Bmi2ShiftDirection as Dir;
    for_each_proven_x86_block(
        functions,
        entries,
        contracts,
        environment,
        target::X86TargetFeature::Bmi2,
        |block| {
            for inst in &mut block.instructions {
                #[allow(
                    clippy::wildcard_enum_match_arm,
                    reason = "subset dispatch over variable shift kinds in 600+ variant SelectedInstructionKind"
                )]
                let replacement = match inst.kind {
                    SelectedInstructionKind::WrappingShiftLeftI64 => {
                        Some(SelectedInstructionKind::Bmi2WrappingShiftI64 {
                            direction: Dir::Left,
                        })
                    }
                    SelectedInstructionKind::WrappingShiftRightU64 => {
                        Some(SelectedInstructionKind::Bmi2WrappingShiftI64 {
                            direction: Dir::RightLogical,
                        })
                    }
                    SelectedInstructionKind::WrappingShiftRightI64 => {
                        Some(SelectedInstructionKind::Bmi2WrappingShiftI64 {
                            direction: Dir::RightArithmetic,
                        })
                    }
                    SelectedInstructionKind::ExactShiftLeftI64 {
                        obligation,
                        accepted_fact,
                    } => Some(SelectedInstructionKind::Bmi2ExactShiftI64 {
                        direction: Dir::Left,
                        obligation,
                        accepted_fact,
                    }),
                    SelectedInstructionKind::ExactShiftRightU64 {
                        obligation,
                        accepted_fact,
                    } => Some(SelectedInstructionKind::Bmi2ExactShiftI64 {
                        direction: Dir::RightLogical,
                        obligation,
                        accepted_fact,
                    }),
                    SelectedInstructionKind::ExactShiftRightI64 {
                        obligation,
                        accepted_fact,
                    } => Some(SelectedInstructionKind::Bmi2ExactShiftI64 {
                        direction: Dir::RightArithmetic,
                        obligation,
                        accepted_fact,
                    }),
                    _ => None,
                };
                if let Some(new_kind) = replacement {
                    inst.kind = new_kind;
                    inst.constraint = shift_row.key;
                    for op in &mut inst.operands {
                        op.fixed_view = None;
                        op.early_clobber = false;
                        op.tied_to = None;
                    }
                    inst.implicit_uses = (shift_row.implicit_uses).as_slice().into();
                    inst.implicit_defs = (shift_row.implicit_defs).as_slice().into();
                    inst.clobbers = (shift_row.clobbers).as_slice().into();
                }
            }
        },
    );
}

/// Upgrade surviving scalar byte-copy and zero-fill loops where AVX2 is proved.
/// The x86 register catalog also lists YMM forms for SSE-only deployments.
/// Runs only inside `promote_and_simplify`
/// (which is gated on `allows_opportunistic_vector_registers()` and
/// `SelectedPackedVectorPromotion`), keeping `UefiX64`, interrupt handlers,
/// and no-vector builds free of VEX instructions and YMM clobbers.
#[cfg(test)]
pub(super) fn promote_avx_byte_loops(
    functions: &mut [SelectedFunction],
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
) {
    let entries = FunctionMachineContext::entry_features(
        functions,
        contracts,
        &[target::X86TargetFeature::Avx2],
    );
    promote_avx_byte_loops_with_entries(functions, &entries, contracts, environment, keys);
}

pub(super) fn promote_avx_byte_loops_with_entries(
    functions: &mut [SelectedFunction],
    entries: &[target::X86FeatureSet],
    contracts: Option<&selected_instructions::SelectedProgramContracts>,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
) {
    let (Some(vector_copy_key), Some(vector_zero_key)) =
        (keys.vector_copy_bytes, keys.vector_zero_bytes)
    else {
        return;
    };
    let (Some(vector_copy_row), Some(vector_zero_row)) = (
        environment.constraint(vector_copy_key),
        environment.constraint(vector_zero_key),
    ) else {
        return;
    };
    for_each_proven_x86_block(
        functions,
        entries,
        contracts,
        environment,
        target::X86TargetFeature::Avx2,
        |block| {
            for inst in &mut block.instructions {
                if inst.kind == SelectedInstructionKind::CopyBytes {
                    inst.kind = SelectedInstructionKind::VectorCopyBytes;
                    inst.constraint = vector_copy_key;
                    inst.implicit_uses = (vector_copy_row.implicit_uses.as_slice()).into();
                    inst.implicit_defs = (vector_copy_row.implicit_defs.as_slice()).into();
                    inst.clobbers = (vector_copy_row.clobbers.as_slice()).into();
                } else if inst.kind == SelectedInstructionKind::ZeroBytes {
                    inst.kind = SelectedInstructionKind::VectorZeroBytes;
                    inst.constraint = vector_zero_key;
                    inst.implicit_uses = (vector_zero_row.implicit_uses.as_slice()).into();
                    inst.implicit_defs = (vector_zero_row.implicit_defs.as_slice()).into();
                    inst.clobbers = (vector_zero_row.clobbers.as_slice()).into();
                }
            }
        },
    );
}

#[derive(Clone, Copy)]
pub(super) struct PackedRegKeys {
    pub(super) load_128: RegisterConstraintKey,
    pub(super) store_128: RegisterConstraintKey,
    pub(super) load_64: RegisterConstraintKey,
    pub(super) store_64: RegisterConstraintKey,
    pub(super) load_32: RegisterConstraintKey,
    pub(super) store_32: RegisterConstraintKey,
    pub(super) materialize_zero: RegisterConstraintKey,
    pub(super) from_gpr64_zero_extend: RegisterConstraintKey,
    pub(super) broadcast_gpr: Option<RegisterConstraintKey>,
    pub(super) from_gpr64_pair: RegisterConstraintKey,
    pub(super) add_reg: RegisterConstraintKey,
    pub(super) sub_reg: RegisterConstraintKey,
    pub(super) shift_right_reg: RegisterConstraintKey,
    pub(super) shuffle_reg: RegisterConstraintKey,
    pub(super) widen_u8x8_reg: RegisterConstraintKey,
    pub(super) narrow_u8x8_reg: RegisterConstraintKey,
    pub(super) add_u8x16_reg: RegisterConstraintKey,
    pub(super) min_i16x8_reg: RegisterConstraintKey,
    pub(super) cmpgt_i16x8_reg: RegisterConstraintKey,
    #[cfg(test)]
    pub(super) add_u32x4_reg: Option<RegisterConstraintKey>,
    #[cfg(test)]
    pub(super) bit_and_u32x4_reg: Option<RegisterConstraintKey>,
    #[cfg(test)]
    pub(super) bit_xor_u32x4_reg: Option<RegisterConstraintKey>,
    #[cfg(test)]
    pub(super) cmpeq_u32x4_reg: Option<RegisterConstraintKey>,
    #[cfg(test)]
    pub(super) mul_i32x4_reg: Option<RegisterConstraintKey>,
    pub(super) bit_and_i16x8_reg: RegisterConstraintKey,
    pub(super) bit_andnot_i16x8_reg: RegisterConstraintKey,
    pub(super) abs_i16x8_reg: RegisterConstraintKey,
    pub(super) fma_f32x4_reg: Option<RegisterConstraintKey>,
    pub(super) mul_add_i16x8_reg: Option<RegisterConstraintKey>,
    pub(super) abs_diff_i16x8_reg: Option<RegisterConstraintKey>,
    pub(super) bit_select_i16x8_reg: Option<RegisterConstraintKey>,
    pub(super) bit_or_u8x16_reg: Option<RegisterConstraintKey>,
    pub(super) bit_and_u8x16_reg: Option<RegisterConstraintKey>,
    pub(super) round_pack_i32x4_pair_to_i16x8_reg: Option<RegisterConstraintKey>,
    pub(super) narrow_pair_i16x8_to_u8x16_reg: Option<RegisterConstraintKey>,
    pub(super) copy_128_reg: Option<RegisterConstraintKey>,
    pub(super) concat_u8x8_reg: Option<RegisterConstraintKey>,
    pub(super) shuffle_general_i16x8_reg: Option<RegisterConstraintKey>,
    pub(super) deinterleave3_u8x16_mem_to_regs: Option<RegisterConstraintKey>,
    pub(super) interleave3_u8x16_regs_to_mem: Option<RegisterConstraintKey>,
    pub(super) deinterleave4_u8x16_mem_to_regs: Option<RegisterConstraintKey>,
    pub(super) interleave4_u8x16_regs_to_mem: Option<RegisterConstraintKey>,
    pub(super) interleave4_u8x8_regs_to_mem: Option<RegisterConstraintKey>,
    pub(super) movemask_u8x16_reg: Option<RegisterConstraintKey>,
    pub(super) movemask_u32x4_reg: Option<RegisterConstraintKey>,
    pub(super) movemask_u64x2_reg: Option<RegisterConstraintKey>,
}

impl PackedRegKeys {
    pub(super) fn from_keys(
        keys: &SelectedConstraintKeys,
        environment: &ValidatedTargetRegisterEnvironment,
    ) -> Option<Self> {
        let out = Self {
            load_128: keys.packed_load_128?,
            store_128: keys.packed_store_128?,
            load_64: keys.packed_load_64_zero_extend?,
            store_64: keys.packed_store_64?,
            load_32: keys.packed_load_32_zero_extend?,
            store_32: keys.packed_store_32?,
            materialize_zero: keys.packed_materialize_zero?,
            from_gpr64_zero_extend: keys.packed_from_gpr64_zero_extend?,
            broadcast_gpr: keys.packed_broadcast_gpr,
            from_gpr64_pair: keys.packed_from_gpr64_pair?,
            add_reg: keys.packed_add_i16x8_reg?,
            sub_reg: keys.packed_sub_i16x8_reg?,
            shift_right_reg: keys.packed_shift_right_i16x8_reg?,
            shuffle_reg: keys.packed_shuffle_i16x8_reg?,
            widen_u8x8_reg: keys.packed_widen_u8x8_to_i16x8_reg?,
            #[cfg(test)]
            add_u32x4_reg: keys.packed_add_u32x4_reg,
            #[cfg(test)]
            bit_and_u32x4_reg: keys.packed_bit_and_u32x4_reg,
            #[cfg(test)]
            bit_xor_u32x4_reg: keys.packed_bit_xor_u32x4_reg,
            #[cfg(test)]
            cmpeq_u32x4_reg: keys.packed_cmpeq_u32x4_reg,
            #[cfg(test)]
            mul_i32x4_reg: keys.packed_mul_i32x4_reg,
            narrow_u8x8_reg: keys.packed_narrow_i16x8_to_u8x8_saturating_reg?,
            add_u8x16_reg: keys.packed_add_u8x16_reg?,
            min_i16x8_reg: keys.packed_min_i16x8_reg?,
            cmpgt_i16x8_reg: keys.packed_cmpgt_i16x8_reg?,
            bit_and_i16x8_reg: keys.packed_bit_and_i16x8_reg?,
            bit_andnot_i16x8_reg: keys.packed_bit_andnot_i16x8_reg?,
            abs_i16x8_reg: keys.packed_abs_i16x8_reg?,
            fma_f32x4_reg: keys.packed_fma_f32x4_reg,
            mul_add_i16x8_reg: keys.packed_mul_add_i16x8_reg,
            abs_diff_i16x8_reg: keys.packed_abs_diff_i16x8_reg,
            bit_select_i16x8_reg: keys.packed_bit_select_i16x8_reg,
            bit_or_u8x16_reg: keys.packed_bit_or_u8x16_reg,
            bit_and_u8x16_reg: keys.packed_bit_and_u8x16_reg,
            round_pack_i32x4_pair_to_i16x8_reg: keys
                .packed_rounding_shift_right_narrow_i32x4_pair_to_i16x8_reg,
            narrow_pair_i16x8_to_u8x16_reg: keys.packed_narrow_pair_i16x8_to_u8x16_saturating_reg,
            copy_128_reg: keys.packed_copy_128_reg,
            concat_u8x8_reg: keys.packed_concat_u8x8_reg,
            shuffle_general_i16x8_reg: keys.packed_shuffle_general_i16x8_reg,
            deinterleave3_u8x16_mem_to_regs: keys.packed_deinterleave3_u8x16_mem_to_regs,
            interleave3_u8x16_regs_to_mem: keys.packed_interleave3_u8x16_regs_to_mem,
            deinterleave4_u8x16_mem_to_regs: keys.packed_deinterleave4_u8x16_mem_to_regs,
            interleave4_u8x16_regs_to_mem: keys.packed_interleave4_u8x16_regs_to_mem,
            interleave4_u8x8_regs_to_mem: keys.packed_interleave4_u8x8_regs_to_mem,
            movemask_u8x16_reg: keys.packed_movemask_u8x16_reg,
            movemask_u32x4_reg: keys.packed_movemask_u32x4_reg,
            movemask_u64x2_reg: keys.packed_movemask_u64x2_reg,
        };
        for key in [
            out.load_128,
            out.store_128,
            out.load_64,
            out.store_64,
            out.load_32,
            out.store_32,
            out.materialize_zero,
            out.from_gpr64_zero_extend,
            out.from_gpr64_pair,
            out.add_reg,
            out.sub_reg,
            out.shift_right_reg,
            out.shuffle_reg,
            out.widen_u8x8_reg,
            out.narrow_u8x8_reg,
            out.add_u8x16_reg,
            out.min_i16x8_reg,
            out.cmpgt_i16x8_reg,
            out.bit_and_i16x8_reg,
            out.bit_andnot_i16x8_reg,
            out.abs_i16x8_reg,
        ] {
            environment.constraint(key)?;
        }
        for opt_key in [
            out.broadcast_gpr,
            out.copy_128_reg,
            out.concat_u8x8_reg,
            out.shuffle_general_i16x8_reg,
            out.deinterleave3_u8x16_mem_to_regs,
            out.interleave3_u8x16_regs_to_mem,
            out.deinterleave4_u8x16_mem_to_regs,
            out.interleave4_u8x16_regs_to_mem,
            out.interleave4_u8x8_regs_to_mem,
            out.movemask_u8x16_reg,
            out.movemask_u32x4_reg,
            out.movemask_u64x2_reg,
        ]
        .into_iter()
        .flatten()
        {
            environment.constraint(opt_key)?;
        }
        Some(out)
    }
}

pub(super) fn constraint_row(
    environment: &ValidatedTargetRegisterEnvironment,
    key: RegisterConstraintKey,
) -> Result<&RegisterInstructionConstraint, StructuralRewriteError> {
    environment
        .constraint(key)
        .ok_or(StructuralRewriteError::MissingConstraint(key))
}

#[derive(Clone, Copy)]
pub(super) struct PackedOpSpec {
    pub(super) in_widths: [u32; 3],
    pub(super) in_count: usize,
    pub(super) out_bytes: u32,
}

pub(super) fn packed_op_spec(kind: &SelectedInstructionKind) -> Option<PackedOpSpec> {
    #[allow(clippy::wildcard_enum_match_arm)]
    // Targeted packed-SIMD opcode specification table; non-packed instructions return None.
    match kind {
        SelectedInstructionKind::PackedAddI16x8
        | SelectedInstructionKind::PackedSubI16x8
        | SelectedInstructionKind::PackedShuffleI16x8 { .. }
        | SelectedInstructionKind::PackedAddU8x16
        | SelectedInstructionKind::PackedMinI16x8
        | SelectedInstructionKind::PackedCmpGtI16x8
        | SelectedInstructionKind::PackedBitAndI16x8
        | SelectedInstructionKind::PackedBitAndNotI16x8
        | SelectedInstructionKind::PackedAddU32x4
        | SelectedInstructionKind::PackedUdotU8x16ToU32x4
        | SelectedInstructionKind::PackedBitXorU64x2
        | SelectedInstructionKind::PackedClmulStepU64x2
        | SelectedInstructionKind::PackedAddF32x4
        | SelectedInstructionKind::PackedSubF32x4
        | SelectedInstructionKind::PackedMulF32x4
        | SelectedInstructionKind::PackedAbsDiffI16x8
        | SelectedInstructionKind::PackedMulI16x8
        | SelectedInstructionKind::PackedTblU8x16
        | SelectedInstructionKind::PackedAlignRightBytesU8x16 { .. }
        | SelectedInstructionKind::PackedBitOrU8x16
        | SelectedInstructionKind::PackedCmpEqU8x16
        | SelectedInstructionKind::PackedCmpGtI8x16
        | SelectedInstructionKind::PackedBitAndU8x16
        | SelectedInstructionKind::PackedBitAndU32x4
        | SelectedInstructionKind::PackedBitAndNotU32x4
        | SelectedInstructionKind::PackedBitXorU32x4
        | SelectedInstructionKind::PackedBitOrU32x4
        | SelectedInstructionKind::PackedSubU8x16
        | SelectedInstructionKind::PackedMinU8x16
        | SelectedInstructionKind::PackedMaxU8x16
        | SelectedInstructionKind::PackedCmpEqU32x4
        | SelectedInstructionKind::PackedCmpGtI32x4
        | SelectedInstructionKind::PackedDivF32x4
        | SelectedInstructionKind::PackedAddF64x2
        | SelectedInstructionKind::PackedSubF64x2
        | SelectedInstructionKind::PackedMulF64x2
        | SelectedInstructionKind::PackedDivF64x2
        | SelectedInstructionKind::PackedMinF32x4
        | SelectedInstructionKind::PackedMaxF32x4
        | SelectedInstructionKind::PackedMinF64x2
        | SelectedInstructionKind::PackedMaxF64x2
        | SelectedInstructionKind::PackedCmpEqF32x4
        | SelectedInstructionKind::PackedCmpLtF32x4
        | SelectedInstructionKind::PackedCmpLeF32x4
        | SelectedInstructionKind::PackedCmpEqF64x2
        | SelectedInstructionKind::PackedCmpLtF64x2
        | SelectedInstructionKind::PackedCmpLeF64x2
        | SelectedInstructionKind::PackedMulHighI16x8
        | SelectedInstructionKind::PackedMulHighRoundScaleI16x8
        | SelectedInstructionKind::PackedAddU64x2
        | SelectedInstructionKind::PackedSubU64x2
        | SelectedInstructionKind::PackedMaxI16x8
        | SelectedInstructionKind::PackedCmpEqI16x8
        | SelectedInstructionKind::PackedSaturatingAddU8x16
        | SelectedInstructionKind::PackedSaturatingSubU8x16
        | SelectedInstructionKind::PackedSaturatingAddI8x16
        | SelectedInstructionKind::PackedSaturatingSubI8x16
        | SelectedInstructionKind::PackedSaturatingAddI16x8
        | SelectedInstructionKind::PackedSaturatingSubI16x8
        | SelectedInstructionKind::PackedSaturatingAddU16x8
        | SelectedInstructionKind::PackedSaturatingSubU16x8
        | SelectedInstructionKind::PackedMinI8x16
        | SelectedInstructionKind::PackedMaxI8x16
        | SelectedInstructionKind::PackedMinU16x8
        | SelectedInstructionKind::PackedMaxU16x8
        | SelectedInstructionKind::PackedMinI32x4
        | SelectedInstructionKind::PackedMaxI32x4
        | SelectedInstructionKind::PackedMinU32x4
        | SelectedInstructionKind::PackedMaxU32x4
        | SelectedInstructionKind::PackedAvgU8x16
        | SelectedInstructionKind::PackedAvgU16x8
        | SelectedInstructionKind::PackedMulHighU16x8
        | SelectedInstructionKind::PackedMulAddWordsToI32x4
        | SelectedInstructionKind::PackedMulAddBytesU8I8SatToI16x8
        | SelectedInstructionKind::PackedCmpEqU64x2
        | SelectedInstructionKind::PackedCmpGtI64x2
        | SelectedInstructionKind::PackedMulI32x4
        | SelectedInstructionKind::PackedSubI32x4
        | SelectedInstructionKind::PackedPackI32x4PairToI16x8Saturating
        | SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16Saturating => Some(PackedOpSpec {
            in_widths: [16, 16, 0],
            in_count: 2,
            out_bytes: 16,
        }),
        SelectedInstructionKind::PackedFmaF32x4
        | SelectedInstructionKind::PackedFmaF64x2
        | SelectedInstructionKind::PackedBitSelectF32x4
        | SelectedInstructionKind::PackedTableLookup2U8x16 => Some(PackedOpSpec {
            in_widths: [16, 16, 16],
            in_count: 3,
            out_bytes: 16,
        }),
        SelectedInstructionKind::PackedShiftRightArithmeticI16x8 { .. }
        | SelectedInstructionKind::PackedShiftRightArithmeticI32x4 { .. }
        | SelectedInstructionKind::PackedRoundingShiftRightArithmeticI32x4 { .. }
        | SelectedInstructionKind::PackedShiftLeftU32x4 { .. }
        | SelectedInstructionKind::PackedShiftRightLogicalU32x4 { .. }
        | SelectedInstructionKind::PackedShiftLeftI16x8 { .. }
        | SelectedInstructionKind::PackedShiftRightLogicalI16x8 { .. }
        | SelectedInstructionKind::PackedShiftLeftU64x2 { .. }
        | SelectedInstructionKind::PackedShiftRightLogicalU64x2 { .. }
        | SelectedInstructionKind::PackedShiftLeftBytesU8x16 { .. }
        | SelectedInstructionKind::PackedShiftRightBytesU8x16 { .. }
        | SelectedInstructionKind::PackedShuffleU32x4 { .. }
        | SelectedInstructionKind::PackedWidenLowI16x8ToI32x4
        | SelectedInstructionKind::PackedWidenHighI16x8ToI32x4
        | SelectedInstructionKind::PackedAbsI16x8
        | SelectedInstructionKind::PackedAbsI8x16
        | SelectedInstructionKind::PackedAbsI32x4
        | SelectedInstructionKind::PackedSqrtF32x4
        | SelectedInstructionKind::PackedNegF32x4
        | SelectedInstructionKind::PackedSqrtF64x2
        | SelectedInstructionKind::PackedConvertI32x4ToF32x4
        | SelectedInstructionKind::PackedConvertF32x4ToI32x4Saturating => Some(PackedOpSpec {
            in_widths: [16, 0, 0],
            in_count: 1,
            out_bytes: 16,
        }),
        SelectedInstructionKind::PackedWidenU8x8ToI16x8
        | SelectedInstructionKind::PackedLoadI16x4ZeroExtend
        | SelectedInstructionKind::PackedWidenI16x4ToI32x4 => Some(PackedOpSpec {
            in_widths: [8, 0, 0],
            in_count: 1,
            out_bytes: 16,
        }),
        SelectedInstructionKind::PackedWidenU8x4ToI16x8
        | SelectedInstructionKind::PackedWidenDupU8x4ToI16x8 => Some(PackedOpSpec {
            in_widths: [4, 0, 0],
            in_count: 1,
            out_bytes: 16,
        }),
        SelectedInstructionKind::PackedNarrowI16x8ToU8x8Saturating
        | SelectedInstructionKind::PackedNarrowI32x4ToI16x4Saturating => Some(PackedOpSpec {
            in_widths: [16, 0, 0],
            in_count: 1,
            out_bytes: 8,
        }),
        SelectedInstructionKind::PackedNarrowI16x8ToU8x4Saturating => Some(PackedOpSpec {
            in_widths: [16, 0, 0],
            in_count: 1,
            out_bytes: 4,
        }),
        SelectedInstructionKind::PackedMovemaskU8x16 => Some(PackedOpSpec {
            in_widths: [16, 0, 0],
            in_count: 1,
            out_bytes: 4,
        }),
        SelectedInstructionKind::PackedMovemaskU32x4 => Some(PackedOpSpec {
            in_widths: [16, 0, 0],
            in_count: 1,
            out_bytes: 4,
        }),
        SelectedInstructionKind::PackedMovemaskU64x2 => Some(PackedOpSpec {
            in_widths: [16, 0, 0],
            in_count: 1,
            out_bytes: 4,
        }),
        SelectedInstructionKind::PackedConcatU8x8 => Some(PackedOpSpec {
            in_widths: [8, 8, 0],
            in_count: 2,
            out_bytes: 16,
        }),
        SelectedInstructionKind::PackedWidenAddU8x8ToI16x8 => Some(PackedOpSpec {
            in_widths: [8, 8, 0],
            in_count: 2,
            out_bytes: 16,
        }),
        SelectedInstructionKind::PackedWidenAddLowU8x16ToI16x8
        | SelectedInstructionKind::PackedWidenAddHighU8x16ToI16x8 => Some(PackedOpSpec {
            in_widths: [16, 16, 0],
            in_count: 2,
            out_bytes: 16,
        }),
        SelectedInstructionKind::PackedShuffleGeneralI16x8 { .. } => Some(PackedOpSpec {
            in_widths: [16, 16, 0],
            in_count: 2,
            out_bytes: 16,
        }),
        SelectedInstructionKind::PackedDeinterleave3U8x16 => Some(PackedOpSpec {
            in_widths: [48, 0, 0],
            in_count: 1,
            out_bytes: 48,
        }),
        SelectedInstructionKind::PackedDeinterleave4U8x16 => Some(PackedOpSpec {
            in_widths: [64, 0, 0],
            in_count: 1,
            out_bytes: 64,
        }),
        SelectedInstructionKind::PackedInterleave3U8x16 => Some(PackedOpSpec {
            in_widths: [48, 0, 0],
            in_count: 1,
            out_bytes: 48,
        }),
        SelectedInstructionKind::PackedInterleave4U8x16 => Some(PackedOpSpec {
            in_widths: [64, 0, 0],
            in_count: 1,
            out_bytes: 64,
        }),
        SelectedInstructionKind::PackedInterleave4U8x8 => Some(PackedOpSpec {
            in_widths: [32, 0, 0],
            in_count: 1,
            out_bytes: 32,
        }),
        _ => None,
    }
}

pub(super) fn alloc_value_id(next_value_id: &mut u64) -> ValueId {
    let id = ValueId::new(*next_value_id).expect("non-zero ValueId");
    *next_value_id = next_value_id.saturating_add(1);
    id
}

pub(super) enum PromotionMode<'a> {
    Explicit(
        Option<crate::aegraph::EntryRanges<'a>>,
        Option<(
            &'a selected_instructions::SelectedProgramContracts,
            &'a mut FunctionMachineContext,
        )>,
    ),
}

#[derive(Default)]
pub(super) struct PromoteScratch {
    slots: slot_analysis::SlotScratch,
    baseline: BaselineScratch,
    remap: ScratchRows<SelectedInstructionId, (bool, SelectedInstructionId)>,
    dce: cleanup::DceScratch,
    aegraph: crate::aegraph::AeGraphBodyScratch,
    if_convert: if_convert::IfConvertScratch,
    scalar_imm: cleanup::ScalarImmScratch,
    flag_reuse: if_convert::FlagReuseScratch,
    licm: licm::LicmScratch,
    split_store: cleanup::SplitStoreScratch,
    cfg_cleanup: crate::selected_rewrites::cfg_cleanup::CfgCleanupScratch,
    boolean_branches: cleanup::BooleanBranchScratch,
    address_fold: address_mode_fold::AddressFoldScratch,
    address_cse: address_cse::AddressCseScratch,
    multi_def: slot_analysis::MultiDefScratch,
    multi_def_set: VregSet,
    slot_sizes: SlotMap<usize>,
    mem_delete: InstSet,
    folded_ext_load_ids: InstSet,
}

pub(super) fn promote_function(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    packed_keys: &PackedRegKeys,
    vec128_class: RegisterClassId,
    gpr64_class: RegisterClassId,
    mode: PromotionMode<'_>,
    search_policy: Option<crate::aegraph::dp_extract::SearchPolicy>,
    scratch: &mut PromoteScratch,
) -> Result<bool, StructuralRewriteError> {
    if function.blocks.is_empty() {
        return Ok(false);
    }
    let dce_scratch = &mut scratch.dce;
    let aegraph_scratch = &mut scratch.aegraph;
    let if_convert_scratch = &mut scratch.if_convert;
    let scalar_imm_scratch = &mut scratch.scalar_imm;
    let flag_reuse_scratch = &mut scratch.flag_reuse;
    let licm_scratch = &mut scratch.licm;
    let split_store_scratch = &mut scratch.split_store;
    let cfg_cleanup_scratch = &mut scratch.cfg_cleanup;
    let boolean_branch_scratch = &mut scratch.boolean_branches;
    let address_fold_scratch = &mut scratch.address_fold;
    let address_cse_scratch = &mut scratch.address_cse;
    let multi_def_scratch = &mut scratch.multi_def;
    let multi_def_vregs = &mut scratch.multi_def_set;
    let slot_sizes = &mut scratch.slot_sizes;
    let mem_delete = &mut scratch.mem_delete;
    let folded_ext_load_ids = &mut scratch.folded_ext_load_ids;
    let mut baseline;
    let (proved_value_ranges, fold_rotates, publication, machine) = match mode {
        PromotionMode::Explicit(ranges, Some((program, machine))) => {
            (ranges, true, Some(program.publication()), machine)
        }
        PromotionMode::Explicit(ranges, None) => {
            baseline = FunctionMachineContext::baseline(function, environment);
            (ranges, true, None, &mut baseline)
        }
    };
    let has_foreign_call = function.blocks.iter().any(|b| {
        b.instructions.iter().any(|inst| {
            matches!(
                inst.kind,
                SelectedInstructionKind::NormalizedForeignCall { .. }
            )
        })
    });
    let mut has_packed_op = function_has_packed_op(function);
    if has_foreign_call && !has_packed_op {
        let model = crate::aegraph::dp_extract::TargetCostModel::for_target(environment.target());
        let changed = aegraph_scratch.optimize_function(
            function,
            crate::aegraph::AeGraphTarget {
                environment,
                keys,
                gpr64_class,
                proved_value_ranges,
                model: &model,
                machine,
            },
        );
        if changed {
            prune_dead_metadata(function);
            renumber_function(function);
        }
        return Ok(changed);
    }

    let original_parameters = proved_value_ranges
        .and_then(crate::aegraph::EntryRanges::selected)
        .filter(|ranges| !ranges.register_ranges.is_empty())
        .map(|_| crate::aegraph::EntryRanges::snapshot_parameters(function));
    slot_analysis::collect_multi_def_vregs_into(function, multi_def_scratch, multi_def_vregs);
    cleanup::fold_scalar_immediates_with_scratch(
        function,
        environment,
        keys,
        |v| multi_def_vregs.contains(&v),
        scalar_imm_scratch,
    );
    if cleanup::fold_boolean_branches_with_scratch(
        function,
        environment,
        |v| multi_def_vregs.contains(&v),
        boolean_branch_scratch,
    ) {
        cleanup::fold_scalar_immediates_with_scratch(
            function,
            environment,
            keys,
            |v| multi_def_vregs.contains(&v),
            scalar_imm_scratch,
        );
    }
    let pre_ror = cleanup::fuse_rotate_right_in_place(function, environment, keys, |v| {
        multi_def_vregs.contains(&v)
    });
    if cleanup::fold_constant_branches(
        function,
        environment,
        keys,
        |v| multi_def_vregs.contains(&v),
        true,
    ) {
        let copy_i64_row = environment
            .constraint(keys.copy_i64)
            .ok_or(StructuralRewriteError::MissingConstraint(keys.copy_i64))?;
        let copy_128 = packed_keys.copy_128_reg.and_then(|key| {
            environment
                .constraint(key)
                .map(|row| (key, row, vec128_class))
        });
        let copy_256 = keys.packed_copy_256_reg.and_then(|key| {
            environment
                .constraint(key)
                .and_then(|row| row.operands.first().map(|op| (key, row, op.class)))
        });
        let copy_512 = keys.packed_copy_512_reg.and_then(|key| {
            environment.constraint(key).and_then(|row| {
                row.operands
                    .first()
                    .map(|operand| (key, row, operand.class))
            })
        });
        let edge_copy_rows = crate::selected_rewrites::cfg_cleanup::EdgeCopyRows {
            copy_i64_row,
            copy_i64_class: gpr64_class,
            copy_128,
            copy_256,
            copy_512,
        };
        reconcile_memory_accesses_with(function, |_| None, |_| false);
        prune_dead_metadata(function);
        renumber_function(function);
        crate::selected_rewrites::cfg_cleanup::thread_trivial_jump_blocks_with_scratch(
            function,
            cfg_cleanup_scratch,
        );
        crate::selected_rewrites::cfg_cleanup::fold_edge_transfer_chains_with_scratch(
            function,
            &edge_copy_rows,
            cfg_cleanup_scratch,
        )?;
        crate::selected_rewrites::cfg_cleanup::merge_single_predecessor_blocks_with_scratch(
            function,
            cfg_cleanup_scratch,
        );
        crate::selected_rewrites::cfg_cleanup::thread_trivial_jump_blocks_with_scratch(
            function,
            cfg_cleanup_scratch,
        );
        reconcile_memory_accesses_with(function, |_| None, |_| false);
        prune_dead_metadata(function);
        renumber_function(function);
        slot_analysis::collect_multi_def_vregs_into(function, multi_def_scratch, multi_def_vregs);
    }
    slot_sizes.clear();
    for slot in &function.local_storage_slots {
        slot_sizes.insert(slot.id, slot.byte_size as usize);
    }
    let pre_slot_analysis = scratch.slots.analyze(function, slot_sizes, multi_def_vregs);
    let pre_dce_changed = dce_scratch.run(
        function,
        cleanup::DceInputs {
            slot_sizes,
            non_escaping_slots: &pre_slot_analysis.non_escaping_slots,
            structural_edge_read_slots: &pre_slot_analysis.structural_edge_read_slots,
            allow_store_forwarding: true,
        },
        &|v| multi_def_vregs.contains(&v),
        &|_| false,
    );

    let slot_analysis = if pre_dce_changed {
        slot_analysis::collect_multi_def_vregs_into(function, multi_def_scratch, multi_def_vregs);
        scratch.slots.analyze(function, slot_sizes, multi_def_vregs)
    } else {
        pre_slot_analysis
    };
    let mut dirty_for_machine = pre_dce_changed || pre_ror;
    let mut dirty_since_renumber = pre_dce_changed || pre_ror;
    let mut multi_def_dirty = false;
    let mut next_inst_id = function
        .blocks
        .iter()
        .flat_map(|block| {
            block
                .instructions
                .iter()
                .map(|inst| inst.id.0)
                .chain(std::iter::once(
                    terminator_instruction(&block.terminator).id.0,
                ))
        })
        .max()
        .map_or(0, |max_id| max_id + 1);
    let mut next_vreg_id = function
        .virtual_registers
        .iter()
        .map(|register| register.id.0)
        .max()
        .map_or(0, |max_id| max_id + 1);
    mem_delete.clear();

    let all_non_escaping = &mut slot_analysis.non_escaping_slots;
    let split_forwarded_slots = split_store_scratch.forward_split_store32_to_load64(
        function,
        cleanup::SplitStoreTarget {
            environment,
            keys,
            packed_keys,
            vec128_class,
            gpr64_class,
        },
        |v| multi_def_vregs.contains(&v),
        &mut next_inst_id,
        &mut next_vreg_id,
        |id| {
            mem_delete.insert(id);
        },
    );
    let split_forwarded_any = !split_forwarded_slots.is_empty();
    has_packed_op |= split_forwarded_any;
    let has_mem_delete = !mem_delete.is_empty();
    all_non_escaping.extend(split_forwarded_slots);
    let all_edge_reads = &slot_analysis.structural_edge_read_slots;

    folded_ext_load_ids.clear();
    // `pre_dce` already converged to a fixed point on `slot_analysis.non_escaping_slots`;
    // only re-run when `forward_split_store32_to_load64` created new work or deletions.
    if split_forwarded_any || has_mem_delete {
        dirty_for_machine = true;
        dirty_since_renumber = true;
        multi_def_dirty = true;
        dce_scratch.run(
            function,
            cleanup::DceInputs {
                slot_sizes,
                non_escaping_slots: all_non_escaping,
                structural_edge_read_slots: all_edge_reads,
                allow_store_forwarding: true,
            },
            &|v| multi_def_vregs.contains(&v),
            &|id| folded_ext_load_ids.contains(&id),
        );
    }

    // Hoist loop-invariant constants, bit-transfers, and immutable vector/scalar loads
    // out of call-free natural loops.
    machine.refresh(function);
    let mut machine_fresh = true;
    let licm1_outcome = licm::hoist_invariants_for_machine(
        machine,
        function,
        environment,
        vec128_class,
        |slot| slot_sizes.get(&slot).copied().unwrap_or(0),
        |vreg| multi_def_vregs.contains(&vreg),
        licm::LicmHoistOptions {
            publication,
            scratch: Some(licm_scratch),
        },
    );
    let cfg_is_acyclic = licm1_outcome == licm::HoistOutcome::Acyclic;
    if licm1_outcome == licm::HoistOutcome::Changed {
        machine_fresh = false;
        dirty_for_machine = true;
        dirty_since_renumber = true;
        multi_def_dirty = true;
        dce_scratch.run(
            function,
            cleanup::DceInputs {
                slot_sizes,
                non_escaping_slots: all_non_escaping,
                structural_edge_read_slots: all_edge_reads,
                allow_store_forwarding: true,
            },
            &|v| multi_def_vregs.contains(&v),
            &|id| folded_ext_load_ids.contains(&id),
        );
    }

    // Split memory-staged AArch64 `ld3`/`ld4`/`st3`/`st4` transposes at their
    // non-escaping staging slot and retarget staged interleave outputs to their
    // copy-out destination; store-to-load forwarding and dead-store elimination
    // then keep the planes in vector registers.
    if structure_transpose::promote_structure_transposes(
        function,
        environment,
        packed_keys,
        all_non_escaping,
        all_edge_reads,
        |v| multi_def_vregs.contains(&v),
    ) {
        machine_fresh = false;
        dirty_for_machine = true;
        dirty_since_renumber = true;
        multi_def_dirty = true;
        dce_scratch.run(
            function,
            cleanup::DceInputs {
                slot_sizes,
                non_escaping_slots: all_non_escaping,
                structural_edge_read_slots: all_edge_reads,
                allow_store_forwarding: true,
            },
            &|v| multi_def_vregs.contains(&v),
            &|id| folded_ext_load_ids.contains(&id),
        );
    }

    // Fuse packed register operations after eliminating dead local stores,
    // so promoted definitions have accurate single-use counts.
    if has_packed_op
        && cleanup::fuse_packed_reg_ops(function, environment, packed_keys, |v| {
            multi_def_vregs.contains(&v)
        })
    {
        machine_fresh = false;
        dirty_for_machine = true;
        dirty_since_renumber = true;
        multi_def_dirty = true;
        dce_scratch.run(
            function,
            cleanup::DceInputs {
                slot_sizes,
                non_escaping_slots: all_non_escaping,
                structural_edge_read_slots: all_edge_reads,
                allow_store_forwarding: true,
            },
            &|v| multi_def_vregs.contains(&v),
            &|id| folded_ext_load_ids.contains(&id),
        );
    }

    if multi_def_dirty {
        slot_analysis::collect_multi_def_vregs_into(function, multi_def_scratch, multi_def_vregs);
    }
    let split_tbl = has_packed_op
        && cleanup::split_x86_tbl_u8x16(
            function,
            environment,
            keys,
            publication,
            vec128_class,
            |v| multi_def_vregs.contains(&v),
            (&mut next_inst_id, &mut next_vreg_id, folded_ext_load_ids),
        );
    let elided_mul = has_packed_op
        && cleanup::elide_x86_mul_high_round_scale_clamp(
            function,
            environment,
            keys,
            publication,
            |v| multi_def_vregs.contains(&v),
        );
    let run_mid_scalar = dirty_for_machine || split_tbl || elided_mul;
    let mid_fold = run_mid_scalar
        && cleanup::fold_scalar_immediates_with_scratch(
            function,
            environment,
            keys,
            |v| multi_def_vregs.contains(&v),
            scalar_imm_scratch,
        );
    let mid_bool = run_mid_scalar
        && cleanup::fold_boolean_branches_with_scratch(
            function,
            environment,
            |v| multi_def_vregs.contains(&v),
            boolean_branch_scratch,
        );
    let mid_const = run_mid_scalar
        && cleanup::fold_constant_branches(
            function,
            environment,
            keys,
            |v| multi_def_vregs.contains(&v),
            true,
        );
    let mid_ror = run_mid_scalar
        && cleanup::fuse_rotate_right_in_place(function, environment, keys, |v| {
            multi_def_vregs.contains(&v)
        });
    let mid_rewrote = split_tbl || elided_mul || mid_fold || mid_bool || mid_const || mid_ror;
    if mid_rewrote {
        machine_fresh = false;
        dirty_for_machine = true;
        dirty_since_renumber = true;
    }
    let mid_dce_changed = mid_rewrote
        && dce_scratch.run(
            function,
            cleanup::DceInputs {
                slot_sizes,
                non_escaping_slots: all_non_escaping,
                structural_edge_read_slots: all_edge_reads,
                allow_store_forwarding: true,
            },
            &|v| multi_def_vregs.contains(&v),
            &|id| folded_ext_load_ids.contains(&id),
        );
    let movemask_fused = has_packed_op
        && fuse_movemask_bitwise_ops(
            function,
            environment,
            packed_keys,
            vec128_class,
            multi_def_vregs,
        );
    if movemask_fused {
        dce_scratch.run(
            function,
            cleanup::DceInputs {
                slot_sizes,
                non_escaping_slots: all_non_escaping,
                structural_edge_read_slots: all_edge_reads,
                allow_store_forwarding: true,
            },
            &|v| multi_def_vregs.contains(&v),
            &|id| folded_ext_load_ids.contains(&id),
        );
    }
    if mid_dce_changed || movemask_fused {
        machine_fresh = false;
        dirty_for_machine = true;
        dirty_since_renumber = true;
    }

    // Reconcile memory_accesses after rewrites/deletions before contraction/renumbering.
    if dirty_since_renumber || has_mem_delete {
        reconcile_memory_accesses_with(function, |_| None, |id| mem_delete.contains(&id));
        prune_dead_metadata(function);
        renumber_function(function);
    }

    // Contract empty EdgeTransfer/Jump blocks left by vector promotion and merge
    // single-predecessor jump chains, then run one final boolean/DCE cleanup.
    let copy_i64_row = environment
        .constraint(keys.copy_i64)
        .ok_or(StructuralRewriteError::MissingConstraint(keys.copy_i64))?;
    let copy_128 = packed_keys.copy_128_reg.and_then(|key| {
        environment
            .constraint(key)
            .map(|row| (key, row, vec128_class))
    });
    let copy_256 = keys.packed_copy_256_reg.and_then(|key| {
        environment
            .constraint(key)
            .and_then(|row| row.operands.first().map(|op| (key, row, op.class)))
    });
    let copy_512 = keys.packed_copy_512_reg.and_then(|key| {
        environment.constraint(key).and_then(|row| {
            row.operands
                .first()
                .map(|operand| (key, row, operand.class))
        })
    });
    let edge_copy_rows = crate::selected_rewrites::cfg_cleanup::EdgeCopyRows {
        copy_i64_row,
        copy_i64_class: gpr64_class,
        copy_128,
        copy_256,
        copy_512,
    };
    let blocks_before = function.blocks.len();
    let threaded = crate::selected_rewrites::cfg_cleanup::thread_trivial_jump_blocks_with_scratch(
        function,
        cfg_cleanup_scratch,
    );
    crate::selected_rewrites::cfg_cleanup::fold_edge_transfer_chains_with_scratch(
        function,
        &edge_copy_rows,
        cfg_cleanup_scratch,
    )?;
    crate::selected_rewrites::cfg_cleanup::merge_single_predecessor_blocks_with_scratch(
        function,
        cfg_cleanup_scratch,
    );
    let threaded_after =
        crate::selected_rewrites::cfg_cleanup::thread_trivial_jump_blocks_with_scratch(
            function,
            cfg_cleanup_scratch,
        );
    let mut multi_def_fresh = false;
    let mut cfg_mutated = false;
    if threaded || threaded_after || function.blocks.len() != blocks_before {
        machine_fresh = false;
        cfg_mutated = true;
        slot_analysis::collect_multi_def_vregs_into(function, multi_def_scratch, multi_def_vregs);
        let inner_fold1 = cleanup::fold_scalar_immediates_with_scratch(
            function,
            environment,
            keys,
            |v| multi_def_vregs.contains(&v),
            scalar_imm_scratch,
        );
        let inner_bool1 = cleanup::fold_boolean_branches_with_scratch(
            function,
            environment,
            |v| multi_def_vregs.contains(&v),
            boolean_branch_scratch,
        );
        let inner_dce1 = dce_scratch.run(
            function,
            cleanup::DceInputs {
                slot_sizes,
                non_escaping_slots: all_non_escaping,
                structural_edge_read_slots: all_edge_reads,
                allow_store_forwarding: true,
            },
            &|v| multi_def_vregs.contains(&v),
            &|id| folded_ext_load_ids.contains(&id),
        );
        let inner_fold2 = (inner_bool1 || inner_dce1)
            && cleanup::fold_scalar_immediates_with_scratch(
                function,
                environment,
                keys,
                |v| multi_def_vregs.contains(&v),
                scalar_imm_scratch,
            );
        let inner_bool2 = (inner_dce1 || inner_fold2)
            && cleanup::fold_boolean_branches_with_scratch(
                function,
                environment,
                |v| multi_def_vregs.contains(&v),
                boolean_branch_scratch,
            );
        let inner_const2 = cleanup::fold_constant_branches(
            function,
            environment,
            keys,
            |v| multi_def_vregs.contains(&v),
            true,
        );
        let inner_dce2 = (inner_bool2 || inner_const2)
            && dce_scratch.run(
                function,
                cleanup::DceInputs {
                    slot_sizes,
                    non_escaping_slots: all_non_escaping,
                    structural_edge_read_slots: all_edge_reads,
                    allow_store_forwarding: true,
                },
                &|v| multi_def_vregs.contains(&v),
                &|id| folded_ext_load_ids.contains(&id),
            );
        let blocks_before_merge = function.blocks.len();
        let threaded_inner =
            crate::selected_rewrites::cfg_cleanup::thread_trivial_jump_blocks_with_scratch(
                function,
                cfg_cleanup_scratch,
            );
        crate::selected_rewrites::cfg_cleanup::merge_single_predecessor_blocks_with_scratch(
            function,
            cfg_cleanup_scratch,
        );
        let inner_mutated = inner_fold1
            || inner_bool1
            || inner_dce1
            || inner_fold2
            || inner_bool2
            || inner_const2
            || inner_dce2
            || threaded_inner
            || function.blocks.len() != blocks_before_merge;
        if inner_mutated {
            slot_analysis::collect_multi_def_vregs_into(
                function,
                multi_def_scratch,
                multi_def_vregs,
            );
        }
        let mut post_merge_mem_del = false;
        let post_merge_forwarded = split_store_scratch.forward_split_store32_to_load64(
            function,
            cleanup::SplitStoreTarget {
                environment,
                keys,
                packed_keys,
                vec128_class,
                gpr64_class,
            },
            |v| multi_def_vregs.contains(&v),
            &mut next_inst_id,
            &mut next_vreg_id,
            |id| {
                mem_delete.insert(id);
                post_merge_mem_del = true;
            },
        );
        let post_merge_split = !post_merge_forwarded.is_empty() || post_merge_mem_del;
        all_non_escaping.extend(post_merge_forwarded);
        let post_merge_ror =
            cleanup::fuse_rotate_right_in_place(function, environment, keys, |v| {
                multi_def_vregs.contains(&v)
            });
        if post_merge_split || post_merge_ror {
            dce_scratch.run(
                function,
                cleanup::DceInputs {
                    slot_sizes,
                    non_escaping_slots: all_non_escaping,
                    structural_edge_read_slots: all_edge_reads,
                    allow_store_forwarding: true,
                },
                &|v| multi_def_vregs.contains(&v),
                &|id| folded_ext_load_ids.contains(&id),
            );
            cleanup::fold_scalar_immediates_with_scratch(
                function,
                environment,
                keys,
                |v| multi_def_vregs.contains(&v),
                scalar_imm_scratch,
            );
            if post_merge_split {
                dce_scratch.run(
                    function,
                    cleanup::DceInputs {
                        slot_sizes,
                        non_escaping_slots: all_non_escaping,
                        structural_edge_read_slots: all_edge_reads,
                        allow_store_forwarding: true,
                    },
                    &|v| multi_def_vregs.contains(&v),
                    &|id| folded_ext_load_ids.contains(&id),
                );
            }
        }
        reconcile_memory_accesses_with(function, |_| None, |_| false);
        prune_dead_metadata(function);
        renumber_function(function);
    } else if mid_dce_changed || movemask_fused {
        slot_analysis::collect_multi_def_vregs_into(function, multi_def_scratch, multi_def_vregs);
        if cleanup::fold_constant_branches(
            function,
            environment,
            keys,
            |v| multi_def_vregs.contains(&v),
            true,
        ) {
            machine_fresh = false;
            cfg_mutated = true;
            dce_scratch.run(
                function,
                cleanup::DceInputs {
                    slot_sizes,
                    non_escaping_slots: all_non_escaping,
                    structural_edge_read_slots: all_edge_reads,
                    allow_store_forwarding: true,
                },
                &|v| multi_def_vregs.contains(&v),
                &|id| folded_ext_load_ids.contains(&id),
            );
            crate::selected_rewrites::cfg_cleanup::thread_trivial_jump_blocks_with_scratch(
                function,
                cfg_cleanup_scratch,
            );
            crate::selected_rewrites::cfg_cleanup::merge_single_predecessor_blocks_with_scratch(
                function,
                cfg_cleanup_scratch,
            );
            reconcile_memory_accesses_with(function, |_| None, |_| false);
            prune_dead_metadata(function);
            renumber_function(function);
        } else {
            multi_def_fresh = true;
        }
    } else if !dirty_since_renumber && !has_mem_delete {
        multi_def_fresh = true;
    }

    // Fully unroll tiny constant-bound counted loops (`N = 2..8`) before
    // if-conversion and addressing-mode folding so constant induction indices
    // expose immediate-offset loads/stores and load/store pairing.
    if loop_unroll::unroll_tiny_constant_loops(function, environment, keys, gpr64_class) {
        machine_fresh = false;
        cfg_mutated = true;
        multi_def_fresh = false;
        slot_analysis::collect_multi_def_vregs_into(function, multi_def_scratch, multi_def_vregs);
        let post_unroll_slots = scratch.slots.analyze(function, slot_sizes, multi_def_vregs);
        dce_scratch.run(
            function,
            cleanup::DceInputs {
                slot_sizes,
                non_escaping_slots: &post_unroll_slots.non_escaping_slots,
                structural_edge_read_slots: &post_unroll_slots.structural_edge_read_slots,
                allow_store_forwarding: true,
            },
            &|v| multi_def_vregs.contains(&v),
            &|id| folded_ext_load_ids.contains(&id),
        );
        reconcile_memory_accesses_with(function, |_| None, |_| false);
        prune_dead_metadata(function);
        renumber_function(function);
    }

    // If-convert simple side-effect-free scalar diamonds/triangles to `SelectI64`
    // (AArch64 `csel`), collapsing chains up to 6 levels deep, then fold
    // `cset`/`SelectI64` + `cmp #0/#1` + `csel` flag reuse and `ccmp` chains
    // across fused blocks.
    let mut if_converted_any = false;
    for _ in 0..6 {
        if !if_convert::if_convert_diamonds_in(
            function,
            environment,
            keys,
            gpr64_class,
            if_convert::IfConvertOptions {
                publication,
                scratch: Some(if_convert_scratch),
                ..Default::default()
            },
        ) {
            break;
        }
        if_converted_any = true;
        prune_dead_metadata(function);
        crate::selected_rewrites::cfg_cleanup::thread_trivial_jump_blocks_with_scratch(
            function,
            cfg_cleanup_scratch,
        );
        crate::selected_rewrites::cfg_cleanup::merge_single_predecessor_blocks_with_scratch(
            function,
            cfg_cleanup_scratch,
        );
    }
    if if_convert::fold_select_flag_reuse_with_scratch(
        function,
        environment,
        keys,
        flag_reuse_scratch,
    ) {
        if_converted_any = true;
    }
    if ccmp::fold_select_chains_to_ccmp(function, environment, keys) {
        if_converted_any = true;
        if_convert::fold_select_flag_reuse_with_scratch(
            function,
            environment,
            keys,
            flag_reuse_scratch,
        );
    }
    if if_converted_any {
        machine_fresh = false;
        cfg_mutated = true;
        multi_def_fresh = false;
        slot_analysis::collect_multi_def_vregs_into(function, multi_def_scratch, multi_def_vregs);
        let post_if_slots = scratch.slots.analyze(function, slot_sizes, multi_def_vregs);
        dce_scratch.run(
            function,
            cleanup::DceInputs {
                slot_sizes,
                non_escaping_slots: &post_if_slots.non_escaping_slots,
                structural_edge_read_slots: &post_if_slots.structural_edge_read_slots,
                allow_store_forwarding: true,
            },
            &|v| multi_def_vregs.contains(&v),
            &|id| folded_ext_load_ids.contains(&id),
        );
        reconcile_memory_accesses_with(function, |_| None, |_| false);
        prune_dead_metadata(function);
        renumber_function(function);
    }

    // Re-run LICM after CFG contraction, loop unrolling, and diamond if-conversion
    // expose unique `Jump` preheaders and lower in-loop register pressure.
    // Acyclic CFGs cannot become cyclic under contraction, unrolling, or if-conversion.
    if !cfg_is_acyclic && (cfg_mutated || if_converted_any) {
        if !multi_def_fresh {
            slot_analysis::collect_multi_def_vregs_into(
                function,
                multi_def_scratch,
                multi_def_vregs,
            );
            multi_def_fresh = true;
        }
        machine.refresh(function);
        machine_fresh = true;
        if licm::hoist_invariants_for_machine(
            machine,
            function,
            environment,
            vec128_class,
            |slot| slot_sizes.get(&slot).copied().unwrap_or(0),
            |vreg| multi_def_vregs.contains(&vreg),
            licm::LicmHoistOptions {
                publication,
                scratch: Some(licm_scratch),
            },
        ) == licm::HoistOutcome::Changed
        {
            machine_fresh = false;
            multi_def_fresh = false;
            slot_analysis::collect_multi_def_vregs_into(
                function,
                multi_def_scratch,
                multi_def_vregs,
            );
            let post_licm_slots = scratch.slots.analyze(function, slot_sizes, multi_def_vregs);
            dce_scratch.run(
                function,
                cleanup::DceInputs {
                    slot_sizes,
                    non_escaping_slots: &post_licm_slots.non_escaping_slots,
                    structural_edge_read_slots: &post_licm_slots.structural_edge_read_slots,
                    allow_store_forwarding: true,
                },
                &|v| multi_def_vregs.contains(&v),
                &|id| folded_ext_load_ids.contains(&id),
            );
            reconcile_memory_accesses_with(function, |_| None, |_| false);
            prune_dead_metadata(function);
            renumber_function(function);
        }
    }

    // Fold FrameAddress, AddressOffset, and scaled-index address arithmetic
    // directly into target Load/Store addressing modes, then fuse single-use
    // x86-64 Load64/Load8 into memory-operand compare/add forms, then DCE the
    // dead address producers.
    if !multi_def_fresh {
        slot_analysis::collect_multi_def_vregs_into(function, multi_def_scratch, multi_def_vregs);
    }
    let folded_addr = address_fold_scratch.fold_load_store_addressing_modes(
        function,
        environment,
        keys,
        gpr64_class,
        &|v| multi_def_vregs.contains(&v),
        true,
    ) | address_cse::split_aarch64_large_address_offsets(function, environment);
    let post_addr_mem_remap = &mut scratch.remap;
    post_addr_mem_remap.clear();
    if folded_addr {
        slot_analysis::collect_multi_def_vregs_into(function, multi_def_scratch, multi_def_vregs);
    }
    let folded_mem_alu = address_mode_fold::fold_x86_scalar_memory_alu_operands_in(
        address_fold_scratch,
        function,
        environment,
        keys,
        |v| multi_def_vregs.contains(&v),
        |load_id, consumer_id| {
            let row = post_addr_mem_remap.row(load_id);
            row.clear();
            row.push((true, consumer_id));
        },
    );
    let remapped = original_parameters
        .as_ref()
        .and_then(|(before_machine, before_params)| {
            proved_value_ranges?.remap_parameters_from_snapshot(
                *before_machine,
                before_params,
                function,
            )
        });
    // Diamond conversion changes the CFG and invalidates block proofs.
    if !machine_fresh || cfg_mutated || folded_addr || folded_mem_alu || dirty_for_machine {
        machine.refresh(function);
    }
    let mut model = crate::aegraph::dp_extract::TargetCostModel::for_target(environment.target());
    if let Some(policy) = search_policy {
        model.search = policy.resolved();
    }
    let aeg_changed = aegraph_scratch.optimize_function(
        function,
        crate::aegraph::AeGraphTarget {
            environment,
            keys,
            gpr64_class,
            proved_value_ranges: proved_value_ranges
                .and_then(|ranges| ranges.with_remapped_parameters(remapped.as_ref())),
            model: &model,
            machine,
        },
    );
    let strength_reduced = aeg_changed
        | strength_reduce::strength_reduce_constant_multiplies(
            function,
            environment,
            keys,
            gpr64_class,
        )
        | strength_reduce::fuse_shifted_alu_and_adds(function, environment, keys, gpr64_class)
        | strength_reduce::fold_range_checks(function, environment, keys, gpr64_class);
    let cse_addr = address_cse::cse_same_block_address_offsets_and_immediates_with_scratch(
        function,
        publication,
        address_cse_scratch,
    );
    let mut post_fold = folded_addr | folded_mem_alu | strength_reduced | cse_addr;
    let mut multi_def_post_cse = if cse_addr || strength_reduced {
        slot_analysis::collect_multi_def_vregs_into(function, multi_def_scratch, multi_def_vregs);
        post_fold |= address_fold_scratch.fold_load_store_addressing_modes(
            function,
            environment,
            keys,
            gpr64_class,
            &|v| multi_def_vregs.contains(&v),
            true,
        );
        true
    } else {
        !folded_mem_alu
    };
    let mut paired_any = false;
    for (old_id, entry) in
        cleanup::pair_aarch64_packed_128_frame_transfers(function, environment, keys)
    {
        post_addr_mem_remap.row(old_id).push(entry);
        post_fold = true;
        paired_any = true;
    }
    if paired_any || !multi_def_post_cse {
        slot_analysis::collect_multi_def_vregs_into(function, multi_def_scratch, multi_def_vregs);
        multi_def_post_cse = true;
    }
    let _ = multi_def_post_cse;
    let elided_ext = cleanup_passes::fold_known_widths(
        function,
        environment,
        keys,
        |v| multi_def_vregs.contains(&v),
        proved_value_ranges,
        fold_rotates,
    );
    post_fold |= elided_ext;
    if post_fold {
        if elided_ext {
            slot_analysis::collect_multi_def_vregs_into(
                function,
                multi_def_scratch,
                multi_def_vregs,
            );
        }
        let empty_non_escaping = FlatSet::new();
        let empty_edge_reads = FlatMap::new();
        dce_scratch.run(
            function,
            cleanup::DceInputs {
                slot_sizes,
                non_escaping_slots: &empty_non_escaping,
                structural_edge_read_slots: &empty_edge_reads,
                allow_store_forwarding: true,
            },
            &|v| multi_def_vregs.contains(&v),
            &|id| folded_ext_load_ids.contains(&id),
        );
        reconcile_memory_accesses_with(function, |id| post_addr_mem_remap.get(&id), |_| false);
        prune_dead_metadata(function);
        let mut post_addr_if_converted = false;
        if folded_addr {
            for _ in 0..6 {
                if !if_convert::if_convert_diamonds_in(
                    function,
                    environment,
                    keys,
                    gpr64_class,
                    if_convert::IfConvertOptions {
                        publication,
                        scratch: Some(if_convert_scratch),
                        ..Default::default()
                    },
                ) {
                    break;
                }
                post_addr_if_converted = true;
                prune_dead_metadata(function);
                crate::selected_rewrites::cfg_cleanup::thread_trivial_jump_blocks(function);
                crate::selected_rewrites::cfg_cleanup::merge_single_predecessor_blocks(function);
            }
            if post_addr_if_converted {
                if_convert::fold_select_flag_reuse_with_scratch(
                    function,
                    environment,
                    keys,
                    flag_reuse_scratch,
                );
                if ccmp::fold_select_chains_to_ccmp(function, environment, keys) {
                    if_convert::fold_select_flag_reuse_with_scratch(
                        function,
                        environment,
                        keys,
                        flag_reuse_scratch,
                    );
                }
                slot_analysis::collect_multi_def_vregs_into(
                    function,
                    multi_def_scratch,
                    multi_def_vregs,
                );
                let post_if_slots = scratch.slots.analyze(function, slot_sizes, multi_def_vregs);
                dce_scratch.run(
                    function,
                    cleanup::DceInputs {
                        slot_sizes,
                        non_escaping_slots: &post_if_slots.non_escaping_slots,
                        structural_edge_read_slots: &post_if_slots.structural_edge_read_slots,
                        allow_store_forwarding: true,
                    },
                    &|v| multi_def_vregs.contains(&v),
                    &|id| folded_ext_load_ids.contains(&id),
                );
                reconcile_memory_accesses_with(function, |_| None, |_| false);
                prune_dead_metadata(function);
            }
        }
        if !post_addr_if_converted
            && (aeg_changed || strength_reduced)
            && if_convert::fold_select_flag_reuse_with_scratch(
                function,
                environment,
                keys,
                flag_reuse_scratch,
            )
        {
            slot_analysis::collect_multi_def_vregs_into(
                function,
                multi_def_scratch,
                multi_def_vregs,
            );
            let empty_non_escaping = FlatSet::new();
            let empty_edge_reads = FlatMap::new();
            dce_scratch.run(
                function,
                cleanup::DceInputs {
                    slot_sizes,
                    non_escaping_slots: &empty_non_escaping,
                    structural_edge_read_slots: &empty_edge_reads,
                    allow_store_forwarding: true,
                },
                &|v| multi_def_vregs.contains(&v),
                &|id| folded_ext_load_ids.contains(&id),
            );
            reconcile_memory_accesses_with(function, |_| None, |_| false);
            prune_dead_metadata(function);
        }
        renumber_function(function);
    }

    // Pair adjacent AArch64 64-bit GPR and 128-bit vector loads/stores into `ldp`/`stp`.
    if byte_store_fusion::fuse_with_scratch(function, environment, keys, &mut scratch.baseline)
        | pair_memory::pair_aarch64_loads_and_stores(function, environment, keys)
    {
        prune_dead_metadata(function);
        renumber_function(function);
    }

    // Fuse trailing `CompareI64Zero` / `CompareI64Immediate(0)` + `b.eq`/`b.ne`
    // pairs exposed by inlining, immediate folding, and boolean branch folding
    // into single-instruction AArch64 `cbz`/`cbnz`.
    if cleanup::fuse_compare_zero_branches(function, environment, keys) {
        prune_dead_metadata(function);
        renumber_function(function);
    }
    Ok(true)
}
