// Per-function and per-block packed SIMD promotion, BMI2/AVX feature-proven
// rewrites, and `PackedRegKeys` / `PackedOpSpec` tables. Mirrors the Omega
// `block-promotion/` and `block-state/` modules.

use super::*;

/// Visit only blocks where every incoming path establishes the feature.
/// Compute call-site proofs before mutating the selected functions.
pub(super) fn for_each_proven_x86_block(
    functions: &mut [SelectedFunction],
    entries: &[target::X86FeatureSet],
    machines: &mut MachineContexts<'_>,
    feature: target::X86TargetFeature,
    promote: impl Fn(&mut selected_instructions::SelectedBlock) + Sync,
) {
    let contracts = machines.contracts();
    if machines.environment().target().architecture != target::Architecture::X86_64 {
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
    for item in functions.iter_mut().zip(entries.iter()) {
        run(machines, item);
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
    if let Some(contracts) = contracts {
        promote_bmi2_shifts_with_entries(
            functions,
            &entries,
            &mut MachineContexts::new(contracts, environment),
            keys,
        );
    }
}

pub(super) fn promote_bmi2_shifts_with_entries(
    functions: &mut [SelectedFunction],
    entries: &[target::X86FeatureSet],
    machines: &mut MachineContexts<'_>,
    keys: &SelectedConstraintKeys,
) {
    let environment = machines.environment();
    // The x86 add constraint describes the untied GPR use/use/def shape
    // shared with LEA. Flag effects belong to the selected operation.
    let Some(shift_row) = environment.constraint(keys.add_i64) else {
        return;
    };
    for_each_proven_x86_block(
        functions,
        entries,
        machines,
        target::X86TargetFeature::Bmi2,
        |block| {
            promote_block_shifts(block, shift_row);
        },
    );
}

/// Untie variable shifts before speculation only for a deployment guarantee.
/// A branch-local CPU probe can authorize the late rewrite but cannot
/// authorize hoisting an instruction above the probe.
pub(super) fn prepare_diamond_shifts(
    function: &mut SelectedFunction,
    deployment: target::X86FeatureSet,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
) -> bool {
    if environment.target().architecture != target::Architecture::X86_64
        || !deployment.contains(target::X86TargetFeature::Bmi2)
        || function.blocks.len() < 3
    {
        return false;
    }
    let Some(shift_row) = environment.constraint(keys.add_i64) else {
        return false;
    };
    let mut changed = false;
    for block in &mut function.blocks {
        changed |= promote_block_shifts(block, shift_row);
    }
    changed
}

fn promote_block_shifts(
    block: &mut SelectedBlock,
    shift_row: &RegisterInstructionConstraint,
) -> bool {
    use selected_instructions::instructions::Bmi2ShiftDirection as Dir;
    let mut changed = false;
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
            changed = true;
            inst.kind = new_kind;
            inst.constraint = shift_row.key;
            for operand in &mut inst.operands {
                operand.fixed_view = None;
                operand.early_clobber = false;
                operand.tied_to = None;
            }
            inst.implicit_uses = (shift_row.implicit_uses).as_slice().into();
            inst.implicit_defs = (shift_row.implicit_defs).as_slice().into();
            inst.clobbers = (shift_row.clobbers).as_slice().into();
        }
    }
    changed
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
    if let Some(contracts) = contracts {
        promote_avx_byte_loops_with_entries(
            functions,
            &entries,
            &mut MachineContexts::new(contracts, environment),
            keys,
        );
    }
}

pub(super) fn promote_avx_byte_loops_with_entries(
    functions: &mut [SelectedFunction],
    entries: &[target::X86FeatureSet],
    machines: &mut MachineContexts<'_>,
    keys: &SelectedConstraintKeys,
) {
    let environment = machines.environment();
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
        machines,
        target::X86TargetFeature::Avx2,
        |block| {
            for instruction in &mut block.instructions {
                if instruction.kind == SelectedInstructionKind::CopyBytes {
                    instruction.kind = SelectedInstructionKind::VectorCopyBytes;
                    instruction.constraint = vector_copy_key;
                    instruction.implicit_uses = (vector_copy_row.implicit_uses.as_slice()).into();
                    instruction.implicit_defs = (vector_copy_row.implicit_defs.as_slice()).into();
                    instruction.clobbers = (vector_copy_row.clobbers.as_slice()).into();
                } else if instruction.kind == SelectedInstructionKind::ZeroBytes {
                    instruction.kind = SelectedInstructionKind::VectorZeroBytes;
                    instruction.constraint = vector_zero_key;
                    instruction.implicit_uses = (vector_zero_row.implicit_uses.as_slice()).into();
                    instruction.implicit_defs = (vector_zero_row.implicit_defs.as_slice()).into();
                    instruction.clobbers = (vector_zero_row.clobbers.as_slice()).into();
                }
            }
        },
    );
}

#[derive(Clone, Copy)]
pub(crate) struct PackedRegKeys {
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
        SelectedInstructionKind::PackedCmpEqU8x16 => Some(PackedOpSpec {
            in_widths: [16, 16, 0],
            in_count: 2,
            out_bytes: 16,
        }),
        SelectedInstructionKind::PackedMovemaskU8x16 => Some(PackedOpSpec {
            in_widths: [16, 0, 0],
            in_count: 1,
            out_bytes: 4,
        }),
        SelectedInstructionKind::PackedLoadI16x4ZeroExtend => Some(PackedOpSpec {
            in_widths: [8, 0, 0],
            in_count: 1,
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
        &'a mut Option<Arc<SelectedValueRanges>>,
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
    const_branch: cleanup::ConstBranchScratch,
    address_fold: address_mode_fold::AddressFoldScratch,
    address_cse: address_cse::AddressCseScratch,
    multi_def: slot_analysis::MultiDefScratch,
    multi_def_set: VregSet,
    slot_sizes: SlotMap<usize>,
    mem_delete: InstSet,
    folded_ext_load_ids: InstSet,
    compaction: selected_instructions::compaction::CompactionScratch,
    reconcile: cleanup::ReconcileScratch,
    cycle_succ_buf: Vec<usize>,
    cycle_succ_ranges: Vec<(usize, usize)>,
    cycle_color: Vec<u8>,
    cycle_stack: Vec<(usize, usize)>,
}

const OP_SHIFT_IMM: u32 = 1 << 0;
const OP_MULTIPLY: u32 = 1 << 1;
const OP_SELECT: u32 = 1 << 2;
const OP_COMPARE_OR_BOOL: u32 = 1 << 3;
const OP_ADDR_OR_MEM: u32 = 1 << 4;
const OP_LOCAL_SLOT_STORE: u32 = 1 << 5;
const OP_COND_BRANCH: u32 = 1 << 6;
const OP_WIDE_LOAD: u32 = 1 << 7;
const OP_FOREIGN_CALL: u32 = 1 << 8;
const OP_CONST_IMM: u32 = 1 << 9;
const OP_SPLIT_STORE: u32 = 1 << 10;
const OP_ADDR_CSE: u32 = 1 << 11;
const OP_WIDTH_EXT_OR_MASK: u32 = 1 << 12;
const OP_BITWISE_OR: u32 = 1 << 13;
const OP_BYTE_STORE: u32 = 1 << 14;
const OP_PACKED: u32 = 1 << 15;
const OP_CPU_PROBE: u32 = 1 << 16;
const OP_AEGRAPH_PURE: u32 = 1 << 17;
const OP_AEGRAPH_BITWISE_ROOT: u32 = 1 << 18;

#[inline]
fn inst_is_packed_op(kind: &SelectedInstructionKind) -> bool {
    packed_op_spec(kind).is_some()
        || matches!(
            kind,
            SelectedInstructionKind::PackedLoad512 { .. }
                | SelectedInstructionKind::PackedStore512 { .. }
        )
        || vec256_promotion::is_vec256_instruction(kind)
        || matches!(
            kind,
            SelectedInstructionKind::PackedLoad128 { .. }
                | SelectedInstructionKind::PackedLoad64ZeroExtend { .. }
                | SelectedInstructionKind::PackedLoad32ZeroExtend { .. }
                | SelectedInstructionKind::PackedStore32 { .. }
                | SelectedInstructionKind::PackedStore64 { .. }
                | SelectedInstructionKind::PackedStore128 { .. }
                | SelectedInstructionKind::PackedToGpr64
                | SelectedInstructionKind::PackedHighToGpr64
                | SelectedInstructionKind::PackedLaneToGpr { .. }
                | SelectedInstructionKind::PackedMovemaskU8x16Reg
                | SelectedInstructionKind::PackedMovemaskU8x32Reg
                | SelectedInstructionKind::PackedMovemaskU32x4Reg
                | SelectedInstructionKind::PackedMovemaskU64x2Reg
                | SelectedInstructionKind::PackedReduceIntReg { .. }
                | SelectedInstructionKind::PackedReduceFloatReg { .. }
                | SelectedInstructionKind::PackedFromGpr64Pair
        )
}

fn scan_function_op_mask(function: &SelectedFunction) -> u32 {
    let mut mask = 0u32;
    for block in &function.blocks {
        if !matches!(
            block.terminator,
            selected_instructions::SelectedTerminator::Jump { .. }
                | selected_instructions::SelectedTerminator::Return { .. }
                | selected_instructions::SelectedTerminator::TailCall { .. }
                | selected_instructions::SelectedTerminator::Crash { .. }
                | selected_instructions::SelectedTerminator::InvokeNoNormal { .. }
        ) {
            mask |= OP_COND_BRANCH;
        }
        for (inst_idx, inst) in block.instructions.iter().enumerate() {
            if (mask & OP_PACKED) == 0 && inst_is_packed_op(&inst.kind) {
                mask |= OP_PACKED;
            }
            if (mask & OP_AEGRAPH_PURE) == 0
                && crate::aegraph::admission::might_be_pure_aegraph_kind(inst.kind)
            {
                mask |= OP_AEGRAPH_PURE;
            }
            if (mask & OP_AEGRAPH_BITWISE_ROOT) == 0
                && inst_idx > 0
                && crate::aegraph::dp_extract::bitwise::might_be_eligible_root(inst.kind)
            {
                mask |= OP_AEGRAPH_BITWISE_ROOT;
            }
            #[allow(
                clippy::wildcard_enum_match_arm,
                reason = "subset summary over SelectedInstructionKind for conservative pass gating"
            )]
            match inst.kind {
                SelectedInstructionKind::RegisterAccess {
                    operation: selected_instructions::RegisterOperation::CpuFeatureProbe(_),
                } => {
                    mask |= OP_CPU_PROBE;
                }
                SelectedInstructionKind::NormalizedForeignCall { .. } => {
                    mask |= OP_FOREIGN_CALL;
                }
                SelectedInstructionKind::MaterializeI64 { .. } => {
                    mask |= OP_CONST_IMM | OP_ADDR_CSE;
                }
                SelectedInstructionKind::SignExtendI8
                | SelectedInstructionKind::SignExtendI16
                | SelectedInstructionKind::SignExtendI32
                | SelectedInstructionKind::ZeroExtendU8
                | SelectedInstructionKind::ZeroExtendU16
                | SelectedInstructionKind::ZeroExtendU32
                | SelectedInstructionKind::BitwiseAndI64Immediate { .. }
                | SelectedInstructionKind::BitwiseAndI64Mask { .. } => {
                    mask |= OP_WIDTH_EXT_OR_MASK;
                }
                SelectedInstructionKind::BitwiseOrI64 => {
                    mask |= OP_BITWISE_OR;
                }
                SelectedInstructionKind::ExtractBitsU64 {
                    shift: 0,
                    width: 32,
                    ..
                } => {
                    mask |= OP_SHIFT_IMM | OP_WIDTH_EXT_OR_MASK;
                }
                SelectedInstructionKind::ExtractBitsU64 { shift: 0, .. } => {
                    mask |= OP_WIDTH_EXT_OR_MASK;
                }
                SelectedInstructionKind::ShiftLeftI64Immediate { .. }
                | SelectedInstructionKind::ShiftRightU64Immediate { .. }
                | SelectedInstructionKind::ShiftRightI64Immediate { .. }
                | SelectedInstructionKind::ShiftedAluI64 { .. }
                | SelectedInstructionKind::AddShiftedLeftI64 { .. }
                | SelectedInstructionKind::ShiftedAluI32 {
                    op: selected_instructions::ShiftedAluOp::BitwiseAnd,
                    ..
                }
                | SelectedInstructionKind::ExtractBitsU64 { width: 32, .. } => {
                    mask |= OP_SHIFT_IMM;
                }
                SelectedInstructionKind::WrappingMultiplyI64
                | SelectedInstructionKind::ExactMultiplyI64 { .. } => {
                    mask |= OP_MULTIPLY;
                }
                SelectedInstructionKind::SelectI64 { .. } => {
                    mask |= OP_SELECT;
                }
                SelectedInstructionKind::MaterializeBooleanEqual
                | SelectedInstructionKind::MaterializeBooleanNotEqual
                | SelectedInstructionKind::MaterializeBooleanU64LessThan
                | SelectedInstructionKind::MaterializeBooleanI64LessThan
                | SelectedInstructionKind::MaterializeBooleanU64LessOrEqual
                | SelectedInstructionKind::MaterializeBooleanI64LessOrEqual
                | SelectedInstructionKind::CompareI64
                | SelectedInstructionKind::CompareI64Immediate { .. }
                | SelectedInstructionKind::CompareI64Zero
                | SelectedInstructionKind::CompareShiftedI64 { .. }
                | SelectedInstructionKind::CompareShiftedI32 { .. }
                | SelectedInstructionKind::TestShiftedI64 { .. }
                | SelectedInstructionKind::TestShiftedI32 { .. }
                | SelectedInstructionKind::ConditionalCompareI64 { .. }
                | SelectedInstructionKind::ConditionalCompareI64Immediate { .. } => {
                    mask |= OP_COMPARE_OR_BOOL;
                }
                SelectedInstructionKind::Store32Frame { .. }
                | SelectedInstructionKind::PackedStore32 { .. }
                | SelectedInstructionKind::PackedStore64 { .. }
                | SelectedInstructionKind::PackedStore128 { .. }
                | SelectedInstructionKind::PackedStore128Frame { .. } => {
                    mask |= OP_ADDR_OR_MEM | OP_LOCAL_SLOT_STORE | OP_SPLIT_STORE;
                }
                SelectedInstructionKind::Store { byte_size: 4, .. } => {
                    mask |= OP_ADDR_OR_MEM | OP_LOCAL_SLOT_STORE | OP_SPLIT_STORE;
                }
                SelectedInstructionKind::Store { byte_size: 1, .. }
                | SelectedInstructionKind::StoreIndexed {
                    byte_size: 1,
                    byte_offset: 0,
                    scale: 1,
                } => {
                    mask |= OP_ADDR_OR_MEM | OP_LOCAL_SLOT_STORE | OP_BYTE_STORE;
                }
                SelectedInstructionKind::Store8Frame { .. }
                | SelectedInstructionKind::Store16Frame { .. }
                | SelectedInstructionKind::PackedStore256Frame { .. }
                | SelectedInstructionKind::PackedStore512Frame { .. }
                | SelectedInstructionKind::Store { .. }
                | SelectedInstructionKind::StoreIndexed { .. }
                | SelectedInstructionKind::Store64 { .. }
                | SelectedInstructionKind::PackedStore256 { .. }
                | SelectedInstructionKind::PackedStore512 { .. }
                | SelectedInstructionKind::ZeroBytes
                | SelectedInstructionKind::CopyBytes => {
                    mask |= OP_ADDR_OR_MEM | OP_LOCAL_SLOT_STORE;
                }
                SelectedInstructionKind::Load32 { .. }
                | SelectedInstructionKind::Load32Frame { .. }
                | SelectedInstructionKind::Load64 { .. }
                | SelectedInstructionKind::Load64Frame { .. }
                | SelectedInstructionKind::LoadIndexed { .. }
                | SelectedInstructionKind::PackedLoad64ZeroExtend { .. }
                | SelectedInstructionKind::PackedLoad128 { .. }
                | SelectedInstructionKind::PackedLoad128Frame { .. }
                | SelectedInstructionKind::PackedLoad256 { .. }
                | SelectedInstructionKind::PackedLoad256Frame { .. }
                | SelectedInstructionKind::PackedLoad512 { .. }
                | SelectedInstructionKind::PackedLoad512Frame { .. } => {
                    mask |= OP_ADDR_OR_MEM | OP_WIDE_LOAD;
                }
                SelectedInstructionKind::AddressOffset { .. } => {
                    mask |= OP_ADDR_OR_MEM | OP_ADDR_CSE;
                }
                SelectedInstructionKind::FrameAddress { .. }
                | SelectedInstructionKind::Load8 { .. }
                | SelectedInstructionKind::Load16 { .. }
                | SelectedInstructionKind::Load8Frame { .. }
                | SelectedInstructionKind::Load16Frame { .. }
                | SelectedInstructionKind::PackedLoad32ZeroExtend { .. }
                | SelectedInstructionKind::PackedLoad32ZeroExtendIndexed => {
                    mask |= OP_ADDR_OR_MEM;
                }
                _ => {}
            }
        }
    }
    mask
}

fn cfg_has_cycle_with_scratch(
    function: &SelectedFunction,
    succ_buf: &mut Vec<usize>,
    succ_ranges: &mut Vec<(usize, usize)>,
    color: &mut Vec<u8>,
    stack: &mut Vec<(usize, usize)>,
) -> bool {
    let block_count = function.blocks.len();
    if block_count == 0 {
        return false;
    }
    if block_count == 1 {
        let entry_id = function.blocks[0].id;
        return terminator_successors(&function.blocks[0].terminator)
            .into_iter()
            .any(|successor| successor.block == entry_id);
    }
    // Assume cyclic (fail safe) if block IDs are not dense positions.
    let ids_are_positions = function
        .blocks
        .iter()
        .enumerate()
        .all(|(position, block)| block.id.0 as usize == position);
    if !ids_are_positions {
        return true;
    }
    let entry_index = function.entry_block.0 as usize;
    if entry_index >= block_count {
        return true;
    }
    succ_buf.clear();
    succ_ranges.clear();
    for block in &function.blocks {
        let start = succ_buf.len();
        for successor in terminator_successors(&block.terminator) {
            let target = successor.block.0 as usize;
            if target < block_count {
                succ_buf.push(target);
            }
        }
        succ_ranges.push((start, succ_buf.len()));
    }
    // 0 = unvisited, 1 = on DFS stack, 2 = finished.
    color.clear();
    color.resize(block_count, 0u8);
    stack.clear();
    color[entry_index] = 1;
    stack.push((entry_index, succ_ranges[entry_index].0));
    while let Some((node, next_edge)) = stack.last_mut() {
        let end = succ_ranges[*node].1;
        if *next_edge < end {
            let target = succ_buf[*next_edge];
            *next_edge += 1;
            match color[target] {
                1 => return true,
                0 => {
                    color[target] = 1;
                    stack.push((target, succ_ranges[target].0));
                }
                _ => {}
            }
        } else {
            color[*node] = 2;
            stack.pop();
        }
    }
    false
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
    emit_rows: Option<&crate::aegraph::EmitRows<'_>>,
    scratch: &mut PromoteScratch,
) -> Result<(bool, bool), StructuralRewriteError> {
    if function.blocks.is_empty() {
        return Ok((false, true));
    }
    let target_arch = environment.target().architecture;
    let is_aarch64 = target_arch == target::Architecture::Aarch64;
    let is_x86_64 = target_arch == target::Architecture::X86_64;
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
    let multi_def_set = &mut scratch.multi_def_set;
    let slot_sizes = &mut scratch.slot_sizes;
    let mem_delete = &mut scratch.mem_delete;
    let folded_ext_load_ids = &mut scratch.folded_ext_load_ids;
    let compaction_scratch = &mut scratch.compaction;
    let reconcile_scratch = &mut scratch.reconcile;
    let mut baseline;
    let (selected_value_ranges, program, publication, machine) = match mode {
        PromotionMode::Explicit(ranges, Some((program, machine))) => {
            (ranges, Some(program), Some(program.publication()), machine)
        }
        PromotionMode::Explicit(ranges, None) => {
            baseline = FunctionMachineContext::baseline(function, environment);
            (ranges, None, None, &mut baseline)
        }
    };
    let fold_rotates = true;
    let initial_ranges = program.and_then(|contracts| {
        crate::aegraph::EntryRanges::for_streamed_machine(
            contracts,
            function.machine,
            selected_value_ranges.as_deref(),
        )
    });
    let mut op_mask = scan_function_op_mask(function);
    let initial_has_probe = (op_mask & OP_CPU_PROBE) != 0;
    let has_foreign_call = (op_mask & OP_FOREIGN_CALL) != 0;
    let mut has_packed_op = (op_mask & OP_PACKED) != 0;
    if has_foreign_call && !has_packed_op {
        let model = crate::aegraph::dp_extract::TargetCostModel::for_machine(machine);
        let changed = aegraph_scratch.optimize_function(
            function,
            crate::aegraph::AeGraphTarget {
                environment,
                keys,
                gpr64_class,
                proved_value_ranges: initial_ranges,
                model: &model,
                machine,
                known_has_candidate: (op_mask & OP_AEGRAPH_PURE) != 0,
                emit_rows,
            },
        );
        if changed {
            compaction_scratch.compact(function, selected_value_ranges.as_mut().map(Arc::make_mut));
        }
        let cfg_is_acyclic = !cfg_has_cycle_with_scratch(
            function,
            &mut scratch.cycle_succ_buf,
            &mut scratch.cycle_succ_ranges,
            &mut scratch.cycle_color,
            &mut scratch.cycle_stack,
        );
        return Ok((changed, cfg_is_acyclic));
    }

    // In debug builds, independently cross-check ABI identity against the
    // full compaction maps used below. This does not restrict results to inputs.
    let original_parameters = initial_ranges
        .filter(|_| cfg!(debug_assertions))
        .and_then(crate::aegraph::EntryRanges::selected)
        .filter(|ranges| !ranges.register_ranges.is_empty())
        .map(|ranges| {
            (
                ranges.clone(),
                crate::aegraph::EntryRanges::snapshot_parameters(function),
            )
        });
    let mut mutated = false;
    slot_analysis::collect_multi_def_vregs_into(function, multi_def_scratch, multi_def_set);
    let multi_def_vregs = multi_def_set;
    mutated |= cleanup::fold_scalar_immediates_with_scratch(
        function,
        environment,
        keys,
        |v| multi_def_vregs.contains(&v),
        scalar_imm_scratch,
    );
    if (op_mask & (OP_COMPARE_OR_BOOL | OP_COND_BRANCH)) != 0
        && cleanup::fold_boolean_branches_with_scratch(
            function,
            environment,
            |v| multi_def_vregs.contains(&v),
            boolean_branch_scratch,
        )
    {
        mutated = true;
        cleanup::fold_scalar_immediates_with_scratch(
            function,
            environment,
            keys,
            |v| multi_def_vregs.contains(&v),
            scalar_imm_scratch,
        );
    }
    let pre_ror = (op_mask & OP_SHIFT_IMM) != 0
        && cleanup::fuse_rotate_right_in_place(function, environment, keys, |v| {
            multi_def_vregs.contains(&v)
        });
    mutated |= pre_ror;
    if (op_mask & OP_COND_BRANCH) != 0
        && cleanup::fold_constant_branches_with_scratch(
            function,
            environment,
            keys,
            |v| multi_def_vregs.contains(&v),
            true,
            &mut scratch.const_branch,
        )
    {
        mutated = true;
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
        cleanup::reconcile_memory_accesses_with_scratch(
            function,
            |_| None,
            |_| false,
            reconcile_scratch,
        );
        compaction_scratch.compact(function, selected_value_ranges.as_mut().map(Arc::make_mut));
        crate::selected_rewrites::cfg_cleanup::thread_trivial_jump_blocks_with_scratch(
            function,
            cfg_cleanup_scratch,
        );
        let et_folded =
            crate::selected_rewrites::cfg_cleanup::fold_edge_transfer_chains_with_scratch(
                function,
                &edge_copy_rows,
                cfg_cleanup_scratch,
            )?;
        let merged_blocks =
            crate::selected_rewrites::cfg_cleanup::merge_single_predecessor_blocks_with_scratch(
                function,
                cfg_cleanup_scratch,
            );
        if et_folded || merged_blocks {
            crate::selected_rewrites::cfg_cleanup::thread_trivial_jump_blocks_with_scratch(
                function,
                cfg_cleanup_scratch,
            );
        }
        cleanup::reconcile_memory_accesses_with_scratch(
            function,
            |_| None,
            |_| false,
            reconcile_scratch,
        );
        compaction_scratch.compact(function, selected_value_ranges.as_mut().map(Arc::make_mut));
        slot_analysis::collect_multi_def_vregs_into(function, multi_def_scratch, multi_def_vregs);
    }
    slot_sizes.clear();
    for slot in &function.local_storage_slots {
        slot_sizes.insert(slot.id, slot.byte_size as usize);
    }
    let pre_slot_analysis = if function.local_storage_slots.is_empty() {
        scratch.slots.empty()
    } else {
        scratch.slots.analyze(function, slot_sizes, multi_def_vregs)
    };
    folded_ext_load_ids.clear();
    let pre_dce = dce_scratch.run_detailed(
        function,
        cleanup::DceInputs {
            slot_sizes,
            non_escaping_slots: &pre_slot_analysis.non_escaping_slots,
            structural_edge_read_slots: &pre_slot_analysis.structural_edge_read_slots,
            allow_store_forwarding: true,
            run_dse: true,
        },
        &multi_def_vregs.membership(),
        &folded_ext_load_ids.membership(),
    );
    let pre_dce_changed = pre_dce.changed;
    mutated |= pre_dce_changed;

    let pre_non_escaping_count = pre_slot_analysis.non_escaping_slots.iter().len();
    let slot_analysis = if pre_dce.deleted_mem_or_addr && !function.local_storage_slots.is_empty() {
        slot_analysis::collect_multi_def_vregs_into(function, multi_def_scratch, multi_def_vregs);
        scratch.slots.analyze(function, slot_sizes, multi_def_vregs)
    } else {
        pre_slot_analysis
    };
    let newly_non_escaping = slot_analysis.non_escaping_slots.iter().len() > pre_non_escaping_count;
    let mut dirty_for_machine = pre_dce_changed || pre_ror;
    let mut dirty_since_renumber = pre_dce_changed || pre_ror;
    let mut multi_def_dirty = pre_dce_changed && !pre_dce.deleted_mem_or_addr;
    let mut next_ids: Option<(u32, u32)> = None;
    fn ensure_next_ids<'a>(
        next_ids: &'a mut Option<(u32, u32)>,
        function: &SelectedFunction,
    ) -> &'a mut (u32, u32) {
        next_ids.get_or_insert_with(|| {
            let next_inst_id = function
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
            let next_vreg_id = function
                .virtual_registers
                .iter()
                .map(|register| register.id.0)
                .max()
                .map_or(0, |max_id| max_id + 1);
            (next_inst_id, next_vreg_id)
        })
    }
    mem_delete.clear();

    let all_non_escaping = &mut slot_analysis.non_escaping_slots;
    let split_forwarded_slots = if !function.local_storage_slots.is_empty()
        && (op_mask & OP_SPLIT_STORE) != 0
        && (op_mask & OP_WIDE_LOAD) != 0
    {
        let (next_inst_id, next_vreg_id) = ensure_next_ids(&mut next_ids, function);
        split_store_scratch.forward_split_store32_to_load64(
            function,
            cleanup::SplitStoreTarget {
                environment,
                keys,
                packed_keys,
                vec128_class,
                gpr64_class,
            },
            |v| multi_def_vregs.contains(&v),
            next_inst_id,
            next_vreg_id,
            |id| {
                mem_delete.insert(id);
            },
        )
    } else {
        Vec::new()
    };
    let split_forwarded_any = !split_forwarded_slots.is_empty();
    has_packed_op |= split_forwarded_any;
    let has_mem_delete = !mem_delete.is_empty();
    all_non_escaping.extend(split_forwarded_slots);
    let all_edge_reads = &slot_analysis.structural_edge_read_slots;

    // Re-run DCE + DSE whenever `forward_split_store32_to_load64` created new
    // work/deletions or `pre_dce` unlocked newly non-escaping local slots.
    if split_forwarded_any || has_mem_delete || newly_non_escaping {
        mutated = true;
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
                run_dse: true,
            },
            &multi_def_vregs.membership(),
            &folded_ext_load_ids.membership(),
        );
    }

    // Hoist loop-invariant constants, bit-transfers, and immutable vector/scalar loads
    // out of call-free natural loops.
    let (mut machine_fresh, cfg_is_acyclic, licm1_outcome) = if cfg_has_cycle_with_scratch(
        function,
        &mut scratch.cycle_succ_buf,
        &mut scratch.cycle_succ_ranges,
        &mut scratch.cycle_color,
        &mut scratch.cycle_stack,
    ) {
        if initial_has_probe {
            machine.refresh(function);
        } else {
            machine.refresh_without_probes(function);
        }
        let outcome = licm::hoist_invariants_for_machine(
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
        (true, outcome == licm::HoistOutcome::Acyclic, outcome)
    } else {
        (false, true, licm::HoistOutcome::Acyclic)
    };
    if licm1_outcome == licm::HoistOutcome::Changed {
        if licm_scratch.has_invalidated()
            && let Some(ranges) = selected_value_ranges.as_mut()
        {
            Arc::make_mut(ranges)
                .remap_registers(|old| (!licm_scratch.invalidated(old)).then_some(old));
        }
        mutated = true;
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
                run_dse: true,
            },
            &multi_def_vregs.membership(),
            &folded_ext_load_ids.membership(),
        );
    }

    // Split memory-staged AArch64 `ld3`/`ld4`/`st3`/`st4` transposes at their
    // non-escaping staging slot and retarget staged interleave outputs to their
    // copy-out destination; store-to-load forwarding and dead-store elimination
    // then keep the planes in vector registers.
    if is_aarch64
        && has_packed_op
        && structure_transpose::promote_structure_transposes(
            function,
            environment,
            packed_keys,
            all_non_escaping,
            all_edge_reads,
            |v| multi_def_vregs.contains(&v),
        )
    {
        mutated = true;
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
                run_dse: true,
            },
            &multi_def_vregs.membership(),
            &folded_ext_load_ids.membership(),
        );
    }

    // Fuse packed register operations after eliminating dead local stores,
    // so promoted definitions have accurate single-use counts.
    if has_packed_op
        && cleanup::fuse_packed_reg_ops(function, environment, packed_keys, |v| {
            multi_def_vregs.contains(&v)
        })
    {
        mutated = true;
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
                run_dse: true,
            },
            &multi_def_vregs.membership(),
            &folded_ext_load_ids.membership(),
        );
    }

    if multi_def_dirty {
        slot_analysis::collect_multi_def_vregs_into(function, multi_def_scratch, multi_def_vregs);
    }
    let split_tbl = if has_packed_op {
        let (next_inst_id, next_vreg_id) = ensure_next_ids(&mut next_ids, function);
        cleanup::split_x86_tbl_u8x16(
            function,
            environment,
            keys,
            publication,
            vec128_class,
            |v| multi_def_vregs.contains(&v),
            (next_inst_id, next_vreg_id, folded_ext_load_ids),
        )
    } else {
        false
    };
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
        && (op_mask & (OP_COMPARE_OR_BOOL | OP_COND_BRANCH)) != 0
        && cleanup::fold_boolean_branches_with_scratch(
            function,
            environment,
            |v| multi_def_vregs.contains(&v),
            boolean_branch_scratch,
        );
    let mid_const = run_mid_scalar
        && (op_mask & OP_COND_BRANCH) != 0
        && cleanup::fold_constant_branches_with_scratch(
            function,
            environment,
            keys,
            |v| multi_def_vregs.contains(&v),
            true,
            &mut scratch.const_branch,
        );
    let mid_ror = run_mid_scalar
        && (op_mask & OP_SHIFT_IMM) != 0
        && cleanup::fuse_rotate_right_in_place(function, environment, keys, |v| {
            multi_def_vregs.contains(&v)
        });
    let mid_rewrote = split_tbl || elided_mul || mid_fold || mid_bool || mid_const || mid_ror;
    if mid_rewrote {
        mutated = true;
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
                run_dse: split_tbl || elided_mul || mid_const,
            },
            &multi_def_vregs.membership(),
            &folded_ext_load_ids.membership(),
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
        mutated = true;
        dce_scratch.run(
            function,
            cleanup::DceInputs {
                slot_sizes,
                non_escaping_slots: all_non_escaping,
                structural_edge_read_slots: all_edge_reads,
                allow_store_forwarding: true,
                run_dse: true,
            },
            &multi_def_vregs.membership(),
            &folded_ext_load_ids.membership(),
        );
    }
    if mid_dce_changed || movemask_fused {
        mutated = true;
        machine_fresh = false;
        dirty_for_machine = true;
        dirty_since_renumber = true;
    }

    // Reconcile memory_accesses after rewrites/deletions before contraction/renumbering.
    if dirty_since_renumber || has_mem_delete {
        cleanup::reconcile_memory_accesses_with_scratch(
            function,
            |_| None,
            |id| mem_delete.contains(&id),
            reconcile_scratch,
        );
        compaction_scratch.compact(function, selected_value_ranges.as_mut().map(Arc::make_mut));
    }

    // Contract empty EdgeTransfer/Jump blocks left by vector promotion and merge
    // single-predecessor jump chains, then run one final boolean/DCE cleanup.
    let blocks_before = function.blocks.len();
    let cfg_body_signature = |body: &SelectedFunction| -> (usize, usize) {
        let mut inst_count = 0usize;
        let mut edge_payload_count = 0usize;
        for block in &body.blocks {
            inst_count += block.instructions.len();
            for successor in terminator_successors(&block.terminator) {
                edge_payload_count += successor.bindings.len()
                    + successor.structural_bindings.len()
                    + usize::from(successor.structural_case.is_some());
            }
        }
        (inst_count, edge_payload_count)
    };
    let body_sig_before = if blocks_before > 1 {
        cfg_body_signature(function)
    } else {
        (0, 0)
    };
    let (threaded, et_folded, merged_blocks, threaded_after) = if blocks_before > 1 {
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
        let threaded =
            crate::selected_rewrites::cfg_cleanup::thread_trivial_jump_blocks_with_scratch(
                function,
                cfg_cleanup_scratch,
            );
        let et_folded =
            crate::selected_rewrites::cfg_cleanup::fold_edge_transfer_chains_with_scratch(
                function,
                &edge_copy_rows,
                cfg_cleanup_scratch,
            )?;
        let merged_blocks =
            crate::selected_rewrites::cfg_cleanup::merge_single_predecessor_blocks_with_scratch(
                function,
                cfg_cleanup_scratch,
            );
        let threaded_after = if et_folded || merged_blocks {
            crate::selected_rewrites::cfg_cleanup::thread_trivial_jump_blocks_with_scratch(
                function,
                cfg_cleanup_scratch,
            )
        } else {
            false
        };
        (threaded, et_folded, merged_blocks, threaded_after)
    } else {
        (false, false, false, false)
    };
    let mut multi_def_fresh = false;
    let mut cfg_mutated = false;
    if threaded
        || et_folded
        || merged_blocks
        || threaded_after
        || function.blocks.len() != blocks_before
    {
        machine_fresh = false;
        cfg_mutated = true;
        // Redirecting edges over empty trivial jump blocks without concatenating
        // bodies, folding edge transfers, or pruning instructions/bindings cannot
        // expose new intra-block folds, DCE, split-store, or rotate opportunities.
        if !et_folded && !merged_blocks && cfg_body_signature(function) == body_sig_before {
            cleanup::reconcile_memory_accesses_with_scratch(
                function,
                |_| None,
                |_| false,
                reconcile_scratch,
            );
            compaction_scratch.compact(function, selected_value_ranges.as_mut().map(Arc::make_mut));
        } else {
            slot_analysis::collect_multi_def_vregs_into(
                function,
                multi_def_scratch,
                multi_def_vregs,
            );
            let inner_fold1 = cleanup::fold_scalar_immediates_with_scratch(
                function,
                environment,
                keys,
                |v| multi_def_vregs.contains(&v),
                scalar_imm_scratch,
            );
            let inner_bool1 = (op_mask & (OP_COMPARE_OR_BOOL | OP_COND_BRANCH)) != 0
                && cleanup::fold_boolean_branches_with_scratch(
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
                    run_dse: true,
                },
                &multi_def_vregs.membership(),
                &folded_ext_load_ids.membership(),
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
                && (op_mask & (OP_COMPARE_OR_BOOL | OP_COND_BRANCH)) != 0
                && cleanup::fold_boolean_branches_with_scratch(
                    function,
                    environment,
                    |v| multi_def_vregs.contains(&v),
                    boolean_branch_scratch,
                );
            let inner_const2 = (op_mask & OP_COND_BRANCH) != 0
                && cleanup::fold_constant_branches_with_scratch(
                    function,
                    environment,
                    keys,
                    |v| multi_def_vregs.contains(&v),
                    true,
                    &mut scratch.const_branch,
                );
            let inner_dce2 = (inner_bool2 || inner_const2)
                && dce_scratch.run(
                    function,
                    cleanup::DceInputs {
                        slot_sizes,
                        non_escaping_slots: all_non_escaping,
                        structural_edge_read_slots: all_edge_reads,
                        allow_store_forwarding: true,
                        run_dse: inner_const2,
                    },
                    &multi_def_vregs.membership(),
                    &folded_ext_load_ids.membership(),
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
                op_mask = scan_function_op_mask(function);
            } else if mutated {
                op_mask = scan_function_op_mask(function);
            }
            let mut post_merge_mem_del = false;
            let post_merge_forwarded = if !function.local_storage_slots.is_empty()
                && (op_mask & OP_SPLIT_STORE) != 0
                && (op_mask & OP_WIDE_LOAD) != 0
            {
                let (next_inst_id, next_vreg_id) = ensure_next_ids(&mut next_ids, function);
                split_store_scratch.forward_split_store32_to_load64(
                    function,
                    cleanup::SplitStoreTarget {
                        environment,
                        keys,
                        packed_keys,
                        vec128_class,
                        gpr64_class,
                    },
                    |v| multi_def_vregs.contains(&v),
                    next_inst_id,
                    next_vreg_id,
                    |id| {
                        mem_delete.insert(id);
                        post_merge_mem_del = true;
                    },
                )
            } else {
                Vec::new()
            };
            let post_merge_split = !post_merge_forwarded.is_empty() || post_merge_mem_del;
            all_non_escaping.extend(post_merge_forwarded);
            let post_merge_ror = (op_mask & OP_SHIFT_IMM) != 0
                && cleanup::fuse_rotate_right_in_place(function, environment, keys, |v| {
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
                        run_dse: post_merge_split,
                    },
                    &multi_def_vregs.membership(),
                    &folded_ext_load_ids.membership(),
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
                            run_dse: true,
                        },
                        &multi_def_vregs.membership(),
                        &folded_ext_load_ids.membership(),
                    );
                }
            }
            cleanup::reconcile_memory_accesses_with_scratch(
                function,
                |_| None,
                |_| false,
                reconcile_scratch,
            );
            compaction_scratch.compact(function, selected_value_ranges.as_mut().map(Arc::make_mut));
        }
    } else if mid_dce_changed || movemask_fused {
        slot_analysis::collect_multi_def_vregs_into(function, multi_def_scratch, multi_def_vregs);
        if (op_mask & OP_COND_BRANCH) != 0
            && cleanup::fold_constant_branches_with_scratch(
                function,
                environment,
                keys,
                |v| multi_def_vregs.contains(&v),
                true,
                &mut scratch.const_branch,
            )
        {
            machine_fresh = false;
            cfg_mutated = true;
            dce_scratch.run(
                function,
                cleanup::DceInputs {
                    slot_sizes,
                    non_escaping_slots: all_non_escaping,
                    structural_edge_read_slots: all_edge_reads,
                    allow_store_forwarding: true,
                    run_dse: true,
                },
                &multi_def_vregs.membership(),
                &folded_ext_load_ids.membership(),
            );
            crate::selected_rewrites::cfg_cleanup::thread_trivial_jump_blocks_with_scratch(
                function,
                cfg_cleanup_scratch,
            );
            crate::selected_rewrites::cfg_cleanup::merge_single_predecessor_blocks_with_scratch(
                function,
                cfg_cleanup_scratch,
            );
            cleanup::reconcile_memory_accesses_with_scratch(
                function,
                |_| None,
                |_| false,
                reconcile_scratch,
            );
            compaction_scratch.compact(function, selected_value_ranges.as_mut().map(Arc::make_mut));
        } else {
            multi_def_fresh = true;
        }
    } else if !dirty_since_renumber && !has_mem_delete {
        multi_def_fresh = true;
    }

    // Fully unroll tiny constant-bound counted loops (`N = 2..8`) before
    // if-conversion and addressing-mode folding so constant induction indices
    // expose immediate-offset loads/stores and load/store pairing.
    let unroll_hotness = (!cfg_is_acyclic)
        .then(|| {
            program
                .map(|contracts| contracts.pgo_profile())
                .filter(|profile| profile.has_machine(function.machine.get()))
                .map(|profile| {
                    selected_instruction_analyses::BlockHotness::analyze(function, Some(profile))
                })
        })
        .flatten();
    if !cfg_is_acyclic
        && loop_unroll::unroll_with_hotness(
            function,
            environment,
            keys,
            gpr64_class,
            selected_value_ranges,
            unroll_hotness.as_ref(),
            Some(machine.microarch_model()),
        )
    {
        machine_fresh = false;
        cfg_mutated = true;
        multi_def_fresh = false;
        slot_analysis::collect_multi_def_vregs_into(function, multi_def_scratch, multi_def_vregs);
        let post_unroll_slots = if function.local_storage_slots.is_empty() {
            scratch.slots.empty()
        } else {
            scratch.slots.analyze(function, slot_sizes, multi_def_vregs)
        };
        dce_scratch.run(
            function,
            cleanup::DceInputs {
                slot_sizes,
                non_escaping_slots: &post_unroll_slots.non_escaping_slots,
                structural_edge_read_slots: &post_unroll_slots.structural_edge_read_slots,
                allow_store_forwarding: true,
                run_dse: true,
            },
            &multi_def_vregs.membership(),
            &folded_ext_load_ids.membership(),
        );
        cleanup::reconcile_memory_accesses_with_scratch(
            function,
            |_| None,
            |_| false,
            reconcile_scratch,
        );
        compaction_scratch.compact(function, selected_value_ranges.as_mut().map(Arc::make_mut));
    }

    // If-convert simple side-effect-free scalar diamonds/triangles to `SelectI64`
    // (AArch64 `csel`), collapsing chains up to 6 levels deep, then fold
    // `cset`/`SelectI64` + `cmp #0/#1` + `csel` flag reuse and `ccmp` chains
    // across fused blocks.
    let mut diamond_if_converted = false;
    let mut flag_or_ccmp_folded = false;
    if function.blocks.len() >= 3 && (op_mask & OP_COND_BRANCH) != 0 {
        mutated |= prepare_diamond_shifts(
            function,
            machine.deployment_x86_features(),
            environment,
            keys,
        );
        for _ in 0..6 {
            if !if_convert::if_convert_diamonds_in(
                function,
                environment,
                keys,
                gpr64_class,
                if_convert::IfConvertOptions {
                    publication,
                    scratch: Some(if_convert_scratch),
                    ranges: selected_value_ranges.as_deref(),
                },
            ) {
                break;
            }
            diamond_if_converted = true;
            op_mask |= OP_SELECT;
            invalidate_hoisted_ranges(selected_value_ranges, if_convert_scratch);
            compaction_scratch.prune(function, selected_value_ranges.as_mut().map(Arc::make_mut));
            crate::selected_rewrites::cfg_cleanup::thread_trivial_jump_blocks_with_scratch(
                function,
                cfg_cleanup_scratch,
            );
            crate::selected_rewrites::cfg_cleanup::merge_single_predecessor_blocks_with_scratch(
                function,
                cfg_cleanup_scratch,
            );
        }
    }
    if (op_mask & OP_SELECT) != 0
        && if_convert::fold_select_flag_reuse_with_scratch(
            function,
            environment,
            keys,
            flag_reuse_scratch,
        )
    {
        flag_or_ccmp_folded = true;
    }
    if (op_mask & OP_SELECT) != 0 && ccmp::fold_select_chains_to_ccmp(function, environment, keys) {
        flag_or_ccmp_folded = true;
        if_convert::fold_select_flag_reuse_with_scratch(
            function,
            environment,
            keys,
            flag_reuse_scratch,
        );
    }
    if diamond_if_converted {
        machine_fresh = false;
        cfg_mutated = true;
        multi_def_fresh = false;
        slot_analysis::collect_multi_def_vregs_into(function, multi_def_scratch, multi_def_vregs);
        let post_if_slots = if function.local_storage_slots.is_empty() {
            scratch.slots.empty()
        } else {
            scratch.slots.analyze(function, slot_sizes, multi_def_vregs)
        };
        dce_scratch.run(
            function,
            cleanup::DceInputs {
                slot_sizes,
                non_escaping_slots: &post_if_slots.non_escaping_slots,
                structural_edge_read_slots: &post_if_slots.structural_edge_read_slots,
                allow_store_forwarding: true,
                run_dse: true,
            },
            &multi_def_vregs.membership(),
            &folded_ext_load_ids.membership(),
        );
        cleanup::reconcile_memory_accesses_with_scratch(
            function,
            |_| None,
            |_| false,
            reconcile_scratch,
        );
        compaction_scratch.compact(function, selected_value_ranges.as_mut().map(Arc::make_mut));
        op_mask = scan_function_op_mask(function);
    } else if flag_or_ccmp_folded {
        mutated = true;
        multi_def_fresh = false;
        slot_analysis::collect_multi_def_vregs_into(function, multi_def_scratch, multi_def_vregs);
        let empty_non_escaping = FlatSet::new();
        let empty_edge_reads = FlatMap::new();
        let flag_dce = dce_scratch.run_detailed(
            function,
            cleanup::DceInputs {
                slot_sizes,
                non_escaping_slots: &empty_non_escaping,
                structural_edge_read_slots: &empty_edge_reads,
                allow_store_forwarding: false,
                run_dse: false,
            },
            &multi_def_vregs.membership(),
            &folded_ext_load_ids.membership(),
        );
        if flag_dce.deleted_mem_or_addr {
            cleanup::reconcile_memory_accesses_with_scratch(
                function,
                |_| None,
                |_| false,
                reconcile_scratch,
            );
        }
        compaction_scratch.compact(function, selected_value_ranges.as_mut().map(Arc::make_mut));
        op_mask = scan_function_op_mask(function);
    }

    // Re-run LICM after CFG contraction, loop unrolling, and diamond if-conversion
    // expose unique `Jump` preheaders and lower in-loop register pressure.
    // Acyclic CFGs cannot become cyclic under contraction, unrolling, or if-conversion.
    if !cfg_is_acyclic && (cfg_mutated || diamond_if_converted) {
        if !multi_def_fresh {
            slot_analysis::collect_multi_def_vregs_into(
                function,
                multi_def_scratch,
                multi_def_vregs,
            );
            multi_def_fresh = true;
        }
        if initial_has_probe {
            machine.refresh(function);
        } else {
            machine.refresh_without_probes(function);
        }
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
            if licm_scratch.has_invalidated()
                && let Some(ranges) = selected_value_ranges.as_mut()
            {
                Arc::make_mut(ranges)
                    .remap_registers(|old| (!licm_scratch.invalidated(old)).then_some(old));
            }
            mutated = true;
            machine_fresh = false;
            multi_def_fresh = false;
            slot_analysis::collect_multi_def_vregs_into(
                function,
                multi_def_scratch,
                multi_def_vregs,
            );
            let post_licm_slots = if function.local_storage_slots.is_empty() {
                scratch.slots.empty()
            } else {
                scratch.slots.analyze(function, slot_sizes, multi_def_vregs)
            };
            dce_scratch.run(
                function,
                cleanup::DceInputs {
                    slot_sizes,
                    non_escaping_slots: &post_licm_slots.non_escaping_slots,
                    structural_edge_read_slots: &post_licm_slots.structural_edge_read_slots,
                    allow_store_forwarding: true,
                    run_dse: true,
                },
                &multi_def_vregs.membership(),
                &folded_ext_load_ids.membership(),
            );
            cleanup::reconcile_memory_accesses_with_scratch(
                function,
                |_| None,
                |_| false,
                reconcile_scratch,
            );
            compaction_scratch.compact(function, selected_value_ranges.as_mut().map(Arc::make_mut));
            op_mask = scan_function_op_mask(function);
        }
    }

    mutated |= cfg_mutated;
    // Fold FrameAddress, AddressOffset, and scaled-index address arithmetic
    // directly into target Load/Store addressing modes, then fuse single-use
    // x86-64 Load64/Load8 into memory-operand compare/add forms, then DCE the
    // dead address producers.
    if !multi_def_fresh {
        slot_analysis::collect_multi_def_vregs_into(function, multi_def_scratch, multi_def_vregs);
    }
    let folded_address = (op_mask & OP_ADDR_OR_MEM) != 0
        && (address_fold_scratch.fold_load_store_addressing_modes(
            function,
            environment,
            keys,
            gpr64_class,
            &multi_def_vregs.membership(),
            true,
        ) | (is_aarch64
            && address_cse::split_aarch64_large_address_offsets(function, environment)));
    let post_addr_mem_remap = &mut scratch.remap;
    post_addr_mem_remap.clear();
    if folded_address {
        slot_analysis::collect_multi_def_vregs_into(function, multi_def_scratch, multi_def_vregs);
    }
    let folded_mem_alu = is_x86_64
        && (op_mask & OP_ADDR_OR_MEM) != 0
        && address_mode_fold::fold_x86_scalar_memory_alu_operands_in(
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
    let proved_value_ranges = program.and_then(|contracts| {
        crate::aegraph::EntryRanges::for_streamed_machine(
            contracts,
            function.machine,
            selected_value_ranges.as_deref(),
        )
    });
    if let Some((original, (machine_id, parameters))) = original_parameters
        && let Some(entry) = proved_value_ranges
        && let Some(expected) = entry
            .with_remapped_parameters(Some(&original))
            .and_then(|before| {
                before.remap_parameters_from_snapshot(machine_id, &parameters, function)
            })
    {
        debug_assert!(expected.register_ranges.iter().all(|&(register, range)| {
            selected_value_ranges
                .as_deref()
                .and_then(|current| current.register_range(register))
                == Some(range)
        }));
    }
    let (should_run_aegraph, has_pure_aeg) = {
        #[cfg(not(feature = "dag-bytes"))]
        {
            if !matches!(
                target_arch,
                target::Architecture::Aarch64 | target::Architecture::X86_64
            ) || function.virtual_registers.is_empty()
            {
                (false, false)
            } else if !(mutated || folded_address || folded_mem_alu || dirty_for_machine) {
                let has_pure = (op_mask & OP_AEGRAPH_PURE) != 0;
                (
                    has_pure || (is_x86_64 && (op_mask & OP_AEGRAPH_BITWISE_ROOT) != 0),
                    has_pure,
                )
            } else {
                let mut found_pure = false;
                let mut found_bitwise = false;
                'scan: for block in &function.blocks {
                    for (idx, inst) in block.instructions.iter().enumerate() {
                        if crate::aegraph::admission::might_be_pure_aegraph_kind(inst.kind) {
                            found_pure = true;
                            break 'scan;
                        }
                        if is_x86_64
                            && idx > 0
                            && crate::aegraph::dp_extract::bitwise::might_be_eligible_root(
                                inst.kind,
                            )
                        {
                            found_bitwise = true;
                        }
                    }
                }
                if found_pure {
                    (true, true)
                } else {
                    (found_bitwise, false)
                }
            }
        }
        #[cfg(feature = "dag-bytes")]
        {
            (true, false)
        }
    };
    let aeg_changed = if should_run_aegraph {
        // Diamond conversion changes the CFG and invalidates block proofs.
        if !machine_fresh || cfg_mutated || folded_address || folded_mem_alu || dirty_for_machine {
            if initial_has_probe {
                machine.refresh(function);
            } else {
                machine.refresh_without_probes(function);
            }
        }
        let mut model = crate::aegraph::dp_extract::TargetCostModel::for_machine(machine);
        if let Some(policy) = search_policy {
            model.search = policy.resolved();
        }
        aegraph_scratch.optimize_function(
            function,
            crate::aegraph::AeGraphTarget {
                environment,
                keys,
                gpr64_class,
                proved_value_ranges,
                model: &model,
                machine,
                known_has_candidate: has_pure_aeg,
                emit_rows,
            },
        )
    } else {
        false
    };
    if aeg_changed {
        op_mask = scan_function_op_mask(function);
    }
    if folded_mem_alu || aeg_changed {
        slot_analysis::collect_multi_def_vregs_into(function, multi_def_scratch, multi_def_vregs);
    }
    let has_width_fold_candidate =
        (op_mask & OP_WIDTH_EXT_OR_MASK) != 0 || (fold_rotates && (op_mask & OP_BITWISE_OR) != 0);
    let elided_ext_pre = has_width_fold_candidate
        && cleanup_passes::fold_known_widths(
            function,
            environment,
            keys,
            |v| multi_def_vregs.contains(&v),
            proved_value_ranges,
            fold_rotates,
        );
    if elided_ext_pre {
        op_mask = scan_function_op_mask(function);
        slot_analysis::collect_multi_def_vregs_into(function, multi_def_scratch, multi_def_vregs);
    }
    let mul_reduced = (op_mask & OP_MULTIPLY) != 0
        && strength_reduce::reduce_products_with_ranges(
            function,
            environment,
            keys,
            gpr64_class,
            selected_value_ranges.as_deref(),
        );
    let shift_fused = ((op_mask & OP_SHIFT_IMM) != 0 || mul_reduced)
        && strength_reduce::fuse_shifted_alu_and_adds(function, environment, keys, gpr64_class);
    let range_folded = (op_mask & OP_COMPARE_OR_BOOL) != 0
        && strength_reduce::fold_range_checks(function, environment, keys, gpr64_class);
    let strength_reduced = aeg_changed | mul_reduced | shift_fused | range_folded;
    if mul_reduced || shift_fused || range_folded {
        op_mask = scan_function_op_mask(function);
    }
    let cse_address = (op_mask & OP_ADDR_CSE) != 0
        && address_cse::cse_same_block_address_offsets_and_immediates_with_scratch(
            function,
            publication,
            address_cse_scratch,
        );
    let mut post_fold =
        folded_address | folded_mem_alu | elided_ext_pre | strength_reduced | cse_address;
    let mut multi_def_post_cse = if cse_address || strength_reduced {
        slot_analysis::collect_multi_def_vregs_into(function, multi_def_scratch, multi_def_vregs);
        post_fold |= address_fold_scratch.fold_load_store_addressing_modes(
            function,
            environment,
            keys,
            gpr64_class,
            &multi_def_vregs.membership(),
            true,
        );
        true
    } else {
        !folded_mem_alu || elided_ext_pre
    };
    let mut paired_any = false;
    if is_aarch64 {
        for (old_id, entry) in
            cleanup::pair_aarch64_packed_128_frame_transfers(function, environment, keys)
        {
            post_addr_mem_remap.row(old_id).push(entry);
            post_fold = true;
            paired_any = true;
        }
    }
    let elided_ext_post = if mul_reduced || shift_fused || range_folded || cse_address || paired_any
    {
        if paired_any || !multi_def_post_cse {
            slot_analysis::collect_multi_def_vregs_into(
                function,
                multi_def_scratch,
                multi_def_vregs,
            );
            multi_def_post_cse = true;
        }
        (op_mask & OP_WIDTH_EXT_OR_MASK) != 0
            && cleanup_passes::fold_known_widths(
                function,
                environment,
                keys,
                |v| multi_def_vregs.contains(&v),
                proved_value_ranges,
                false,
            )
    } else {
        false
    };
    let _ = multi_def_post_cse;
    post_fold |= elided_ext_post;
    if post_fold {
        mutated = true;
        if elided_ext_post {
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
                run_dse: false,
            },
            &multi_def_vregs.membership(),
            &folded_ext_load_ids.membership(),
        );
        cleanup::reconcile_memory_accesses_with_scratch(
            function,
            |id| post_addr_mem_remap.get(&id),
            |_| false,
            reconcile_scratch,
        );
        compaction_scratch.prune(function, selected_value_ranges.as_mut().map(Arc::make_mut));
        let mut post_addr_if_converted = false;
        if folded_address && function.blocks.len() >= 3 && (op_mask & OP_COND_BRANCH) != 0 {
            for _ in 0..6 {
                if !if_convert::if_convert_diamonds_in(
                    function,
                    environment,
                    keys,
                    gpr64_class,
                    if_convert::IfConvertOptions {
                        publication,
                        scratch: Some(if_convert_scratch),
                        ranges: selected_value_ranges.as_deref(),
                    },
                ) {
                    break;
                }
                post_addr_if_converted = true;
                invalidate_hoisted_ranges(selected_value_ranges, if_convert_scratch);
                compaction_scratch
                    .prune(function, selected_value_ranges.as_mut().map(Arc::make_mut));
                crate::selected_rewrites::cfg_cleanup::thread_trivial_jump_blocks_with_scratch(
                    function,
                    cfg_cleanup_scratch,
                );
                crate::selected_rewrites::cfg_cleanup::merge_single_predecessor_blocks_with_scratch(
                    function,
                    cfg_cleanup_scratch,
                );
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
                let post_if_slots = if function.local_storage_slots.is_empty() {
                    scratch.slots.empty()
                } else {
                    scratch.slots.analyze(function, slot_sizes, multi_def_vregs)
                };
                dce_scratch.run(
                    function,
                    cleanup::DceInputs {
                        slot_sizes,
                        non_escaping_slots: &post_if_slots.non_escaping_slots,
                        structural_edge_read_slots: &post_if_slots.structural_edge_read_slots,
                        allow_store_forwarding: true,
                        run_dse: true,
                    },
                    &multi_def_vregs.membership(),
                    &folded_ext_load_ids.membership(),
                );
                cleanup::reconcile_memory_accesses_with_scratch(
                    function,
                    |_| None,
                    |_| false,
                    reconcile_scratch,
                );
                compaction_scratch
                    .prune(function, selected_value_ranges.as_mut().map(Arc::make_mut));
            }
        }
        if !post_addr_if_converted
            && (aeg_changed || strength_reduced)
            && (op_mask & OP_SELECT) != 0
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
                    run_dse: false,
                },
                &multi_def_vregs.membership(),
                &folded_ext_load_ids.membership(),
            );
            cleanup::reconcile_memory_accesses_with_scratch(
                function,
                |_| None,
                |_| false,
                reconcile_scratch,
            );
            compaction_scratch.prune(function, selected_value_ranges.as_mut().map(Arc::make_mut));
        }
        compaction_scratch.renumber(function, selected_value_ranges.as_mut().map(Arc::make_mut));
        if is_aarch64 || keys.branch_if_zero.is_some() {
            op_mask = scan_function_op_mask(function);
        }
    }

    // Pair adjacent AArch64 64-bit GPR and 128-bit vector loads/stores into `ldp`/`stp`.
    if (is_aarch64
        && (op_mask & OP_BYTE_STORE) != 0
        && byte_store_fusion::fuse_with_scratch(function, environment, keys, &mut scratch.baseline))
        | (is_aarch64 && pair_memory::pair_aarch64_loads_and_stores(function, environment, keys))
    {
        mutated = true;
        compaction_scratch.compact(function, selected_value_ranges.as_mut().map(Arc::make_mut));
    }

    // Fuse trailing `CompareI64Zero` / `CompareI64Immediate(0)` + `b.eq`/`b.ne`
    // pairs exposed by inlining, immediate folding, and boolean branch folding
    // into single-instruction AArch64 `cbz`/`cbnz`.
    if keys.branch_if_zero.is_some()
        && (op_mask & OP_COND_BRANCH) != 0
        && cleanup::fuse_compare_zero_branches(function, environment, keys)
    {
        mutated = true;
        compaction_scratch.compact(function, selected_value_ranges.as_mut().map(Arc::make_mut));
    }
    Ok((mutated, cfg_is_acyclic))
}

#[cfg(test)]
mod op_mask_tests {
    use super::fixtures::{
        block_from_raw_ids, empty_contracts, plain_instruction, return_unit_terminator,
    };
    use super::*;
    use register_environment::baseline_target_register_environment;
    use selected_instructions::{
        FrameStorageSlotId, LocalStorageSlotId, SelectedBlockId, SelectedFunction,
        SelectedFunctionContracts, SelectedInstructionId, SelectedInstructionKind,
    };
    use semantic_vocabulary::{MachineId, OperationId, PlaceId};
    use target::NativeTarget;

    fn function_with_kinds(kinds: &[SelectedInstructionKind]) -> SelectedFunction {
        let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let ret_key = env.selected_keys().return_unit;
        let instructions = kinds
            .iter()
            .enumerate()
            .map(|(index, &kind)| {
                plain_instruction(
                    SelectedInstructionId(index as u32 + 1),
                    kind,
                    ret_key,
                    Vec::new().into(),
                )
            })
            .collect();
        let block = block_from_raw_ids(
            0,
            1,
            instructions,
            return_unit_terminator(kinds.len() as u32 + 1, ret_key, 1),
        );
        SelectedFunction {
            contracts: std::sync::Arc::new(SelectedFunctionContracts {
                ..empty_contracts(MachineId::new(1).unwrap(), Vec::new())
            }),
            entry_block: SelectedBlockId(0),
            blocks: vec![block].into(),
        }
    }

    #[test]
    fn split_store_op_mask_matches_all_split_store_forward_stores_and_loads() {
        let local_slot = FrameStorageSlotId::Local(LocalStorageSlotId::Structural {
            operation: OperationId::new(1).unwrap(),
            place: PlaceId::new(1).unwrap(),
        });
        let split_stores = [
            SelectedInstructionKind::Store {
                byte_size: 4,
                byte_offset: 0,
            },
            SelectedInstructionKind::Store32Frame {
                slot: local_slot,
                byte_offset: 0,
            },
            SelectedInstructionKind::PackedStore32 { byte_offset: 0 },
            SelectedInstructionKind::PackedStore64 { byte_offset: 0 },
            SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
            SelectedInstructionKind::PackedStore128Frame {
                slot: local_slot,
                byte_offset: 0,
            },
        ];
        for store_kind in split_stores {
            let mask = scan_function_op_mask(&function_with_kinds(&[store_kind]));
            assert_ne!(
                mask & OP_SPLIT_STORE,
                0,
                "scan_function_op_mask must set OP_SPLIT_STORE for {store_kind:?}"
            );
        }

        let split_loads = [
            SelectedInstructionKind::Load32 { byte_offset: 0 },
            SelectedInstructionKind::Load32Frame {
                slot: local_slot,
                byte_offset: 0,
            },
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            SelectedInstructionKind::Load64Frame {
                slot: local_slot,
                byte_offset: 0,
            },
            SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset: 0 },
        ];
        for load_kind in split_loads {
            let mask = scan_function_op_mask(&function_with_kinds(&[load_kind]));
            assert_ne!(
                mask & OP_WIDE_LOAD,
                0,
                "scan_function_op_mask must set OP_WIDE_LOAD for {load_kind:?}"
            );
        }

        assert!(inst_is_packed_op(&SelectedInstructionKind::PackedStore64 {
            byte_offset: 0
        }));
        assert!(inst_is_packed_op(&SelectedInstructionKind::PackedStore32 {
            byte_offset: 0
        }));
    }
}
