// Per-function and per-block packed SIMD promotion, BMI2/AVX feature-proven
// rewrites, and `PackedRegKeys` / `PackedOpSpec` tables. Mirrors the Omega
// `block-promotion/` and `block-state/` modules.

use super::*;
use selected_instructions::FunctionOptFlags;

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
    #[cfg(test)]
    pub(super) repeat_cleanup: bool,
    scalar_blocks: ScalarBlocks,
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
    width_fold: cleanup::WidthFoldScratch,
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
const OP_STORE64: u32 = 1 << 5;
const OP_COND_BRANCH: u32 = 1 << 6;
const OP_WIDE_LOAD: u32 = 1 << 7;
const OP_FOREIGN_CALL: u32 = 1 << 8;
const OP_CSE_PAIR: u32 = 1 << 9;
const OP_SPLIT_STORE: u32 = 1 << 10;
const OP_ADDR_CSE: u32 = 1 << 11;
const OP_WIDTH_EXT_OR_MASK: u32 = 1 << 12;
const OP_BITWISE_OR: u32 = 1 << 13;
const OP_BYTE_STORE: u32 = 1 << 14;
const OP_SCALAR_IMM_CANDIDATE: u32 = 1 << 15;
const OP_CPU_PROBE: u32 = 1 << 16;
const OP_AEGRAPH_PURE: u32 = 1 << 17;
const OP_AEGRAPH_BITWISE_ROOT: u32 = 1 << 18;

const OP_COMPARE_IMM: u32 = 1 << 20;
const OP_TABLE_LOOKUP: u32 = 1 << 21;
const OP_ROUNDED_PRODUCT: u32 = 1 << 22;
const OP_MOVEMASK: u32 = 1 << 23;
const OP_PAIRABLE: u32 = 1 << 24;
const OP_FRAME_VECTOR: u32 = 1 << 25;

// Build the ordered block lists together during definition discovery. Keep
// global width propagation, fresh ID allocation, use counts and branch
// contraction in dependency order. A later block can use an earlier result.
#[derive(Default)]
struct ScalarBlocks {
    widths: ScratchArena<usize>,
    products: ScratchArena<usize>,
    shifts: ScratchArena<usize>,
    selects: ScratchArena<usize>,
    addresses: ScratchArena<usize>,
    branch_range: bool,
}

impl ScalarBlocks {
    fn clear(&mut self) {
        self.widths.reset();
        self.products.reset();
        self.shifts.reset();
        self.selects.reset();
        self.addresses.reset();
        self.branch_range = false;
    }

    fn record(&mut self, index: usize, mask: u32) {
        if mask & (OP_WIDTH_EXT_OR_MASK | OP_BITWISE_OR) != 0 {
            self.widths.retained().push(index);
        }
        if mask & OP_MULTIPLY != 0 {
            self.products.retained().push(index);
        }
        if mask & OP_SHIFT_IMM != 0 {
            self.shifts.retained().push(index);
        }
        if mask & OP_COMPARE_IMM != 0 {
            self.branch_range |= mask & OP_COND_BRANCH != 0;
            if mask & OP_SELECT != 0 {
                self.selects.retained().push(index);
            }
        }
        if mask & OP_CSE_PAIR != 0 {
            self.addresses.retained().push(index);
        }
    }
}

fn scan_function_op_mask(function: &SelectedFunction) -> u32 {
    scan_operations(function, None)
}

fn scan_operations(function: &SelectedFunction, mut work: Option<&mut ScalarBlocks>) -> u32 {
    if let Some(work) = work.as_deref_mut() {
        work.clear();
    }
    let mut mask = 0;
    for (position, block) in function.blocks.iter().enumerate() {
        let mut local = branch_mask(block);
        for (index, instruction) in block.instructions.iter().enumerate() {
            local = observe_operation(local, index, instruction);
        }
        if let Some(work) = work.as_deref_mut() {
            work.record(position, local);
        }
        mask |= local;
    }
    mask
}

struct InitialRewriteFacts {
    op_mask: u32,
    flags: FunctionOptFlags,
    next_inst_id: u32,
    next_vreg_id: u32,
    has_rotate_block: bool,
    has_split_store_block: bool,
}

// Collect eligibility, `FunctionOptFlags`, incremental ID watermarks, and
// definition facts while the same operands are hot. Terminators define
// registers, and their edges populate CFG flags.
fn collect_rewrite_facts(
    function: &SelectedFunction,
    scratch: &mut slot_analysis::MultiDefScratch,
    multi: &mut VregSet,
    mut branches: Option<(
        &mut cleanup::BooleanBranchFacts,
        &[register_model::RegisterUnitId],
    )>,
    work: &mut ScalarBlocks,
) -> InitialRewriteFacts {
    work.clear();
    let mut position = 0;
    let mut local = 0;
    let mut mask = 0;
    let mut flags = FunctionOptFlags::default();
    let multi_block = function.blocks.len() > 1;
    let mut max_inst_id: Option<u32> = None;
    let mut has_rotate_block = false;
    let mut has_split_store_block = false;
    let mut block_saw_shl = false;
    let mut block_saw_shr = false;
    let mut block_saw_split_store = false;
    let mut block_saw_forward_load = false;
    multi.clear();
    slot_analysis::visit_definitions(
        function,
        scratch,
        |register| {
            multi.insert(register);
        },
        |block, index, instruction| {
            max_inst_id =
                Some(max_inst_id.map_or(instruction.id.0, |prev| prev.max(instruction.id.0)));
            if let Some((facts, flag_units)) = branches.as_mut() {
                facts.observe(block, index, instruction, flag_units);
            }
            if index == block.instructions.len() {
                local |= branch_mask(block);
                work.record(position, local);
                position += 1;
                mask |= local;
                local = 0;
                if block_saw_split_store && block_saw_forward_load {
                    has_split_store_block = true;
                }
                block_saw_shl = false;
                block_saw_shr = false;
                block_saw_split_store = false;
                block_saw_forward_load = false;
                flags.observe_block(block, multi_block);
                if instruction.kind.vector_metadata().is_some() {
                    flags.0 |= FunctionOptFlags::HAS_PACKED;
                }
            } else {
                local = observe_operation(local, index, instruction);
                if let SelectedInstructionKind::ShiftLeftI64Immediate { shift } = instruction.kind {
                    if (1..=63).contains(&shift) {
                        block_saw_shl = true;
                    }
                } else if let SelectedInstructionKind::ShiftRightU64Immediate { shift } =
                    instruction.kind
                {
                    if (1..=63).contains(&shift) {
                        block_saw_shr = true;
                    }
                } else if block_saw_shl
                    && block_saw_shr
                    && matches!(
                        instruction.kind,
                        SelectedInstructionKind::BitwiseOrI64
                            | SelectedInstructionKind::BitwiseXorI64
                            | SelectedInstructionKind::WrappingAddI64
                    )
                {
                    has_rotate_block = true;
                } else if matches!(
                    instruction.kind,
                    SelectedInstructionKind::Store { byte_size: 4, .. }
                        | SelectedInstructionKind::Store32Frame { .. }
                        | SelectedInstructionKind::PackedStore32 { .. }
                        | SelectedInstructionKind::PackedStore64 { .. }
                        | SelectedInstructionKind::PackedStore128 { .. }
                        | SelectedInstructionKind::PackedStore128Frame { .. }
                ) {
                    block_saw_split_store = true;
                } else if matches!(
                    instruction.kind,
                    SelectedInstructionKind::Load64 { .. }
                        | SelectedInstructionKind::Load64Frame { .. }
                        | SelectedInstructionKind::Load32 { .. }
                        | SelectedInstructionKind::Load32Frame { .. }
                        | SelectedInstructionKind::PackedLoad64ZeroExtend { .. }
                ) {
                    block_saw_forward_load = true;
                }
                if instruction.kind.vector_metadata().is_some() {
                    flags.0 |= FunctionOptFlags::HAS_PACKED;
                }
            }
        },
    );
    let next_vreg_id = function
        .virtual_registers
        .iter()
        .map(|register| register.id.0)
        .max()
        .map_or(0, |max_id| max_id + 1);
    InitialRewriteFacts {
        op_mask: mask,
        flags,
        next_inst_id: max_inst_id.map_or(0, |max_id| max_id + 1),
        next_vreg_id,
        has_rotate_block,
        has_split_store_block,
    }
}

fn branch_mask(block: &SelectedBlock) -> u32 {
    let mut mask = 0;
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
    mask
}

fn observe_operation(mut mask: u32, inst_idx: usize, inst: &SelectedInstruction) -> u32 {
    // Include scalar value numbering, displacement folds, masked counts and
    // commuted comparisons as well as the immediate arithmetic consumers.
    use SelectedInstructionKind as Kind;
    if mask & OP_SCALAR_IMM_CANDIDATE == 0
        && matches!(
            inst.kind,
            Kind::AddressOffset { .. }
                | Kind::BitwiseAndI64
                | Kind::BitwiseAndI64Immediate { .. }
                | Kind::BitwiseAndI64Mask { .. }
                | Kind::BitwiseOrI64
                | Kind::BitwiseOrI64Immediate { .. }
                | Kind::BitwiseXorI64
                | Kind::BitwiseXorI64Immediate { .. }
                | Kind::ByteViewAddress
                | Kind::CompareI64
                | Kind::ExactAddI64Immediate { .. }
                | Kind::ExactMultiplyI64 { .. }
                | Kind::ExactShiftLeftI64 { .. }
                | Kind::ExactShiftRightI64 { .. }
                | Kind::ExactShiftRightU64 { .. }
                | Kind::ExactSubtractI64Immediate { .. }
                | Kind::ExtractBitsU64 { .. }
                | Kind::Load16 { .. }
                | Kind::Load32 { .. }
                | Kind::Load64 { .. }
                | Kind::Load8 { .. }
                | Kind::MaterializeI64 { .. }
                | Kind::RotateRightI32Immediate { .. }
                | Kind::RotateRightI64Immediate { .. }
                | Kind::ShiftLeftI64Immediate { .. }
                | Kind::ShiftRightI64Immediate { .. }
                | Kind::ShiftRightU64Immediate { .. }
                | Kind::Store { .. }
                | Kind::WrappingAddI64
                | Kind::WrappingAddI64Immediate { .. }
                | Kind::WrappingMultiplyI64
                | Kind::WrappingShiftLeftI64
                | Kind::WrappingShiftRightI64
                | Kind::WrappingShiftRightU64
                | Kind::WrappingSubtractI64
                | Kind::ZeroExtendU16
                | Kind::ZeroExtendU32
                | Kind::ZeroExtendU8
        )
    {
        mask |= OP_SCALAR_IMM_CANDIDATE;
    }
    if inst.kind == Kind::PackedTblU8x16Reg {
        mask |= OP_TABLE_LOOKUP;
    } else if matches!(
        inst.kind,
        Kind::PackedMulHighRoundScaleI16x8Reg | Kind::PackedMulHighRoundScaleI16x16Reg
    ) {
        mask |= OP_ROUNDED_PRODUCT;
    } else if inst.kind == Kind::PackedMovemaskU8x16Reg {
        mask |= OP_MOVEMASK;
    } else if matches!(
        inst.kind,
        Kind::Load64 { .. }
            | Kind::Store { byte_size: 8, .. }
            | Kind::PackedLoad128 { .. }
            | Kind::PackedStore128 { .. }
            | Kind::PackedStore128Streaming { .. }
    ) {
        mask |= OP_PAIRABLE;
    } else if matches!(
        inst.kind,
        Kind::PackedLoad128Frame { .. } | Kind::PackedStore128Frame { .. }
    ) {
        mask |= OP_FRAME_VECTOR;
    } else if matches!(inst.kind, Kind::Store64 { .. }) {
        mask |= OP_STORE64;
    }
    if matches!(inst.kind, Kind::CompareI64Immediate { .. }) {
        mask |= OP_COMPARE_IMM;
    }
    if matches!(
        inst.kind,
        Kind::MaterializeI64 { .. } | Kind::AddressOffset { .. }
    ) || matches!(inst.kind, Kind::ImageAddress { reference } if reference.is_byte_literal())
    {
        if mask & OP_ADDR_CSE != 0 {
            mask |= OP_CSE_PAIR;
        }
        mask |= OP_ADDR_CSE;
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
    if matches!(
        inst.kind,
        SelectedInstructionKind::RegisterAccess {
            operation: selected_instructions::RegisterOperation::CpuFeatureProbe(_),
        }
    ) {
        mask |= OP_CPU_PROBE;
    } else if matches!(
        inst.kind,
        SelectedInstructionKind::NormalizedForeignCall { .. }
    ) {
        mask |= OP_FOREIGN_CALL;
    } else if matches!(
        inst.kind,
        SelectedInstructionKind::SignExtendI8
            | SelectedInstructionKind::SignExtendI16
            | SelectedInstructionKind::SignExtendI32
            | SelectedInstructionKind::ZeroExtendU8
            | SelectedInstructionKind::ZeroExtendU16
            | SelectedInstructionKind::ZeroExtendU32
            | SelectedInstructionKind::BitwiseAndI64Immediate { .. }
            | SelectedInstructionKind::BitwiseAndI64Mask { .. }
    ) {
        mask |= OP_WIDTH_EXT_OR_MASK;
    } else if matches!(inst.kind, SelectedInstructionKind::BitwiseOrI64) {
        mask |= OP_BITWISE_OR;
    } else if matches!(
        inst.kind,
        SelectedInstructionKind::ExtractBitsU64 {
            shift: 0,
            width: 32,
            ..
        }
    ) {
        mask |= OP_SHIFT_IMM | OP_WIDTH_EXT_OR_MASK;
    } else if matches!(
        inst.kind,
        SelectedInstructionKind::ExtractBitsU64 { shift: 0, .. }
    ) {
        mask |= OP_WIDTH_EXT_OR_MASK;
    } else if matches!(
        inst.kind,
        SelectedInstructionKind::ShiftLeftI64Immediate { .. }
            | SelectedInstructionKind::ShiftRightU64Immediate { .. }
            | SelectedInstructionKind::ShiftRightI64Immediate { .. }
            | SelectedInstructionKind::ShiftedAluI64 { .. }
            | SelectedInstructionKind::AddShiftedLeftI64 { .. }
            | SelectedInstructionKind::ShiftedAluI32 {
                op: selected_instructions::ShiftedAluOp::BitwiseAnd,
                ..
            }
            | SelectedInstructionKind::ExtractBitsU64 { width: 32, .. }
    ) {
        mask |= OP_SHIFT_IMM;
    } else if strength_reduce::is_strength_reduce_candidate_kind(&inst.kind) {
        mask |= OP_MULTIPLY;
    } else if matches!(inst.kind, SelectedInstructionKind::SelectI64 { .. }) {
        mask |= OP_SELECT;
    } else if matches!(
        inst.kind,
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
            | SelectedInstructionKind::ConditionalCompareI64Immediate { .. }
    ) {
        mask |= OP_COMPARE_OR_BOOL;
    } else if matches!(
        inst.kind,
        SelectedInstructionKind::Store32Frame { .. }
            | SelectedInstructionKind::PackedStore32 { .. }
            | SelectedInstructionKind::PackedStore64 { .. }
            | SelectedInstructionKind::PackedStore128 { .. }
            | SelectedInstructionKind::PackedStore128Frame { .. }
            | SelectedInstructionKind::Store { byte_size: 4, .. }
    ) {
        mask |= OP_ADDR_OR_MEM | OP_SPLIT_STORE;
    } else if matches!(
        inst.kind,
        SelectedInstructionKind::Store { byte_size: 1, .. }
            | SelectedInstructionKind::StoreIndexed {
                byte_size: 1,
                byte_offset: 0,
                scale: 1,
            }
    ) {
        mask |= OP_ADDR_OR_MEM | OP_BYTE_STORE;
    } else if matches!(
        inst.kind,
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
            | SelectedInstructionKind::CopyBytes
    ) {
        mask |= OP_ADDR_OR_MEM;
    } else if matches!(
        inst.kind,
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
            | SelectedInstructionKind::PackedLoad512Frame { .. }
    ) {
        mask |= OP_ADDR_OR_MEM | OP_WIDE_LOAD;
    } else if matches!(
        inst.kind,
        SelectedInstructionKind::AddressOffset { .. }
            | SelectedInstructionKind::FrameAddress { .. }
            | SelectedInstructionKind::Load8 { .. }
            | SelectedInstructionKind::Load16 { .. }
            | SelectedInstructionKind::Load8Frame { .. }
            | SelectedInstructionKind::Load16Frame { .. }
            | SelectedInstructionKind::PackedLoad32ZeroExtend { .. }
            | SelectedInstructionKind::PackedLoad32ZeroExtendIndexed
    ) {
        mask |= OP_ADDR_OR_MEM;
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
    #[cfg(test)]
    let repeat_cleanup = scratch.repeat_cleanup;
    #[cfg(not(test))]
    let repeat_cleanup = false;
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
    let flag_units = environment
        .constraint(keys.compare_i64)
        .map(|row| row.implicit_defs.as_slice())
        .unwrap_or(&[]);
    let mut branches = cleanup::BooleanBranchFacts::default();
    let initial_facts = collect_rewrite_facts(
        function,
        multi_def_scratch,
        multi_def_set,
        Some((&mut branches, flag_units)),
        &mut scratch.scalar_blocks,
    );
    let mut op_mask = initial_facts.op_mask;
    let flags = initial_facts.flags;
    let multi_block = flags.contains(FunctionOptFlags::HAS_MULTI_BLOCK);
    let possible_loop = flags.contains(FunctionOptFlags::HAS_BACKEDGE);
    let conditional = flags.contains(FunctionOptFlags::HAS_COND_BRANCH);
    let initial_has_probe = (op_mask & OP_CPU_PROBE) != 0;
    let has_foreign_call = (op_mask & OP_FOREIGN_CALL) != 0;
    let mut has_packed_op = flags.contains(FunctionOptFlags::HAS_PACKED);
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
        let cfg_is_acyclic = !possible_loop
            || !cfg_has_cycle_with_scratch(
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
    let multi_def_vregs = multi_def_set;
    if !slot_sizes.is_empty() {
        slot_sizes.clear();
    }
    if !function.local_storage_slots.is_empty() {
        for slot in &function.local_storage_slots {
            slot_sizes.insert(slot.id, slot.byte_size as usize);
        }
    }
    // Only local Store64 can seed the scalar walk's slot facts. Otherwise
    // analyze once after the early folds, even if those folds change IR.
    let need_initial_slots =
        repeat_cleanup || op_mask & OP_STORE64 != 0 && op_mask & OP_SCALAR_IMM_CANDIDATE != 0;
    let initial_slots = if !need_initial_slots || function.local_storage_slots.is_empty() {
        scratch.slots.empty()
    } else {
        scratch.slots.analyze(function, slot_sizes, multi_def_vregs)
    };
    let multiple = |register| multi_def_vregs.contains(&register);
    let non_escaping = |slot| initial_slots.non_escaping_slots.contains(&slot);
    let ran_scalar_walk = repeat_cleanup || op_mask & OP_SCALAR_IMM_CANDIDATE != 0;
    let walk_outcome = if ran_scalar_walk {
        super::scalar_immediates::promote_rows_detailed(
            function,
            environment,
            multiple,
            non_escaping,
            scalar_imm_scratch,
        )
    } else {
        super::scalar_immediates::ScalarWalkOutcome {
            mutated: false,
            touched_addr_or_mem: false,
            has_const_branch_candidate: false,
            has_rotate_candidate: initial_facts.has_rotate_block,
            has_split_store_block: initial_facts.has_split_store_block,
            boolean_branches: branches,
        }
    };
    let mut mutated = walk_outcome.mutated;
    let bool1_mutated = (op_mask & (OP_COMPARE_OR_BOOL | OP_COND_BRANCH)) != 0
        && cleanup::fold_boolean_branches_with_scratch(
            function,
            environment,
            |v| multi_def_vregs.contains(&v),
            boolean_branch_scratch,
            (!repeat_cleanup).then_some(walk_outcome.boolean_branches),
        );
    mutated |= bool1_mutated;
    let pre_ror = (repeat_cleanup || walk_outcome.has_rotate_candidate)
        && (op_mask & OP_SHIFT_IMM) != 0
        && cleanup::fuse_rotate_right_in_place(function, environment, keys, |v| {
            multi_def_vregs.contains(&v)
        });
    mutated |= pre_ror;
    let mut cfg_stable = false;
    let mut const1_folded = false;
    if multi_block
        && conditional
        && (op_mask & OP_COND_BRANCH) != 0
        && (repeat_cleanup || walk_outcome.has_const_branch_candidate)
        && cleanup::fold_constant_branches_with_scratch(
            function,
            environment,
            keys,
            |v| multi_def_vregs.contains(&v),
            true,
            &mut scratch.const_branch,
        )
    {
        const1_folded = true;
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
        if et_folded || merged_blocks {
            crate::selected_rewrites::cfg_cleanup::thread_trivial_jump_blocks_with_scratch(
                function,
                cfg_cleanup_scratch,
            );
        }
        // The first compaction already covers branch pruning. Only CFG
        // edits can invalidate it or expose more contraction work.
        cfg_stable = !(threaded || et_folded || merged_blocks);
        if repeat_cleanup || !cfg_stable {
            cleanup::reconcile_memory_accesses_with_scratch(
                function,
                |_| None,
                |_| false,
                reconcile_scratch,
            );
            compaction_scratch.compact(function, selected_value_ranges.as_mut().map(Arc::make_mut));
        }
        slot_analysis::collect_multi_def_vregs_into(function, multi_def_scratch, multi_def_vregs);
    }
    let pre_slot_analysis = if (!need_initial_slots
        || walk_outcome.touched_addr_or_mem
        || bool1_mutated
        || const1_folded)
        && !function.local_storage_slots.is_empty()
    {
        scratch.slots.analyze(function, slot_sizes, multi_def_vregs)
    } else {
        initial_slots
    };
    folded_ext_load_ids.clear();
    // Straight-line scalar bodies have no loop, edge or slot consumers
    // requiring early deletion. Keep producer IDs stable until extraction.
    let defer_cleanup = !multi_block
        && !possible_loop
        && !has_packed_op
        && !pre_ror
        && function.local_storage_slots.is_empty()
        && function.memory_accesses.is_empty()
        && function.calls.is_empty()
        && function.boundary_settlements.is_empty()
        && (op_mask & OP_ADDR_OR_MEM) == 0;
    let pre_dce = if defer_cleanup {
        Default::default()
    } else {
        dce_scratch.run_detailed(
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
        )
    };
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
    let mut next_ids: Option<(u32, u32)> =
        (!const1_folded).then_some((initial_facts.next_inst_id, initial_facts.next_vreg_id));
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
        && (repeat_cleanup || walk_outcome.has_split_store_block || multi_block)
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

    // Contraction and unrolling can expose preheaders. Schedule LICM once
    // on that graph, while using the original graph for unroll eligibility.
    let cfg_is_acyclic = !possible_loop
        || !cfg_has_cycle_with_scratch(
            function,
            &mut scratch.cycle_succ_buf,
            &mut scratch.cycle_succ_ranges,
            &mut scratch.cycle_color,
            &mut scratch.cycle_stack,
        );
    let mut machine_fresh = false;

    // Split memory-staged AArch64 `ld3`/`ld4`/`st3`/`st4` transposes at their
    // non-escaping staging slot and retarget staged interleave outputs to their
    // copy-out destination; store-to-load forwarding and dead-store elimination
    // then keep the planes in vector registers.
    let mut packed_or_split_mutated = split_forwarded_any || has_mem_delete || newly_non_escaping;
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
        packed_or_split_mutated = true;
        next_ids = None;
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
        packed_or_split_mutated = true;
        next_ids = None;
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

    let may_run_mid_bool =
        repeat_cleanup || packed_or_split_mutated || pre_dce.may_expose_bool_branch || pre_ror;
    let may_run_mid_const =
        repeat_cleanup || packed_or_split_mutated || pre_dce.may_expose_const_branch;
    let may_run_mid_ror =
        repeat_cleanup || packed_or_split_mutated || pre_dce.may_expose_rotate || pre_ror;
    let mid_passes_possible = has_packed_op
        || (may_run_mid_bool && (op_mask & (OP_COMPARE_OR_BOOL | OP_COND_BRANCH)) != 0)
        || (may_run_mid_const && (op_mask & OP_COND_BRANCH) != 0)
        || (may_run_mid_ror && (op_mask & OP_SHIFT_IMM) != 0);
    if multi_def_dirty && mid_passes_possible {
        slot_analysis::collect_multi_def_vregs_into(function, multi_def_scratch, multi_def_vregs);
    }
    let split_tbl = if has_packed_op && (repeat_cleanup || op_mask & OP_TABLE_LOOKUP != 0) {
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
        && (repeat_cleanup || op_mask & OP_ROUNDED_PRODUCT != 0)
        && cleanup::elide_x86_mul_high_round_scale_clamp(
            function,
            environment,
            keys,
            publication,
            |v| multi_def_vregs.contains(&v),
        );
    let mid_packed = split_tbl || elided_mul;
    let mid_bool = (may_run_mid_bool || mid_packed)
        && (op_mask & (OP_COMPARE_OR_BOOL | OP_COND_BRANCH)) != 0
        && cleanup::fold_boolean_branches_with_scratch(
            function,
            environment,
            |v| multi_def_vregs.contains(&v),
            boolean_branch_scratch,
            None,
        );
    let mid_const = (may_run_mid_const || mid_packed)
        && (op_mask & OP_COND_BRANCH) != 0
        && cleanup::fold_constant_branches_with_scratch(
            function,
            environment,
            keys,
            |v| multi_def_vregs.contains(&v),
            true,
            &mut scratch.const_branch,
        );
    let mid_ror = (may_run_mid_ror || mid_packed)
        && (op_mask & OP_SHIFT_IMM) != 0
        && cleanup::fuse_rotate_right_in_place(function, environment, keys, |v| {
            multi_def_vregs.contains(&v)
        });
    let mid_rewrote = split_tbl || elided_mul || mid_bool || mid_const || mid_ror;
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
        && (repeat_cleanup || op_mask & OP_MOVEMASK != 0)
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
    // Single-block functions skip CFG contraction, loop unrolling, if-conversion, and
    // LICM, so defer their compaction to the single final compaction sweep.
    let blocks_before = function.blocks.len();
    let mut deferred_pre_compact = false;
    if dirty_since_renumber || has_mem_delete {
        if blocks_before <= 1 && !has_mem_delete {
            if !function.memory_accesses.is_empty() && (pre_dce.deleted_mem_or_addr || mid_rewrote)
            {
                cleanup::reconcile_memory_accesses_with_scratch(
                    function,
                    |_| None,
                    |_| false,
                    reconcile_scratch,
                );
            }
            deferred_pre_compact = true;
        } else {
            cleanup::reconcile_memory_accesses_with_scratch(
                function,
                |_| None,
                |id| mem_delete.contains(&id),
                reconcile_scratch,
            );
            compaction_scratch.compact(function, selected_value_ranges.as_mut().map(Arc::make_mut));
        }
    }

    // Contract empty EdgeTransfer/Jump blocks left by vector promotion and merge
    // single-predecessor jump chains, then run one final boolean/DCE cleanup.
    let contract_cfg = multi_block
        && blocks_before > 1
        && (repeat_cleanup || !cfg_stable || dirty_since_renumber || has_mem_delete);
    let (threaded, et_folded, merged_blocks, correlated_threaded, threaded_after) = if contract_cfg
    {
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
        let mut merged_blocks =
            crate::selected_rewrites::cfg_cleanup::merge_single_predecessor_blocks_with_scratch(
                function,
                cfg_cleanup_scratch,
            );
        let correlated_threaded = conditional
            && crate::selected_rewrites::cfg_cleanup::thread_correlated_boolean_branches_with_scratch(
                function,
                environment,
                cfg_cleanup_scratch,
            );
        if correlated_threaded {
            merged_blocks |=
                crate::selected_rewrites::cfg_cleanup::merge_single_predecessor_blocks_with_scratch(
                    function,
                    cfg_cleanup_scratch,
                );
        }
        let threaded_after = if et_folded || merged_blocks || correlated_threaded {
            crate::selected_rewrites::cfg_cleanup::thread_trivial_jump_blocks_with_scratch(
                function,
                cfg_cleanup_scratch,
            )
        } else {
            false
        };
        (
            threaded,
            et_folded,
            merged_blocks,
            correlated_threaded,
            threaded_after,
        )
    } else {
        (false, false, false, false, false)
    };
    let mut multi_def_fresh = false;
    let mut cfg_mutated = false;
    if threaded
        || et_folded
        || merged_blocks
        || correlated_threaded
        || threaded_after
        || function.blocks.len() != blocks_before
    {
        machine_fresh = false;
        cfg_mutated = true;
        // Redirecting edges over empty trivial jump blocks without concatenating
        // bodies, folding edge transfers, threading correlated boolean dispatches,
        // or pruning instructions/bindings cannot expose new intra-block folds.
        if !et_folded
            && !merged_blocks
            && !correlated_threaded
            && !cfg_cleanup_scratch.removed_body_or_bindings
        {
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
            let inner_bool1 = (op_mask & (OP_COMPARE_OR_BOOL | OP_COND_BRANCH)) != 0
                && cleanup::fold_boolean_branches_with_scratch(
                    function,
                    environment,
                    |v| multi_def_vregs.contains(&v),
                    boolean_branch_scratch,
                    None,
                );
            let inner_dce1 = dce_scratch.run_detailed(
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
            let inner_bool2 = (repeat_cleanup || inner_dce1.may_expose_bool_branch)
                && (op_mask & (OP_COMPARE_OR_BOOL | OP_COND_BRANCH)) != 0
                && cleanup::fold_boolean_branches_with_scratch(
                    function,
                    environment,
                    |v| multi_def_vregs.contains(&v),
                    boolean_branch_scratch,
                    None,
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
            let post_const_correlated = conditional
                && (inner_const2 || threaded_inner || function.blocks.len() != blocks_before_merge)
                && crate::selected_rewrites::cfg_cleanup::thread_correlated_boolean_branches_with_scratch(
                    function,
                    environment,
                    cfg_cleanup_scratch,
                );
            let post_const_bool = if post_const_correlated {
                crate::selected_rewrites::cfg_cleanup::merge_single_predecessor_blocks_with_scratch(
                    function,
                    cfg_cleanup_scratch,
                );
                slot_analysis::collect_multi_def_vregs_into(
                    function,
                    multi_def_scratch,
                    multi_def_vregs,
                );
                let folded_bool = cleanup::fold_boolean_branches_with_scratch(
                    function,
                    environment,
                    |v| multi_def_vregs.contains(&v),
                    boolean_branch_scratch,
                    None,
                );
                if folded_bool {
                    dce_scratch.run(
                        function,
                        cleanup::DceInputs {
                            slot_sizes,
                            non_escaping_slots: all_non_escaping,
                            structural_edge_read_slots: all_edge_reads,
                            allow_store_forwarding: true,
                            run_dse: false,
                        },
                        &multi_def_vregs.membership(),
                        &folded_ext_load_ids.membership(),
                    );
                }
                folded_bool
            } else {
                false
            };
            let inner_mutated = inner_bool1
                || inner_dce1.changed
                || inner_bool2
                || inner_const2
                || inner_dce2
                || threaded_inner
                || post_const_correlated
                || post_const_bool
                || function.blocks.len() != blocks_before_merge;
            if inner_mutated {
                op_mask = collect_rewrite_facts(
                    function,
                    multi_def_scratch,
                    multi_def_vregs,
                    None,
                    &mut scratch.scalar_blocks,
                )
                .op_mask;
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
                let deleted = dce_scratch.run(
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
                if post_merge_split && (repeat_cleanup || deleted) {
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
    let can_convert = conditional && function.blocks.len() >= 3 && (op_mask & OP_COND_BRANCH) != 0;
    if can_convert {
        mutated |= prepare_diamond_shifts(
            function,
            machine.deployment_x86_features(),
            environment,
            keys,
        );
        for _ in 0..16 {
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
    if can_convert
        && (op_mask & OP_SELECT) != 0
        && if_convert::fold_select_flag_reuse_with_scratch(
            function,
            environment,
            keys,
            flag_reuse_scratch,
        )
    {
        flag_or_ccmp_folded = true;
    }
    if can_convert
        && (op_mask & OP_SELECT) != 0
        && ccmp::fold_select_chains_to_ccmp(function, environment, keys)
    {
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
    }

    if !cfg_is_acyclic {
        if !multi_def_fresh {
            op_mask = collect_rewrite_facts(
                function,
                multi_def_scratch,
                multi_def_vregs,
                None,
                &mut scratch.scalar_blocks,
            )
            .op_mask;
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
        }
    }

    mutated |= cfg_mutated;
    // Fold FrameAddress, AddressOffset, and scaled-index address arithmetic
    // directly into target Load/Store addressing modes, then fuse single-use
    // x86-64 Load64/Load8 into memory-operand compare/add forms, then DCE the
    // dead address producers.
    let mut op_mask_fresh = false;
    if !multi_def_fresh {
        op_mask = collect_rewrite_facts(
            function,
            multi_def_scratch,
            multi_def_vregs,
            None,
            &mut scratch.scalar_blocks,
        )
        .op_mask;
        op_mask_fresh = true;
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
    // `fold_load_store_addressing_modes` and `split_aarch64_large_address_offsets`
    // only rewrite loads/stores in place or introduce fresh single-def vregs, so
    // `multi_def_vregs` remains exact without rescanning the function.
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
    // Address splitting can introduce a new CSE candidate. Refresh both
    // graph admission and the scalar lists together, at most once here.
    if (!op_mask_fresh && mutated) || folded_address || folded_mem_alu {
        op_mask = scan_operations(function, Some(&mut scratch.scalar_blocks));
    }
    let (should_run_aegraph, has_pure_aeg) = if !matches!(
        target_arch,
        target::Architecture::Aarch64 | target::Architecture::X86_64
    ) || function.virtual_registers.is_empty()
    {
        (false, false)
    } else {
        let pure = (op_mask & OP_AEGRAPH_PURE) != 0;
        let bitwise_root = is_x86_64 && (op_mask & OP_AEGRAPH_BITWISE_ROOT) != 0;
        (pure || bitwise_root, pure)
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
        op_mask = collect_rewrite_facts(
            function,
            multi_def_scratch,
            multi_def_vregs,
            None,
            &mut scratch.scalar_blocks,
        )
        .op_mask;
    }
    let work = &scratch.scalar_blocks;
    // Test the same kernels over the complete body without block filters.
    let elided_ext_pre = (repeat_cleanup || !work.widths.as_slice().is_empty())
        && cleanup_passes::fold_width_blocks_with_scratch(
            function,
            environment,
            keys,
            |register| multi_def_vregs.contains(&register),
            proved_value_ranges,
            fold_rotates,
            (!repeat_cleanup).then_some(work.widths.as_slice()),
            &mut scratch.width_fold,
        );
    let mul_reduced = (repeat_cleanup || !work.products.as_slice().is_empty())
        && strength_reduce::reduce_product_blocks(
            function,
            environment,
            keys,
            gpr64_class,
            selected_value_ranges.as_deref(),
            (!repeat_cleanup).then_some(work.products.as_slice()),
        );
    let shift_fused = (repeat_cleanup || mul_reduced || !work.shifts.as_slice().is_empty())
        && strength_reduce::fuse_shifted_blocks(
            function,
            environment,
            keys,
            gpr64_class,
            (!repeat_cleanup && !mul_reduced).then_some(work.shifts.as_slice()),
        );
    // Magic division may introduce a comparison. Branch contraction removes
    // blocks, invalidating all subsequent positional filters.
    let branch_changed = (repeat_cleanup || work.branch_range || mul_reduced)
        && strength_reduce::fold_branch_range_checks(function, environment, keys, gpr64_class);
    let refresh = repeat_cleanup || branch_changed || mul_reduced;
    let select_changed = (refresh || !work.selects.as_slice().is_empty())
        && strength_reduce::fold_select_blocks(
            function,
            environment,
            keys,
            gpr64_class,
            (!refresh).then_some(work.selects.as_slice()),
        );
    let range_folded = branch_changed | select_changed;
    let strength_reduced = aeg_changed | mul_reduced | shift_fused | range_folded;
    if elided_ext_pre {
        op_mask |= OP_SHIFT_IMM | OP_WIDTH_EXT_OR_MASK | OP_ADDR_CSE;
    }
    if mul_reduced || shift_fused || range_folded {
        op_mask |= OP_ADDR_CSE | OP_WIDTH_EXT_OR_MASK | OP_SELECT;
    }
    let cse_address = (refresh || !work.addresses.as_slice().is_empty())
        && address_cse::cse_address_blocks(
            function,
            publication,
            address_cse_scratch,
            (!refresh).then_some(work.addresses.as_slice()),
        );
    let mut post_fold =
        folded_address | folded_mem_alu | elided_ext_pre | strength_reduced | cse_address;
    // Only re-run load/store addressing-mode folding when memory operations exist
    // and an intervening pass could have created a new address-mode candidate.
    if (op_mask & OP_ADDR_OR_MEM) != 0 && (aeg_changed || mul_reduced || shift_fused || cse_address)
    {
        post_fold |= address_fold_scratch.fold_load_store_addressing_modes(
            function,
            environment,
            keys,
            gpr64_class,
            &multi_def_vregs.membership(),
            true,
        );
    }
    let mut paired_any = false;
    if is_aarch64
        && has_packed_op
        && (repeat_cleanup || op_mask & OP_FRAME_VECTOR != 0 || post_fold)
    {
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
        (op_mask & OP_WIDTH_EXT_OR_MASK) != 0
            && cleanup_passes::fold_known_widths_with_scratch(
                function,
                environment,
                keys,
                |v| multi_def_vregs.contains(&v),
                proved_value_ranges,
                false,
                &mut scratch.width_fold,
            )
    } else {
        false
    };
    post_fold |= elided_ext_post;
    if post_fold || defer_cleanup || deferred_pre_compact {
        let empty_non_escaping = FlatSet::new();
        let empty_edge_reads = FlatMap::new();
        // Every mutating pass prior to `post_fold` already finished with a
        // fixed-point DCE sweep; when only `deferred_pre_compact` triggered
        // entry here, skip the redundant DCE scan and proceed straight to compaction.
        let need_final_dce = repeat_cleanup || post_fold || defer_cleanup;
        let deleted = need_final_dce
            && dce_scratch.run(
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
        if !post_fold && !deleted && !deferred_pre_compact {
            return Ok((mutated, cfg_is_acyclic));
        }
        mutated = true;
        if defer_cleanup {
            compaction_scratch.compact(function, selected_value_ranges.as_mut().map(Arc::make_mut));
            return Ok((mutated, cfg_is_acyclic));
        }
        cleanup::reconcile_memory_accesses_with_scratch(
            function,
            |id| post_addr_mem_remap.get(&id),
            |_| false,
            reconcile_scratch,
        );
        // When no conversion can run between pruning and renumbering,
        // compact once so renumbering can reuse the order from pruning.
        let may_convert = repeat_cleanup
            || (folded_address
                && conditional
                && function.blocks.len() >= 3
                && op_mask & OP_COND_BRANCH != 0)
            || (can_convert && strength_reduced && op_mask & OP_SELECT != 0);
        if may_convert {
            compaction_scratch.prune(function, selected_value_ranges.as_mut().map(Arc::make_mut));
        }
        let mut post_addr_if_converted = false;
        if folded_address
            && conditional
            && function.blocks.len() >= 3
            && (op_mask & OP_COND_BRANCH) != 0
        {
            for _ in 0..16 {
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
        if can_convert
            && !post_addr_if_converted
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
        if may_convert {
            compaction_scratch
                .renumber(function, selected_value_ranges.as_mut().map(Arc::make_mut));
        } else {
            compaction_scratch.compact(function, selected_value_ranges.as_mut().map(Arc::make_mut));
        }
        if is_aarch64 || keys.branch_if_zero.is_some() {
            op_mask = scan_function_op_mask(function);
        }
    }

    // Pair adjacent AArch64 64-bit GPR and 128-bit vector loads/stores into `ldp`/`stp`.
    if (is_aarch64
        && (op_mask & OP_BYTE_STORE) != 0
        && byte_store_fusion::fuse_with_scratch(function, environment, keys, &mut scratch.baseline))
        | (is_aarch64
            && (repeat_cleanup || op_mask & (OP_PAIRABLE | OP_BYTE_STORE) != 0)
            && pair_memory::pair_aarch64_loads_and_stores(function, environment, keys))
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
                slot: local_slot.into(),
                byte_offset: 0,
            },
            SelectedInstructionKind::PackedStore32 { byte_offset: 0 },
            SelectedInstructionKind::PackedStore64 { byte_offset: 0 },
            SelectedInstructionKind::PackedStore128 { byte_offset: 0 },
            SelectedInstructionKind::PackedStore128Frame {
                slot: local_slot.into(),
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
                slot: local_slot.into(),
                byte_offset: 0,
            },
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            SelectedInstructionKind::Load64Frame {
                slot: local_slot.into(),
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

        for kind in [
            SelectedInstructionKind::PackedStore64 { byte_offset: 0 },
            SelectedInstructionKind::PackedStore32 { byte_offset: 0 },
        ] {
            assert!(
                function_with_kinds(&[kind])
                    .opt_flags()
                    .contains(FunctionOptFlags::HAS_PACKED)
            );
        }
    }
}
