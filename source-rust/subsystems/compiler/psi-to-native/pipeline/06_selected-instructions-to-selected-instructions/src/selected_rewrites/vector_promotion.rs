/*
  The `SelectedPackedVectorPromotionV1` rewrite: intra-block promotion of
  memory-based `Packed*` selected instructions to 128-bit `VECTOR128` register
  operations (`Packed*Reg`, `PackedLoad*`, `PackedStore*`,
  `PackedMaterializeZero`, `PackedFromGpr64*`), paired with single-block
  local-slot scalar replacement, external 16-byte store coalescing, dead
  local-store elimination, and pure `CopyI64`/DCE cleanup. It runs only when
  the build selects it (`structural_rewrites.rs`): every target encodes the
  memory-based `Packed*` forms selection emits, so a program lowers without it.

  All transformations are intra-block and strictly preserve non-empty
  `provenance.work`, `provenance.obligations`, and `provenance.edges`.
*/

use crate::selected_rewrites::structural_rewrites::StructuralRewriteError;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{
    RegisterClassId, RegisterConstraintKey, RegisterInstructionConstraint, RegisterOperandAccess,
};
use selected_instructions::compaction::{
    EdgeRegister, block_instructions, prune_dead_metadata, renumber_function, successor_registers,
};
use selected_instructions::{
    FrameStorageSlotId, LocalStorageSlotId, SelectedBlock, SelectedBlockId, SelectedBlocks,
    SelectedConstraintKeys, SelectedFunction, SelectedInstruction, SelectedInstructionId,
    SelectedInstructionKind, SelectedInstructionProvenance, SelectedMemoryAccessRole,
    SelectedOperand, SelectedTerminator, SelectedValueTransport, VirtualRegister,
    VirtualRegisterId, VirtualRegisterOrigin, terminator_instruction, terminator_successors,
};
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarType};
use std::collections::{HashMap, HashSet};

const MAX_TRACKED_SLOT_BYTES: usize = 512;
const MAX_EXTERNAL_COALESCE_WINDOW: usize = 24;

/// The scalar type of every `VECTOR128` register this pass creates. A promoted
/// register holds 16 raw bytes of lanes, so it carries an unsigned 128-bit type:
/// Stage 07 reads the width from this type when it spills the register, and a
/// 128-bit width selects a 16-byte packed store and reload. An 8-byte type here
/// would let a spill keep only the low half of the vector.
fn packed_vector_scalar_type() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 128).expect("u128 integer type"))
}

/// Whether the target supplies the 128-bit packed register forms promotion
/// emits. AArch64 supplies none of them today.
pub(crate) fn supports_target(environment: &ValidatedTargetRegisterEnvironment) -> bool {
    PackedRegKeys::from_keys(&environment.selected_keys(), environment).is_some()
}

pub(crate) fn promote_and_simplify(
    functions: &mut [SelectedFunction],
    environment: &ValidatedTargetRegisterEnvironment,
) -> Result<(), StructuralRewriteError> {
    let keys = environment.selected_keys();
    let packed_keys = PackedRegKeys::from_keys(&keys, environment).ok_or(
        StructuralRewriteError::UnsupportedTarget {
            optimization: optimization_core::Optimization::SelectedPackedVectorPromotionV1,
        },
    )?;
    let copy_row = constraint_row(environment, keys.copy_i64)?;
    if copy_row.operands.len() != 2 {
        return Err(StructuralRewriteError::MissingConstraint(keys.copy_i64));
    }
    let vec128_class = constraint_row(environment, packed_keys.add_reg)?.operands[2].class;
    let gpr64_class = copy_row.operands[0].class;

    for function in functions.iter_mut() {
        promote_function(
            function,
            environment,
            &keys,
            &packed_keys,
            vec128_class,
            gpr64_class,
        )?;
    }
    Ok(())
}

#[derive(Clone, Copy)]
struct PackedRegKeys {
    load_128: RegisterConstraintKey,
    store_128: RegisterConstraintKey,
    load_64: RegisterConstraintKey,
    store_64: RegisterConstraintKey,
    load_32: RegisterConstraintKey,
    store_32: RegisterConstraintKey,
    materialize_zero: RegisterConstraintKey,
    from_gpr64_zero_extend: RegisterConstraintKey,
    from_gpr64_pair: RegisterConstraintKey,
    add_reg: RegisterConstraintKey,
    sub_reg: RegisterConstraintKey,
    shift_right_reg: RegisterConstraintKey,
    shuffle_reg: RegisterConstraintKey,
    widen_u8x8_reg: RegisterConstraintKey,
    narrow_u8x8_reg: RegisterConstraintKey,
    add_u8x16_reg: RegisterConstraintKey,
    min_i16x8_reg: RegisterConstraintKey,
    cmpgt_i16x8_reg: RegisterConstraintKey,
    bit_and_i16x8_reg: RegisterConstraintKey,
    bit_andnot_i16x8_reg: RegisterConstraintKey,
    abs_i16x8_reg: RegisterConstraintKey,
    add_u32x4_reg: Option<RegisterConstraintKey>,
    udot_u8x16_to_u32x4_reg: Option<RegisterConstraintKey>,
    bit_xor_u64x2_reg: Option<RegisterConstraintKey>,
    clmul_step_u64x2_reg: Option<RegisterConstraintKey>,
    clmul_xor_u64x2_reg: Option<RegisterConstraintKey>,
    add_f32x4_reg: Option<RegisterConstraintKey>,
    sub_f32x4_reg: Option<RegisterConstraintKey>,
    mul_f32x4_reg: Option<RegisterConstraintKey>,
    fma_f32x4_reg: Option<RegisterConstraintKey>,
    abs_diff_i16x8_reg: Option<RegisterConstraintKey>,
    bit_select_i16x8_reg: Option<RegisterConstraintKey>,
    mul_i16x8_reg: Option<RegisterConstraintKey>,
    tbl_u8x16_reg: Option<RegisterConstraintKey>,
    bit_or_u8x16_reg: Option<RegisterConstraintKey>,
    cmpeq_u8x16_reg: Option<RegisterConstraintKey>,
    cmpgt_i8x16_reg: Option<RegisterConstraintKey>,
    bit_and_u8x16_reg: Option<RegisterConstraintKey>,
    shift_left_u32x4_reg: Option<RegisterConstraintKey>,
    shift_right_logical_u32x4_reg: Option<RegisterConstraintKey>,
    bit_and_u32x4_reg: Option<RegisterConstraintKey>,
    bit_andnot_u32x4_reg: Option<RegisterConstraintKey>,
    bit_xor_u32x4_reg: Option<RegisterConstraintKey>,
    bit_or_u32x4_reg: Option<RegisterConstraintKey>,
    mul_i32x4_reg: Option<RegisterConstraintKey>,
    shift_right_i32x4_reg: Option<RegisterConstraintKey>,
    widen_i16x4_to_i32x4_reg: Option<RegisterConstraintKey>,
    narrow_i32x4_to_i16x4_reg: Option<RegisterConstraintKey>,
    sub_i32x4_reg: Option<RegisterConstraintKey>,
    pack_i32x4_pair_to_i16x8_reg: Option<RegisterConstraintKey>,
    narrow_pair_i16x8_to_u8x16_reg: Option<RegisterConstraintKey>,
    widen_dup_u8x4_to_i16x8_reg: Option<RegisterConstraintKey>,
    rounding_shift_right_i32x4_reg: Option<RegisterConstraintKey>,
    widen_low_i16x8_to_i32x4_reg: Option<RegisterConstraintKey>,
    widen_high_i16x8_to_i32x4_reg: Option<RegisterConstraintKey>,
}

impl PackedRegKeys {
    fn from_keys(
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
            from_gpr64_pair: keys.packed_from_gpr64_pair?,
            add_reg: keys.packed_add_i16x8_reg?,
            sub_reg: keys.packed_sub_i16x8_reg?,
            shift_right_reg: keys.packed_shift_right_i16x8_reg?,
            shuffle_reg: keys.packed_shuffle_i16x8_reg?,
            widen_u8x8_reg: keys.packed_widen_u8x8_to_i16x8_reg?,
            narrow_u8x8_reg: keys.packed_narrow_i16x8_to_u8x8_saturating_reg?,
            add_u8x16_reg: keys.packed_add_u8x16_reg?,
            min_i16x8_reg: keys.packed_min_i16x8_reg?,
            cmpgt_i16x8_reg: keys.packed_cmpgt_i16x8_reg?,
            bit_and_i16x8_reg: keys.packed_bit_and_i16x8_reg?,
            bit_andnot_i16x8_reg: keys.packed_bit_andnot_i16x8_reg?,
            abs_i16x8_reg: keys.packed_abs_i16x8_reg?,
            add_u32x4_reg: keys.packed_add_u32x4_reg,
            udot_u8x16_to_u32x4_reg: keys.packed_udot_u8x16_to_u32x4_reg,
            bit_xor_u64x2_reg: keys.packed_bit_xor_u64x2_reg,
            clmul_step_u64x2_reg: keys.packed_clmul_step_u64x2_reg,
            clmul_xor_u64x2_reg: keys.packed_clmul_xor_u64x2_reg,
            add_f32x4_reg: keys.packed_add_f32x4_reg,
            sub_f32x4_reg: keys.packed_sub_f32x4_reg,
            mul_f32x4_reg: keys.packed_mul_f32x4_reg,
            fma_f32x4_reg: keys.packed_fma_f32x4_reg,
            abs_diff_i16x8_reg: keys.packed_abs_diff_i16x8_reg,
            bit_select_i16x8_reg: keys.packed_bit_select_i16x8_reg,
            mul_i16x8_reg: keys.packed_mul_i16x8_reg,
            tbl_u8x16_reg: keys.packed_tbl_u8x16_reg,
            bit_or_u8x16_reg: keys.packed_bit_or_u8x16_reg,
            cmpeq_u8x16_reg: keys.packed_cmpeq_u8x16_reg,
            cmpgt_i8x16_reg: keys.packed_cmpgt_i8x16_reg,
            bit_and_u8x16_reg: keys.packed_bit_and_u8x16_reg,
            shift_left_u32x4_reg: keys.packed_shift_left_u32x4_reg,
            shift_right_logical_u32x4_reg: keys.packed_shift_right_logical_u32x4_reg,
            bit_and_u32x4_reg: keys.packed_bit_and_u32x4_reg,
            bit_andnot_u32x4_reg: keys.packed_bit_andnot_u32x4_reg,
            bit_xor_u32x4_reg: keys.packed_bit_xor_u32x4_reg,
            bit_or_u32x4_reg: keys.packed_bit_or_u32x4_reg,
            mul_i32x4_reg: keys.packed_mul_i32x4_reg,
            shift_right_i32x4_reg: keys.packed_shift_right_i32x4_reg,
            widen_i16x4_to_i32x4_reg: keys.packed_widen_i16x4_to_i32x4_reg,
            narrow_i32x4_to_i16x4_reg: keys.packed_narrow_i32x4_to_i16x4_saturating_reg,
            sub_i32x4_reg: keys.packed_sub_i32x4_reg,
            pack_i32x4_pair_to_i16x8_reg: keys.packed_pack_i32x4_pair_to_i16x8_saturating_reg,
            narrow_pair_i16x8_to_u8x16_reg: keys.packed_narrow_pair_i16x8_to_u8x16_saturating_reg,
            widen_dup_u8x4_to_i16x8_reg: keys.packed_widen_dup_u8x4_to_i16x8_reg,
            rounding_shift_right_i32x4_reg: keys.packed_rounding_shift_right_i32x4_reg,
            widen_low_i16x8_to_i32x4_reg: keys.packed_widen_low_i16x8_to_i32x4_reg,
            widen_high_i16x8_to_i32x4_reg: keys.packed_widen_high_i16x8_to_i32x4_reg,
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
        Some(out)
    }
}

fn constraint_row(
    environment: &ValidatedTargetRegisterEnvironment,
    key: RegisterConstraintKey,
) -> Result<&RegisterInstructionConstraint, StructuralRewriteError> {
    environment
        .constraint(key)
        .ok_or(StructuralRewriteError::MissingConstraint(key))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PtrOrigin {
    Local {
        slot: LocalStorageSlotId,
        offset: u32,
    },
    External {
        base: VirtualRegisterId,
        offset: u32,
    },
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SymByte {
    Unknown,
    Const(u8),
    VecLaneByte {
        vreg: VirtualRegisterId,
        byte_index: u8,
    },
    GprByte {
        vreg: VirtualRegisterId,
        byte_index: u8,
    },
}

#[derive(Clone, Copy)]
struct PendingVecWrite {
    offset: u32,
    len: u32,
    vreg: VirtualRegisterId,
}

#[derive(Clone, Copy)]
enum ExtStore8Source {
    Zero,
    VecLow8(VirtualRegisterId),
    VecHigh8(VirtualRegisterId),
}

#[derive(Clone, Copy)]
struct ExtStore8Info {
    base: VirtualRegisterId,
    offset: u32,
    source: ExtStore8Source,
}

#[derive(Clone, Copy)]
struct ExtLoad8Origin {
    base: VirtualRegisterId,
    offset: u32,
    inst_id: SelectedInstructionId,
}

#[derive(Clone, Copy)]
struct FoldedExtLoadGroup {
    lo_id: SelectedInstructionId,
    hi_id: Option<SelectedInstructionId>,
    replacement_id: SelectedInstructionId,
}

#[derive(Clone, Copy)]
struct PackedOpSpec {
    in_widths: [u32; 3],
    in_count: usize,
    out_bytes: u32,
}

fn packed_op_spec(kind: &SelectedInstructionKind) -> Option<PackedOpSpec> {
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
        | SelectedInstructionKind::PackedBitOrU8x16
        | SelectedInstructionKind::PackedCmpEqU8x16
        | SelectedInstructionKind::PackedCmpGtI8x16
        | SelectedInstructionKind::PackedBitAndU8x16
        | SelectedInstructionKind::PackedBitAndU32x4
        | SelectedInstructionKind::PackedBitAndNotU32x4
        | SelectedInstructionKind::PackedBitXorU32x4
        | SelectedInstructionKind::PackedBitOrU32x4
        | SelectedInstructionKind::PackedMulI32x4
        | SelectedInstructionKind::PackedSubI32x4
        | SelectedInstructionKind::PackedPackI32x4PairToI16x8Saturating
        | SelectedInstructionKind::PackedNarrowPairI16x8ToU8x16Saturating => Some(PackedOpSpec {
            in_widths: [16, 16, 0],
            in_count: 2,
            out_bytes: 16,
        }),
        SelectedInstructionKind::PackedFmaF32x4 => Some(PackedOpSpec {
            in_widths: [16, 16, 16],
            in_count: 3,
            out_bytes: 16,
        }),
        SelectedInstructionKind::PackedShiftRightArithmeticI16x8 { .. }
        | SelectedInstructionKind::PackedShiftRightArithmeticI32x4 { .. }
        | SelectedInstructionKind::PackedRoundingShiftRightArithmeticI32x4 { .. }
        | SelectedInstructionKind::PackedShiftLeftU32x4 { .. }
        | SelectedInstructionKind::PackedShiftRightLogicalU32x4 { .. }
        | SelectedInstructionKind::PackedWidenLowI16x8ToI32x4
        | SelectedInstructionKind::PackedWidenHighI16x8ToI32x4
        | SelectedInstructionKind::PackedAbsI16x8 => Some(PackedOpSpec {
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
        _ => None,
    }
}

/// Coalesce straight-line single-predecessor `Jump` chains produced by acyclic
/// call inlining (`psi_edge: None`, no structural bindings/work/case, pure provenance),
/// substituting pure SSA edge value bindings (`parameter -> argument`), so
/// intra-block vector promotion and scalar immediate folding work across inlined calls.
fn merge_linear_jump_blocks(function: &mut SelectedFunction) {
    let mut blocks: Vec<SelectedBlock> = function.blocks.iter().cloned().collect();
    let mut any_merged = false;
    let mut eliminated_params: HashSet<VirtualRegisterId> = HashSet::new();

    let vreg_class: HashMap<VirtualRegisterId, RegisterClassId> = function
        .virtual_registers
        .iter()
        .map(|v| (v.id, v.class))
        .collect();
    let multi_def_vregs = collect_multi_def_vregs(function);

    let mut structural_vregs: HashSet<VirtualRegisterId> = HashSet::new();
    for block in &blocks {
        for succ in terminator_successors(&block.terminator) {
            if !succ.structural_bindings.is_empty() || succ.structural_case.is_some() {
                successor_registers(succ, |_, reg| {
                    structural_vregs.insert(reg);
                });
            }
        }
    }

    let mut fixed_vregs: HashSet<VirtualRegisterId> = HashSet::new();
    for block in &blocks {
        for inst in &block.instructions {
            for op in &inst.operands {
                if op.fixed_view.is_some() || op.tied_to.is_some() {
                    fixed_vregs.insert(op.virtual_register);
                }
            }
        }
        let term = terminator_instruction(&block.terminator);
        for op in &term.operands {
            if op.fixed_view.is_some() || op.tied_to.is_some() {
                fixed_vregs.insert(op.virtual_register);
            }
        }
    }

    loop {
        let mut pred_counts: HashMap<SelectedBlockId, usize> = HashMap::new();
        for block in &blocks {
            for succ in terminator_successors(&block.terminator) {
                *pred_counts.entry(succ.block).or_insert(0) += 1;
            }
        }
        let mut block_params_by_block: HashMap<SelectedBlockId, Vec<VirtualRegisterId>> =
            HashMap::new();
        for v in &function.virtual_registers {
            if eliminated_params.contains(&v.id) {
                continue;
            }
            if let VirtualRegisterOrigin::BlockParameter { block, .. } = v.origin {
                block_params_by_block.entry(block).or_default().push(v.id);
            }
        }

        let mut merge_pair: Option<(usize, usize, HashMap<VirtualRegisterId, VirtualRegisterId>)> =
            None;
        for (a_idx, block) in blocks.iter().enumerate() {
            let SelectedTerminator::Jump {
                instruction,
                successor,
            } = &block.terminator
            else {
                continue;
            };
            let target_id = successor.block;
            if target_id == block.id
                || target_id == function.entry_block
                || successor.psi_edge.is_some()
                || !successor.structural_bindings.is_empty()
                || successor.structural_case.is_some()
                || !successor.work.is_empty()
                || !is_pure_provenance(&instruction.provenance)
                || pred_counts.get(&target_id).copied().unwrap_or(0) != 1
            {
                continue;
            }
            let target_params = block_params_by_block
                .get(&target_id)
                .map(Vec::as_slice)
                .unwrap_or(&[]);
            let mut param_to_arg: HashMap<VirtualRegisterId, VirtualRegisterId> = HashMap::new();
            let mut ok = true;
            for binding in &successor.bindings {
                match binding.transport {
                    SelectedValueTransport::Unused => {}
                    SelectedValueTransport::Registers {
                        argument,
                        parameter,
                    } => {
                        if !target_params.contains(&parameter)
                            || param_to_arg.contains_key(&parameter)
                            || multi_def_vregs.contains(&argument)
                            || multi_def_vregs.contains(&parameter)
                            || structural_vregs.contains(&parameter)
                            || fixed_vregs.contains(&parameter)
                            || vreg_class.get(&argument) != vreg_class.get(&parameter)
                        {
                            ok = false;
                            break;
                        }
                        param_to_arg.insert(parameter, argument);
                    }
                }
            }
            if !ok {
                continue;
            }
            if target_params.iter().any(|p| !param_to_arg.contains_key(p)) {
                continue;
            }
            if param_to_arg.values().any(|a| param_to_arg.contains_key(a)) {
                continue;
            }
            if let Some(b_idx) = blocks.iter().position(|b| b.id == target_id) {
                merge_pair = Some((a_idx, b_idx, param_to_arg));
                break;
            }
        }

        let Some((mut a_idx, b_idx, param_to_arg)) = merge_pair else {
            break;
        };
        let b = blocks.remove(b_idx);
        if b_idx < a_idx {
            a_idx -= 1;
        }
        blocks[a_idx].instructions.extend(b.instructions);
        blocks[a_idx].terminator = b.terminator;
        if !param_to_arg.is_empty() {
            for &p in param_to_arg.keys() {
                eliminated_params.insert(p);
            }
            let subst = |r: &mut VirtualRegisterId| {
                if let Some(&arg) = param_to_arg.get(r) {
                    *r = arg;
                }
            };
            for blk in &mut blocks {
                for inst in &mut blk.instructions {
                    for op in &mut inst.operands {
                        subst(&mut op.virtual_register);
                    }
                }
                match &mut blk.terminator {
                    SelectedTerminator::Jump {
                        instruction,
                        successor,
                    } => {
                        for op in &mut instruction.operands {
                            subst(&mut op.virtual_register);
                        }
                        for bind in &mut successor.bindings {
                            if let SelectedValueTransport::Registers { argument, .. } =
                                &mut bind.transport
                            {
                                subst(argument);
                            }
                        }
                    }
                    SelectedTerminator::ConditionalBranch {
                        instruction,
                        when_nonzero,
                        when_zero,
                        ..
                    } => {
                        for op in &mut instruction.operands {
                            subst(&mut op.virtual_register);
                        }
                        for succ in [when_nonzero, when_zero] {
                            for bind in &mut succ.bindings {
                                if let SelectedValueTransport::Registers { argument, .. } =
                                    &mut bind.transport
                                {
                                    subst(argument);
                                }
                            }
                        }
                    }
                    SelectedTerminator::ConditionalBranchU64LessThan {
                        instruction,
                        when_less,
                        when_not_less,
                        ..
                    }
                    | SelectedTerminator::ConditionalBranchI64LessThan {
                        instruction,
                        when_less,
                        when_not_less,
                        ..
                    } => {
                        for op in &mut instruction.operands {
                            subst(&mut op.virtual_register);
                        }
                        for succ in [when_less, when_not_less] {
                            for bind in &mut succ.bindings {
                                if let SelectedValueTransport::Registers { argument, .. } =
                                    &mut bind.transport
                                {
                                    subst(argument);
                                }
                            }
                        }
                    }
                    SelectedTerminator::Return { instruction, .. }
                    | SelectedTerminator::Crash { instruction, .. }
                    | SelectedTerminator::EliminateEmpty { instruction, .. }
                    | SelectedTerminator::InvokeNoNormal { instruction, .. }
                    | SelectedTerminator::OperationInvokeNoNormal { instruction, .. }
                    | SelectedTerminator::OperationTrap { instruction, .. }
                    | SelectedTerminator::HostedExitProcess { instruction, .. } => {
                        for op in &mut instruction.operands {
                            subst(&mut op.virtual_register);
                        }
                    }
                }
            }
        }
        any_merged = true;
    }

    if !any_merged {
        return;
    }

    if !eliminated_params.is_empty() {
        function
            .virtual_registers
            .retain(|v| !eliminated_params.contains(&v.id));
    }

    let mut id_map: HashMap<SelectedBlockId, SelectedBlockId> =
        HashMap::with_capacity(blocks.len());
    for (new_idx, block) in blocks.iter_mut().enumerate() {
        let new_id = SelectedBlockId(new_idx as u32);
        id_map.insert(block.id, new_id);
        block.id = new_id;
    }
    if let Some(&mapped) = id_map.get(&function.entry_block) {
        function.entry_block = mapped;
    }
    for block in &mut blocks {
        match &mut block.terminator {
            SelectedTerminator::Jump { successor, .. } => {
                if let Some(&mapped) = id_map.get(&successor.block) {
                    successor.block = mapped;
                }
            }
            SelectedTerminator::ConditionalBranch {
                when_nonzero,
                when_zero,
                ..
            } => {
                if let Some(&mapped) = id_map.get(&when_nonzero.block) {
                    when_nonzero.block = mapped;
                }
                if let Some(&mapped) = id_map.get(&when_zero.block) {
                    when_zero.block = mapped;
                }
            }
            SelectedTerminator::ConditionalBranchU64LessThan {
                when_less,
                when_not_less,
                ..
            }
            | SelectedTerminator::ConditionalBranchI64LessThan {
                when_less,
                when_not_less,
                ..
            } => {
                if let Some(&mapped) = id_map.get(&when_less.block) {
                    when_less.block = mapped;
                }
                if let Some(&mapped) = id_map.get(&when_not_less.block) {
                    when_not_less.block = mapped;
                }
            }
            SelectedTerminator::Return { .. }
            | SelectedTerminator::Crash { .. }
            | SelectedTerminator::EliminateEmpty { .. }
            | SelectedTerminator::InvokeNoNormal { .. }
            | SelectedTerminator::OperationInvokeNoNormal { .. }
            | SelectedTerminator::OperationTrap { .. }
            | SelectedTerminator::HostedExitProcess { .. } => {}
        }
    }
    for vreg in &mut function.virtual_registers {
        if let VirtualRegisterOrigin::BlockParameter { block, .. } = &mut vreg.origin
            && let Some(&mapped) = id_map.get(block)
        {
            *block = mapped;
        }
    }
    function.blocks = SelectedBlocks::from(blocks);
}

fn external_offset_supported(arch: target::Architecture, offset: u64) -> bool {
    match arch {
        target::Architecture::X86_64 => offset <= i32::MAX as u64,
        target::Architecture::Aarch64 => {
            offset <= 255 || (offset.is_multiple_of(8) && offset <= 32760)
        }
    }
}

fn packed_mem_offset_supported(arch: target::Architecture, offset: u32, width: u32) -> bool {
    match arch {
        target::Architecture::X86_64 => offset <= i32::MAX as u32,
        target::Architecture::Aarch64 => {
            (offset.is_multiple_of(width) && offset / width <= 4095) || offset <= 255
        }
    }
}

fn promote_function(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    packed_keys: &PackedRegKeys,
    vec128_class: RegisterClassId,
    gpr64_class: RegisterClassId,
) -> Result<(), StructuralRewriteError> {
    let slot_sizes: HashMap<LocalStorageSlotId, usize> = function
        .local_storage_slots
        .iter()
        .map(|slot| (slot.id, slot.byte_size as usize))
        .collect();
    if function.blocks.is_empty() {
        return Ok(());
    }

    merge_linear_jump_blocks(function);

    let multi_def_vregs_pre = collect_multi_def_vregs(function);
    cleanup::fold_scalar_immediates(function, environment, keys, &multi_def_vregs_pre);
    if cleanup::fold_boolean_branches(function, &multi_def_vregs_pre) {
        cleanup::fold_scalar_immediates(function, environment, keys, &multi_def_vregs_pre);
    }
    cleanup::thread_empty_jump_blocks(function);
    let empty_non_escaping = HashMap::new();
    let empty_folded = HashSet::new();
    dce_and_copy_prop(
        function,
        &slot_sizes,
        &empty_non_escaping,
        &multi_def_vregs_pre,
        &empty_folded,
    );

    let multi_def_vregs = collect_multi_def_vregs(function);
    let non_escaping_by_block = analyze_non_escaping_slots(function, &slot_sizes, &multi_def_vregs);

    let mut next_inst_id = function
        .blocks
        .iter()
        .flat_map(|b| {
            b.instructions
                .iter()
                .map(|i| i.id.0)
                .chain(std::iter::once(terminator_instruction(&b.terminator).id.0))
        })
        .max()
        .unwrap_or(0)
        .saturating_add(1);
    let mut next_vreg_id = function
        .virtual_registers
        .iter()
        .map(|v| v.id.0)
        .max()
        .unwrap_or(0)
        .saturating_add(1);

    let mut mem_remap: HashMap<SelectedInstructionId, Vec<(bool, SelectedInstructionId)>> =
        HashMap::new();
    let mut mem_delete: HashSet<SelectedInstructionId> = HashSet::new();
    let mut folded_ext_load_groups: Vec<FoldedExtLoadGroup> = Vec::new();

    // Extract virtual registers mutably around block iteration.
    let mut new_vregs = Vec::new();
    let block_count = function.blocks.len();

    for block_idx in 0..block_count {
        let local_slots = non_escaping_by_block
            .get(&block_idx)
            .cloned()
            .unwrap_or_default();

        // Only run the full pass if this block has promotable packed ops, coalescible external
        // 8B stores, or tracked non-escaping local slots with packed ops elsewhere? Wait: even if
        // a function only has external zero stores (like array clears), running per block is fast!
        let mut ctx = BlockCtx {
            environment,
            keys,
            packed_keys,
            vec128_class,
            gpr64_class,
            local_slots: &local_slots,
            multi_def_vregs: &multi_def_vregs,
            next_inst_id: &mut next_inst_id,
            next_vreg_id: &mut next_vreg_id,
            added_vregs: &mut new_vregs,
            slot_bytes: local_slots
                .iter()
                .map(|&s| (s, vec![SymByte::Unknown; slot_sizes[&s]]))
                .collect(),
            pending_vec_writes: HashMap::new(),
            ptr_origin: HashMap::new(),
            gpr_const: HashMap::new(),
            gpr_bytes: HashMap::new(),
            vec_high8_zero: HashMap::new(),
            materialized_zero_xmm: None,
            materialized_const_xmm: HashMap::new(),
            materialized_const_gpr: HashMap::new(),
            materialized_local_addr: HashMap::new(),
            gpr_linear_offset: HashMap::new(),
            gpr_scaled: HashMap::new(),
            materialized_scaled_mul: HashMap::new(),
            materialized_indexed_base: HashMap::new(),
            ext_store8_info: HashMap::new(),
            ext_load8_origin: HashMap::new(),
            ext_load_pair_vec: HashMap::new(),
            ext_load_single_vec: HashMap::new(),
            clmul_origin: HashMap::new(),
            bit_and_origin: HashMap::new(),
            bit_andnot_origin: HashMap::new(),
            folded_ext_load_groups: &mut folded_ext_load_groups,
            mem_remap: &mut mem_remap,
            mem_delete: &mut mem_delete,
        };

        let mut block = function.blocks[block_idx].clone();
        ctx.promote_block(&mut block)?;
        coalesce_external_stores(
            &mut block.instructions,
            &mut ctx.ext_store8_info,
            environment,
            packed_keys,
            vec128_class,
            &local_slots,
            &multi_def_vregs,
            ctx.next_inst_id,
            ctx.next_vreg_id,
            ctx.added_vregs,
            ctx.mem_remap,
            ctx.mem_delete,
        )?;
        coalesce_packed_dest_copies(
            &mut block.instructions,
            block_idx,
            &function.blocks,
            &multi_def_vregs,
            ctx.mem_remap,
            ctx.mem_delete,
        );
        function.blocks[block_idx] = block;
    }

    function.virtual_registers.extend(new_vregs);

    let folded_ext_load_ids: HashSet<SelectedInstructionId> = folded_ext_load_groups
        .iter()
        .flat_map(|g| std::iter::once(g.lo_id).chain(g.hi_id))
        .collect();

    // Fixpoint CopyI64 alias propagation and pure dead-code elimination per block.
    dce_and_copy_prop(
        function,
        &slot_sizes,
        &non_escaping_by_block,
        &multi_def_vregs,
        &folded_ext_load_ids,
    );

    // AArch64 NEON register-level fusion (mla.4s, sqrshrn/sqrshrn2) runs after
    // dead local stores are eliminated so promoted vregs have single-use counts.
    if cleanup::fuse_neon_reg_ops(function, environment, packed_keys, &multi_def_vregs) {
        dce_and_copy_prop(
            function,
            &slot_sizes,
            &non_escaping_by_block,
            &multi_def_vregs,
            &folded_ext_load_ids,
        );
    }

    // Map any deleted external Load64 halves onto their replacement PackedLoad* instruction.
    if !folded_ext_load_groups.is_empty() {
        let mut surviving_insts = HashSet::new();
        for block in &function.blocks {
            for inst in &block.instructions {
                surviving_insts.insert(inst.id);
            }
            surviving_insts.insert(terminator_instruction(&block.terminator).id);
        }
        let mut remapped_replacements: HashSet<SelectedInstructionId> = HashSet::new();
        for group in &folded_ext_load_groups {
            if !surviving_insts.contains(&group.replacement_id) {
                continue;
            }
            for old_id in [Some(group.lo_id), group.hi_id].into_iter().flatten() {
                if surviving_insts.contains(&old_id)
                    || mem_remap.contains_key(&old_id)
                    || mem_delete.contains(&old_id)
                {
                    continue;
                }
                if remapped_replacements.insert(group.replacement_id) {
                    mem_remap
                        .entry(old_id)
                        .or_default()
                        .push((true, group.replacement_id));
                } else {
                    mem_delete.insert(old_id);
                }
            }
        }
    }

    // Reconcile memory_accesses after rewrites/deletions.
    reconcile_memory_accesses(function, &mem_remap, &mem_delete);

    // Prune dead virtual registers (keeping all parameter registers) and unused local slots,
    // ensuring every VirtualRegisterOrigin instruction still exists before renumber_function.
    prune_dead_metadata(function);

    renumber_function(function);
    Ok(())
}

mod block_promotion;
mod block_state;
mod cleanup;
mod external_coalescing;
mod slot_analysis;

use block_state::BlockCtx;
use cleanup::{
    const_bytes_u64, dce_and_copy_prop, extract_const_pair, integer_value_to_u64,
    is_pure_provenance, make_operands, match_gpr_bytes, match_vec_lanes, reconcile_memory_accesses,
};
use external_coalescing::{
    coalesce_external_stores, coalesce_packed_dest_copies, collect_block_local_ptrs,
    pointer_access, register_op_purity, slot_read_later,
};
use slot_analysis::{analyze_non_escaping_slots, collect_multi_def_vregs};

#[cfg(test)]
mod tests;
