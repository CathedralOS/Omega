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
    SelectedOperand, SelectedTerminator, VirtualRegister, VirtualRegisterId, VirtualRegisterOrigin,
    terminator_instruction, terminator_successors,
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
    in_widths: [u32; 2],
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
        | SelectedInstructionKind::PackedClmulStepU64x2 => Some(PackedOpSpec {
            in_widths: [16, 16],
            in_count: 2,
            out_bytes: 16,
        }),
        SelectedInstructionKind::PackedShiftRightArithmeticI16x8 { .. }
        | SelectedInstructionKind::PackedAbsI16x8 => Some(PackedOpSpec {
            in_widths: [16, 0],
            in_count: 1,
            out_bytes: 16,
        }),
        SelectedInstructionKind::PackedWidenU8x8ToI16x8
        | SelectedInstructionKind::PackedLoadI16x4ZeroExtend => Some(PackedOpSpec {
            in_widths: [8, 0],
            in_count: 1,
            out_bytes: 16,
        }),
        SelectedInstructionKind::PackedWidenU8x4ToI16x8 => Some(PackedOpSpec {
            in_widths: [4, 0],
            in_count: 1,
            out_bytes: 16,
        }),
        SelectedInstructionKind::PackedNarrowI16x8ToU8x8Saturating => Some(PackedOpSpec {
            in_widths: [16, 0],
            in_count: 1,
            out_bytes: 8,
        }),
        SelectedInstructionKind::PackedNarrowI16x8ToU8x4Saturating => Some(PackedOpSpec {
            in_widths: [16, 0],
            in_count: 1,
            out_bytes: 4,
        }),
        _ => None,
    }
}

/// Coalesce straight-line single-predecessor `Jump` chains produced by acyclic
/// call inlining (`psi_edge: None`, no edge bindings/work/case, pure provenance)
/// so intra-block vector promotion keeps vectors in registers across inlined calls.
fn merge_linear_jump_blocks(function: &mut SelectedFunction) {
    let mut blocks: Vec<SelectedBlock> = function.blocks.iter().cloned().collect();
    let mut any_merged = false;

    loop {
        let mut pred_counts: HashMap<SelectedBlockId, usize> = HashMap::new();
        for block in &blocks {
            for succ in terminator_successors(&block.terminator) {
                *pred_counts.entry(succ.block).or_insert(0) += 1;
            }
        }
        let block_param_blocks: HashSet<SelectedBlockId> = function
            .virtual_registers
            .iter()
            .filter_map(|v| match v.origin {
                VirtualRegisterOrigin::BlockParameter { block, .. } => Some(block),
                _ => None,
            })
            .collect();

        let mut merge_pair: Option<(usize, usize)> = None;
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
                || !successor.bindings.is_empty()
                || !successor.structural_bindings.is_empty()
                || successor.structural_case.is_some()
                || !successor.work.is_empty()
                || !is_pure_provenance(&instruction.provenance)
                || pred_counts.get(&target_id).copied().unwrap_or(0) != 1
                || block_param_blocks.contains(&target_id)
            {
                continue;
            }
            if let Some(b_idx) = blocks.iter().position(|b| b.id == target_id) {
                merge_pair = Some((a_idx, b_idx));
                break;
            }
        }

        let Some((mut a_idx, b_idx)) = merge_pair else {
            break;
        };
        let b = blocks.remove(b_idx);
        if b_idx < a_idx {
            a_idx -= 1;
        }
        blocks[a_idx].instructions.extend(b.instructions);
        blocks[a_idx].terminator = b.terminator;
        any_merged = true;
    }

    if !any_merged {
        return;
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
            cached_zero_xmm: None,
            cached_const_xmm: HashMap::new(),
            cached_const_gpr: HashMap::new(),
            cached_local_addr: HashMap::new(),
            gpr_linear_offset: HashMap::new(),
            gpr_scaled: HashMap::new(),
            cached_scaled_mul: HashMap::new(),
            cached_indexed_base: HashMap::new(),
            ext_store8_info: HashMap::new(),
            ext_load8_origin: HashMap::new(),
            ext_load_pair_vec: HashMap::new(),
            ext_load_single_vec: HashMap::new(),
            clmul_origin: HashMap::new(),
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

fn collect_multi_def_vregs(function: &SelectedFunction) -> HashSet<VirtualRegisterId> {
    let mut def_counts: HashMap<VirtualRegisterId, usize> = HashMap::new();
    for reg in &function.virtual_registers {
        if matches!(
            reg.origin,
            VirtualRegisterOrigin::EntryParameter { .. }
                | VirtualRegisterOrigin::StructuralParameter { .. }
                | VirtualRegisterOrigin::BlockParameter { .. }
        ) {
            *def_counts.entry(reg.id).or_default() += 1;
        }
    }
    for inst in function.blocks.iter().flat_map(block_instructions) {
        for op in &inst.operands {
            if matches!(
                op.access,
                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
            ) {
                *def_counts.entry(op.virtual_register).or_default() += 1;
            }
        }
    }
    def_counts
        .into_iter()
        .filter_map(|(id, count)| (count > 1).then_some(id))
        .collect()
}

fn analyze_non_escaping_slots(
    function: &SelectedFunction,
    slot_sizes: &HashMap<LocalStorageSlotId, usize>,
    multi_def_vregs: &HashSet<VirtualRegisterId>,
) -> HashMap<usize, HashSet<LocalStorageSlotId>> {
    let mut slot_blocks: HashMap<LocalStorageSlotId, HashSet<usize>> = HashMap::new();
    let mut escaped: HashSet<LocalStorageSlotId> = HashSet::new();

    for (slot, &size) in slot_sizes {
        let candidate = matches!(
            slot,
            LocalStorageSlotId::Structural { .. } | LocalStorageSlotId::Inlined { .. }
        );
        if !candidate || size == 0 || size > MAX_TRACKED_SLOT_BYTES {
            escaped.insert(*slot);
        }
    }

    // A foreign call's result home is checked store-for-store against its
    // evaluated plan when frames are built (`structural_result_capture`), so
    // even a descriptor half the block never reads, such as a scalar
    // reference's codec forwarded only as an address, must stay written.
    for record in &function.normalized_foreign_calls {
        if let Some((operation, result)) = record
            .call
            .result
            .structural_home()
            .and_then(|home| home.operation_result())
        {
            escaped.insert(LocalStorageSlotId::Structural {
                operation,
                place: result.place,
            });
        }
    }

    // Track blocks mentioning each slot directly and disallow terminator/hosted uses.
    for (block_idx, block) in function.blocks.iter().enumerate() {
        for inst in &block.instructions {
            match &inst.kind {
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(s),
                    byte_offset,
                } => {
                    slot_blocks.entry(*s).or_default().insert(block_idx);
                    let size = slot_sizes.get(s).copied().unwrap_or(0);
                    if (*byte_offset as usize) > size
                        || inst.operands.len() != 1
                        || multi_def_vregs.contains(&inst.operands[0].virtual_register)
                    {
                        escaped.insert(*s);
                    }
                }
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(s),
                    byte_offset,
                } => {
                    slot_blocks.entry(*s).or_default().insert(block_idx);
                    let size = slot_sizes.get(s).copied().unwrap_or(0);
                    if (*byte_offset as usize).saturating_add(8) > size {
                        escaped.insert(*s);
                    }
                }
                SelectedInstructionKind::HostedReadByte { slot }
                | SelectedInstructionKind::HostedWriteByteI32 { slot }
                | SelectedInstructionKind::SaveFloatingControl { slot }
                | SelectedInstructionKind::RestoreFloatingControl { slot } => {
                    escaped.insert(*slot);
                }
                _ => {}
            }
        }
        let term = terminator_instruction(&block.terminator);
        if let SelectedInstructionKind::FrameAddress {
            slot: FrameStorageSlotId::Local(s),
            ..
        }
        | SelectedInstructionKind::Store64 {
            slot: FrameStorageSlotId::Local(s),
            ..
        }
        | SelectedInstructionKind::HostedReadByte { slot: s }
        | SelectedInstructionKind::HostedWriteByteI32 { slot: s }
        | SelectedInstructionKind::SaveFloatingControl { slot: s }
        | SelectedInstructionKind::RestoreFloatingControl { slot: s } = &term.kind
        {
            escaped.insert(*s);
        }
        for succ in terminator_successors(&block.terminator) {
            for sb in &succ.structural_bindings {
                match sb.transport {
                    selected_instructions::SelectedStructuralTransport::Address {
                        base: selected_instructions::SelectedAddressBase::Local(s),
                        destination,
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        base: selected_instructions::SelectedAddressBase::Local(s),
                        destination,
                        ..
                    } => {
                        escaped.insert(s);
                        escaped.insert(destination);
                    }
                    selected_instructions::SelectedStructuralTransport::WholeValue {
                        destination,
                        ..
                    } => {
                        escaped.insert(destination);
                    }
                    selected_instructions::SelectedStructuralTransport::Address {
                        destination,
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        destination,
                        ..
                    } => {
                        escaped.insert(destination);
                    }
                    selected_instructions::SelectedStructuralTransport::Unused => {}
                }
            }
        }
    }

    // Track local pointers across each single block and ensure no pointer escapes to another
    // block, terminator, stored value, call, or unsupported instruction.
    let mut ptr_to_slot_global: HashMap<VirtualRegisterId, (usize, LocalStorageSlotId, u32)> =
        HashMap::new();
    for (block_idx, block) in function.blocks.iter().enumerate() {
        for inst in &block.instructions {
            match &inst.kind {
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(s),
                    byte_offset,
                } => {
                    if !escaped.contains(s)
                        && inst.operands.len() == 1
                        && !multi_def_vregs.contains(&inst.operands[0].virtual_register)
                    {
                        ptr_to_slot_global.insert(
                            inst.operands[0].virtual_register,
                            (block_idx, *s, *byte_offset),
                        );
                    }
                }
                SelectedInstructionKind::CopyI64 => {
                    if inst.operands.len() == 2 {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if let Some(&(b, s, off)) = ptr_to_slot_global.get(&src) {
                            if b == block_idx && !multi_def_vregs.contains(&dst) {
                                ptr_to_slot_global.insert(dst, (b, s, off));
                            } else {
                                escaped.insert(s);
                            }
                        }
                    }
                }
                SelectedInstructionKind::AddressOffset { byte_offset }
                    if inst.operands.len() == 2 =>
                {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if let Some(&(b, s, off)) = ptr_to_slot_global.get(&src) {
                        let size = slot_sizes.get(&s).copied().unwrap_or(0);
                        if b == block_idx
                            && !multi_def_vregs.contains(&dst)
                            && let Some(sum) = off.checked_add(*byte_offset)
                            && (sum as usize) <= size
                        {
                            ptr_to_slot_global.insert(dst, (b, s, sum));
                        } else {
                            escaped.insert(s);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    // Verify EVERY use of every local pointer across all blocks & terminators.
    for (block_idx, block) in function.blocks.iter().enumerate() {
        for inst in &block.instructions {
            for (op_pos, op) in inst.operands.iter().enumerate() {
                let vreg = op.virtual_register;
                if matches!(op.access, RegisterOperandAccess::Def) {
                    continue;
                }
                let Some(&(def_block, s, off)) = ptr_to_slot_global.get(&vreg) else {
                    continue;
                };
                if def_block != block_idx {
                    escaped.insert(s);
                    continue;
                }
                let size = slot_sizes.get(&s).copied().unwrap_or(0);
                let ok = match &inst.kind {
                    SelectedInstructionKind::CopyI64
                    | SelectedInstructionKind::AddressOffset { .. } => op_pos == 0,
                    SelectedInstructionKind::Load8 { byte_offset } => {
                        op_pos == 0 && (off as usize) + (*byte_offset as usize) < size
                    }
                    SelectedInstructionKind::Load16 { byte_offset } => {
                        op_pos == 0 && (off as usize) + (*byte_offset as usize) + 2 <= size
                    }
                    SelectedInstructionKind::Load32 { byte_offset } => {
                        op_pos == 0 && (off as usize) + (*byte_offset as usize) + 4 <= size
                    }
                    SelectedInstructionKind::Load64 { byte_offset } => {
                        op_pos == 0 && (off as usize) + (*byte_offset as usize) + 8 <= size
                    }
                    SelectedInstructionKind::Store {
                        byte_offset,
                        byte_size,
                    } => {
                        op_pos == 0
                            && *byte_size > 0
                            && (off as usize) + (*byte_offset as usize) + (*byte_size as usize)
                                <= size
                    }
                    _ => {
                        if let Some(spec) = packed_op_spec(&inst.kind) {
                            if op_pos < spec.in_count {
                                (off as usize) + (spec.in_widths[op_pos] as usize) <= size
                            } else if op_pos == spec.in_count {
                                (off as usize) + (spec.out_bytes as usize) <= size
                            } else {
                                false
                            }
                        } else {
                            false
                        }
                    }
                };
                if !ok {
                    escaped.insert(s);
                }
            }
        }

        let term = terminator_instruction(&block.terminator);
        for op in &term.operands {
            if let Some(&(_, s, _)) = ptr_to_slot_global.get(&op.virtual_register) {
                escaped.insert(s);
            }
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, register| {
                if matches!(role, EdgeRegister::Argument | EdgeRegister::Structural)
                    && let Some(&(_, s, _)) = ptr_to_slot_global.get(&register)
                {
                    escaped.insert(s);
                }
            });
        }
    }

    let mut per_block: HashMap<usize, HashSet<LocalStorageSlotId>> = HashMap::new();
    for (slot, blocks) in slot_blocks {
        if blocks.len() == 1 && !escaped.contains(&slot) {
            let block_idx = *blocks.iter().next().unwrap();
            per_block.entry(block_idx).or_default().insert(slot);
        }
    }
    per_block
}

struct BlockCtx<'a> {
    environment: &'a ValidatedTargetRegisterEnvironment,
    keys: &'a SelectedConstraintKeys,
    packed_keys: &'a PackedRegKeys,
    vec128_class: RegisterClassId,
    gpr64_class: RegisterClassId,
    local_slots: &'a HashSet<LocalStorageSlotId>,
    multi_def_vregs: &'a HashSet<VirtualRegisterId>,
    next_inst_id: &'a mut u32,
    next_vreg_id: &'a mut u32,
    added_vregs: &'a mut Vec<VirtualRegister>,
    slot_bytes: HashMap<LocalStorageSlotId, Vec<SymByte>>,
    pending_vec_writes: HashMap<LocalStorageSlotId, Vec<PendingVecWrite>>,
    ptr_origin: HashMap<VirtualRegisterId, PtrOrigin>,
    gpr_const: HashMap<VirtualRegisterId, u64>,
    gpr_bytes: HashMap<VirtualRegisterId, [SymByte; 8]>,
    vec_high8_zero: HashMap<VirtualRegisterId, bool>,
    cached_zero_xmm: Option<VirtualRegisterId>,
    cached_const_xmm: HashMap<(u64, u64), VirtualRegisterId>,
    cached_const_gpr: HashMap<u64, VirtualRegisterId>,
    cached_local_addr: HashMap<LocalStorageSlotId, VirtualRegisterId>,
    gpr_linear_offset: HashMap<VirtualRegisterId, (VirtualRegisterId, u64)>,
    gpr_scaled: HashMap<VirtualRegisterId, (VirtualRegisterId, u64, u64)>,
    cached_scaled_mul: HashMap<(VirtualRegisterId, u64), VirtualRegisterId>,
    cached_indexed_base: HashMap<(VirtualRegisterId, VirtualRegisterId), VirtualRegisterId>,
    ext_store8_info: HashMap<SelectedInstructionId, ExtStore8Info>,
    ext_load8_origin: HashMap<VirtualRegisterId, ExtLoad8Origin>,
    ext_load_pair_vec: HashMap<(VirtualRegisterId, VirtualRegisterId), VirtualRegisterId>,
    ext_load_single_vec: HashMap<VirtualRegisterId, VirtualRegisterId>,
    clmul_origin: HashMap<VirtualRegisterId, (VirtualRegisterId, VirtualRegisterId)>,
    folded_ext_load_groups: &'a mut Vec<FoldedExtLoadGroup>,
    mem_remap: &'a mut HashMap<SelectedInstructionId, Vec<(bool, SelectedInstructionId)>>,
    mem_delete: &'a mut HashSet<SelectedInstructionId>,
}

impl<'a> BlockCtx<'a> {
    fn invalidate_ext_loads(&mut self) {
        self.ext_load8_origin.clear();
        self.ext_load_pair_vec.clear();
        self.ext_load_single_vec.clear();
    }

    fn alloc_vreg(
        &mut self,
        class: RegisterClassId,
        scalar_type: ScalarType,
        inst_id: SelectedInstructionId,
        operand: u16,
    ) -> VirtualRegisterId {
        let id = VirtualRegisterId(*self.next_vreg_id);
        *self.next_vreg_id += 1;
        self.added_vregs.push(VirtualRegister {
            id,
            scalar_type,
            class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: inst_id,
                operand,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        id
    }

    fn alloc_vec_vreg(
        &mut self,
        inst_id: SelectedInstructionId,
        operand: u16,
    ) -> VirtualRegisterId {
        self.alloc_vreg(
            self.vec128_class,
            packed_vector_scalar_type(),
            inst_id,
            operand,
        )
    }

    fn alloc_gpr_vreg(
        &mut self,
        inst_id: SelectedInstructionId,
        operand: u16,
    ) -> VirtualRegisterId {
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 integer type");
        self.alloc_vreg(
            self.gpr64_class,
            ScalarType::Integer(u64_ty),
            inst_id,
            operand,
        )
    }

    fn make_inst(
        &mut self,
        kind: SelectedInstructionKind,
        key: RegisterConstraintKey,
        vregs: &[VirtualRegisterId],
        provenance: SelectedInstructionProvenance,
    ) -> Result<SelectedInstruction, StructuralRewriteError> {
        let id = SelectedInstructionId(*self.next_inst_id);
        *self.next_inst_id += 1;
        let row = constraint_row(self.environment, key)?;
        Ok(SelectedInstruction {
            id,
            kind,
            constraint: key,
            operands: make_operands(row, vregs),
            implicit_uses: row.implicit_uses.clone(),
            implicit_defs: row.implicit_defs.clone(),
            clobbers: row.clobbers.clone(),
            provenance,
        })
    }

    fn emit_def_inst(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        kind: SelectedInstructionKind,
        key: RegisterConstraintKey,
        uses: &[VirtualRegisterId],
        is_vec_def: bool,
        provenance: SelectedInstructionProvenance,
    ) -> Result<(SelectedInstructionId, VirtualRegisterId), StructuralRewriteError> {
        let id = SelectedInstructionId(*self.next_inst_id);
        *self.next_inst_id += 1;
        let row = constraint_row(self.environment, key)?;
        let def_idx = row
            .operands
            .iter()
            .position(|o| matches!(o.access, RegisterOperandAccess::Def))
            .ok_or(StructuralRewriteError::MissingConstraint(key))?;
        let def_vreg = if is_vec_def {
            self.alloc_vec_vreg(id, def_idx as u16)
        } else {
            self.alloc_gpr_vreg(id, def_idx as u16)
        };
        let mut vregs = Vec::with_capacity(row.operands.len());
        let mut use_iter = uses.iter().copied();
        for (idx, op) in row.operands.iter().enumerate() {
            if idx == def_idx {
                vregs.push(def_vreg);
            } else {
                let u = use_iter
                    .next()
                    .ok_or(StructuralRewriteError::MissingConstraint(key))?;
                let _ = op;
                vregs.push(u);
            }
        }
        out.push(SelectedInstruction {
            id,
            kind,
            constraint: key,
            operands: make_operands(row, &vregs),
            implicit_uses: row.implicit_uses.clone(),
            implicit_defs: row.implicit_defs.clone(),
            clobbers: row.clobbers.clone(),
            provenance,
        });
        Ok((id, def_vreg))
    }

    fn local_addr_vreg(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        slot: LocalStorageSlotId,
    ) -> Result<VirtualRegisterId, StructuralRewriteError> {
        if let Some(&addr) = self.cached_local_addr.get(&slot) {
            return Ok(addr);
        }
        let key = self
            .keys
            .frame_address
            .ok_or_else(StructuralRewriteError::custody)?;
        let (_, addr) = self.emit_def_inst(
            out,
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset: 0,
            },
            key,
            &[],
            false,
            SelectedInstructionProvenance::default(),
        )?;
        self.cached_local_addr.insert(slot, addr);
        self.ptr_origin
            .insert(addr, PtrOrigin::Local { slot, offset: 0 });
        Ok(addr)
    }

    fn resolve_ptr(&self, vreg: VirtualRegisterId) -> Option<PtrOrigin> {
        if let Some(&orig) = self.ptr_origin.get(&vreg) {
            return Some(orig);
        }
        if !self.multi_def_vregs.contains(&vreg) {
            return Some(PtrOrigin::External {
                base: vreg,
                offset: 0,
            });
        }
        None
    }

    fn gpr_bytes_or_symbolic(&self, vreg: VirtualRegisterId) -> [SymByte; 8] {
        if let Some(&bytes) = self.gpr_bytes.get(&vreg) {
            return bytes;
        }
        if !self.multi_def_vregs.contains(&vreg) {
            return std::array::from_fn(|i| SymByte::GprByte {
                vreg,
                byte_index: i as u8,
            });
        }
        [SymByte::Unknown; 8]
    }

    fn flush_pending_overlap(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        slot: LocalStorageSlotId,
        write_off: u32,
        write_len: u32,
        drop_fully_covered: bool,
    ) -> Result<(), StructuralRewriteError> {
        let Some(entries) = self.pending_vec_writes.get_mut(&slot) else {
            return Ok(());
        };
        let w_end = write_off.saturating_add(write_len);
        let mut to_flush = Vec::new();
        let mut kept = Vec::with_capacity(entries.len());
        for entry in entries.drain(..) {
            let e_end = entry.offset.saturating_add(entry.len);
            let overlaps = entry.offset < w_end && write_off < e_end;
            if !overlaps {
                kept.push(entry);
                continue;
            }
            let covered = drop_fully_covered && write_off <= entry.offset && e_end <= w_end;
            if !covered {
                to_flush.push(entry);
            }
        }
        *entries = kept;

        for entry in to_flush {
            let mut addr = self.local_addr_vreg(out, slot)?;
            let mut store_off = entry.offset;
            if !packed_mem_offset_supported(
                self.environment.physical().model().architecture,
                store_off,
                entry.len,
            ) {
                let Some(addr_off_key) = self.keys.address_offset else {
                    return Err(StructuralRewriteError::custody());
                };
                let (_, shifted) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::AddressOffset {
                        byte_offset: store_off,
                    },
                    addr_off_key,
                    &[addr],
                    false,
                    SelectedInstructionProvenance::default(),
                )?;
                addr = shifted;
                store_off = 0;
            }
            let (kind, key) = match entry.len {
                16 => (
                    SelectedInstructionKind::PackedStore128 {
                        byte_offset: store_off,
                    },
                    self.packed_keys.store_128,
                ),
                8 => (
                    SelectedInstructionKind::PackedStore64 {
                        byte_offset: store_off,
                    },
                    self.packed_keys.store_64,
                ),
                4 => (
                    SelectedInstructionKind::PackedStore32 {
                        byte_offset: store_off,
                    },
                    self.packed_keys.store_32,
                ),
                _ => return Err(StructuralRewriteError::custody()),
            };
            let inst = self.make_inst(
                kind,
                key,
                &[addr, entry.vreg],
                SelectedInstructionProvenance::default(),
            )?;
            out.push(inst);
        }
        Ok(())
    }

    fn record_local_vec_write(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        slot: LocalStorageSlotId,
        offset: u32,
        len: u32,
        vreg: VirtualRegisterId,
    ) -> Result<(), StructuralRewriteError> {
        self.flush_pending_overlap(out, slot, offset, len, true)?;
        let bytes = self.slot_bytes.get_mut(&slot).unwrap();
        for i in 0..(len as usize) {
            bytes[(offset as usize) + i] = SymByte::VecLaneByte {
                vreg,
                byte_index: i as u8,
            };
        }
        self.pending_vec_writes
            .entry(slot)
            .or_default()
            .push(PendingVecWrite { offset, len, vreg });
        Ok(())
    }

    fn get_or_materialize_zero(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        prov: Option<SelectedInstructionProvenance>,
    ) -> Result<(Option<SelectedInstructionId>, VirtualRegisterId), StructuralRewriteError> {
        if prov.as_ref().is_none_or(is_pure_provenance)
            && let Some(z) = self.cached_zero_xmm
        {
            return Ok((None, z));
        }
        let p = prov.unwrap_or_default();
        let is_pure = is_pure_provenance(&p);
        let (id, z) = self.emit_def_inst(
            out,
            SelectedInstructionKind::PackedMaterializeZero,
            self.packed_keys.materialize_zero,
            &[],
            true,
            p,
        )?;
        self.vec_high8_zero.insert(z, true);
        if is_pure {
            self.cached_zero_xmm = Some(z);
        }
        Ok((Some(id), z))
    }

    fn get_or_materialize_gpr_const(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        val: u64,
    ) -> Result<VirtualRegisterId, StructuralRewriteError> {
        if let Some(&r) = self.cached_const_gpr.get(&val) {
            return Ok(r);
        }
        let (_, r) = self.emit_def_inst(
            out,
            SelectedInstructionKind::MaterializeI64 {
                value: IntegerValue::Unsigned(u128::from(val)),
            },
            self.keys.materialize_i64,
            &[],
            false,
            SelectedInstructionProvenance::default(),
        )?;
        self.cached_const_gpr.insert(val, r);
        self.gpr_const.insert(r, val);
        self.gpr_bytes.insert(r, const_bytes_u64(val));
        Ok(r)
    }

    fn get_or_materialize_vec_const(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        lo: u64,
        hi: u64,
        prov: Option<SelectedInstructionProvenance>,
    ) -> Result<(Option<SelectedInstructionId>, VirtualRegisterId), StructuralRewriteError> {
        if lo == 0 && hi == 0 {
            return self.get_or_materialize_zero(out, prov);
        }
        if prov.as_ref().is_none_or(is_pure_provenance)
            && let Some(&v) = self.cached_const_xmm.get(&(lo, hi))
        {
            return Ok((None, v));
        }
        let p = prov.unwrap_or_default();
        let is_pure = is_pure_provenance(&p);
        let (id, v) = if hi == 0 {
            let g_lo = self.get_or_materialize_gpr_const(out, lo)?;
            let (id, v) = self.emit_def_inst(
                out,
                SelectedInstructionKind::PackedFromGpr64ZeroExtend,
                self.packed_keys.from_gpr64_zero_extend,
                &[g_lo],
                true,
                p,
            )?;
            self.vec_high8_zero.insert(v, true);
            (id, v)
        } else {
            let g_lo = self.get_or_materialize_gpr_const(out, lo)?;
            let g_hi = self.get_or_materialize_gpr_const(out, hi)?;
            let (id, v) = self.emit_def_inst(
                out,
                SelectedInstructionKind::PackedFromGpr64Pair,
                self.packed_keys.from_gpr64_pair,
                &[g_lo, g_hi],
                true,
                p,
            )?;
            self.vec_high8_zero.insert(v, false);
            (id, v)
        };
        if is_pure {
            self.cached_const_xmm.insert((lo, hi), v);
        }
        Ok((Some(id), v))
    }

    /// Resolve an N-byte (`4`, `8`, or `16`) packed input operand into a `VECTOR128` register.
    /// Returns `(optional_read_inst_id_for_mem_access, vreg)`.
    fn resolve_packed_input(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        ptr_vreg: VirtualRegisterId,
        width: u32,
        need_zero_ext_to_16: bool,
        prov_for_only_op: Option<SelectedInstructionProvenance>,
    ) -> Result<(Option<SelectedInstructionId>, VirtualRegisterId), StructuralRewriteError> {
        let Some(ptr) = self.resolve_ptr(ptr_vreg) else {
            return Err(StructuralRewriteError::custody());
        };
        let p_pure = prov_for_only_op.as_ref().is_none_or(is_pure_provenance);
        match ptr {
            PtrOrigin::External { base, offset } => {
                let (kind, key, high_zero) = match width {
                    16 => (
                        SelectedInstructionKind::PackedLoad128 {
                            byte_offset: offset,
                        },
                        self.packed_keys.load_128,
                        false,
                    ),
                    8 => (
                        SelectedInstructionKind::PackedLoad64ZeroExtend {
                            byte_offset: offset,
                        },
                        self.packed_keys.load_64,
                        true,
                    ),
                    4 => (
                        SelectedInstructionKind::PackedLoad32ZeroExtend {
                            byte_offset: offset,
                        },
                        self.packed_keys.load_32,
                        true,
                    ),
                    _ => return Err(StructuralRewriteError::custody()),
                };
                let (id, v) = self.emit_def_inst(
                    out,
                    kind,
                    key,
                    &[base],
                    true,
                    prov_for_only_op.unwrap_or_default(),
                )?;
                self.vec_high8_zero.insert(v, high_zero);
                Ok((Some(id), v))
            }
            PtrOrigin::Local { slot, offset } => {
                let slice: Vec<SymByte> = self.slot_bytes[&slot]
                    [(offset as usize)..(offset as usize + width as usize)]
                    .to_vec();

                // 1. All constant bytes -> zero or GPR constant materialization.
                if let Some((lo, hi)) = extract_const_pair(&slice) {
                    let (id_opt, v) =
                        self.get_or_materialize_vec_const(out, lo, hi, prov_for_only_op.clone())?;
                    return Ok((id_opt, v));
                }

                // 2. Exact full or low VecLaneByte match.
                if let Some(v) = match_vec_lanes(&slice, 0) {
                    let high_ok = !need_zero_ext_to_16
                        || width == 16
                        || (width == 8 && self.vec_high8_zero.get(&v).copied().unwrap_or(false));
                    if high_ok && p_pure {
                        return Ok((None, v));
                    }
                }

                // 3. Exact GprByte match (only when upper bytes zero if width == 4).
                if width == 8
                    && let Some(g) = match_gpr_bytes(&slice[..8])
                {
                    if let Some(&orig) = self.ext_load8_origin.get(&g) {
                        if p_pure && let Some(&v) = self.ext_load_single_vec.get(&g) {
                            return Ok((None, v));
                        }
                        let (id, v) = self.emit_def_inst(
                            out,
                            SelectedInstructionKind::PackedLoad64ZeroExtend {
                                byte_offset: orig.offset,
                            },
                            self.packed_keys.load_64,
                            &[orig.base],
                            true,
                            prov_for_only_op.unwrap_or_default(),
                        )?;
                        self.vec_high8_zero.insert(v, true);
                        if p_pure {
                            self.ext_load_single_vec.insert(g, v);
                        }
                        self.folded_ext_load_groups.push(FoldedExtLoadGroup {
                            lo_id: orig.inst_id,
                            hi_id: None,
                            replacement_id: id,
                        });
                        return Ok((Some(id), v));
                    }
                    let (id, v) = self.emit_def_inst(
                        out,
                        SelectedInstructionKind::PackedFromGpr64ZeroExtend,
                        self.packed_keys.from_gpr64_zero_extend,
                        &[g],
                        true,
                        prov_for_only_op.unwrap_or_default(),
                    )?;
                    self.vec_high8_zero.insert(v, true);
                    return Ok((Some(id), v));
                }
                if width == 4
                    && let Some(g) = match_gpr_bytes(&slice[..4])
                    && self
                        .gpr_bytes
                        .get(&g)
                        .is_some_and(|b| b[4..8] == [SymByte::Const(0); 4])
                {
                    let (id, v) = self.emit_def_inst(
                        out,
                        SelectedInstructionKind::PackedFromGpr64ZeroExtend,
                        self.packed_keys.from_gpr64_zero_extend,
                        &[g],
                        true,
                        prov_for_only_op.unwrap_or_default(),
                    )?;
                    self.vec_high8_zero.insert(v, true);
                    return Ok((Some(id), v));
                }
                if width == 16
                    && let Some(g_lo) = match_gpr_bytes(&slice[0..8])
                {
                    if slice[8..16].iter().all(|b| matches!(b, SymByte::Const(0))) {
                        if let Some(&orig) = self.ext_load8_origin.get(&g_lo) {
                            if p_pure && let Some(&v) = self.ext_load_single_vec.get(&g_lo) {
                                return Ok((None, v));
                            }
                            let (id, v) = self.emit_def_inst(
                                out,
                                SelectedInstructionKind::PackedLoad64ZeroExtend {
                                    byte_offset: orig.offset,
                                },
                                self.packed_keys.load_64,
                                &[orig.base],
                                true,
                                prov_for_only_op.unwrap_or_default(),
                            )?;
                            self.vec_high8_zero.insert(v, true);
                            if p_pure {
                                self.ext_load_single_vec.insert(g_lo, v);
                            }
                            self.folded_ext_load_groups.push(FoldedExtLoadGroup {
                                lo_id: orig.inst_id,
                                hi_id: None,
                                replacement_id: id,
                            });
                            return Ok((Some(id), v));
                        }
                        let (id, v) = self.emit_def_inst(
                            out,
                            SelectedInstructionKind::PackedFromGpr64ZeroExtend,
                            self.packed_keys.from_gpr64_zero_extend,
                            &[g_lo],
                            true,
                            prov_for_only_op.unwrap_or_default(),
                        )?;
                        self.vec_high8_zero.insert(v, true);
                        return Ok((Some(id), v));
                    }
                    if let Some(g_hi) = match_gpr_bytes(&slice[8..16]) {
                        if let (Some(&orig_lo), Some(&orig_hi)) = (
                            self.ext_load8_origin.get(&g_lo),
                            self.ext_load8_origin.get(&g_hi),
                        ) && orig_lo.base == orig_hi.base
                            && orig_lo.offset.checked_add(8) == Some(orig_hi.offset)
                        {
                            if p_pure && let Some(&v) = self.ext_load_pair_vec.get(&(g_lo, g_hi)) {
                                return Ok((None, v));
                            }
                            let (id, v) = self.emit_def_inst(
                                out,
                                SelectedInstructionKind::PackedLoad128 {
                                    byte_offset: orig_lo.offset,
                                },
                                self.packed_keys.load_128,
                                &[orig_lo.base],
                                true,
                                prov_for_only_op.unwrap_or_default(),
                            )?;
                            self.vec_high8_zero.insert(v, false);
                            if p_pure {
                                self.ext_load_pair_vec.insert((g_lo, g_hi), v);
                            }
                            self.folded_ext_load_groups.push(FoldedExtLoadGroup {
                                lo_id: orig_lo.inst_id,
                                hi_id: Some(orig_hi.inst_id),
                                replacement_id: id,
                            });
                            return Ok((Some(id), v));
                        }
                        let (id, v) = self.emit_def_inst(
                            out,
                            SelectedInstructionKind::PackedFromGpr64Pair,
                            self.packed_keys.from_gpr64_pair,
                            &[g_lo, g_hi],
                            true,
                            prov_for_only_op.unwrap_or_default(),
                        )?;
                        self.vec_high8_zero.insert(v, false);
                        return Ok((Some(id), v));
                    }
                }

                // 4. Memory load from Local(slot): flush any deferred overlapping vec writes first.
                self.flush_pending_overlap(out, slot, offset, width, false)?;
                let addr = self.local_addr_vreg(out, slot)?;
                let (kind, key, high_zero) = match width {
                    16 => (
                        SelectedInstructionKind::PackedLoad128 {
                            byte_offset: offset,
                        },
                        self.packed_keys.load_128,
                        false,
                    ),
                    8 => (
                        SelectedInstructionKind::PackedLoad64ZeroExtend {
                            byte_offset: offset,
                        },
                        self.packed_keys.load_64,
                        true,
                    ),
                    4 => (
                        SelectedInstructionKind::PackedLoad32ZeroExtend {
                            byte_offset: offset,
                        },
                        self.packed_keys.load_32,
                        true,
                    ),
                    _ => return Err(StructuralRewriteError::custody()),
                };
                let (id, v) = self.emit_def_inst(
                    out,
                    kind,
                    key,
                    &[addr],
                    true,
                    prov_for_only_op.unwrap_or_default(),
                )?;
                self.vec_high8_zero.insert(v, high_zero);
                Ok((Some(id), v))
            }
        }
    }

    fn promote_block(&mut self, block: &mut SelectedBlock) -> Result<(), StructuralRewriteError> {
        let orig_insts = std::mem::take(&mut block.instructions);
        let block_local_ptrs =
            collect_block_local_ptrs(&orig_insts, self.local_slots, self.multi_def_vregs);
        let mut out: Vec<SelectedInstruction> = Vec::with_capacity(orig_insts.len());

        for idx in 0..orig_insts.len() {
            let inst = &orig_insts[idx];
            match &inst.kind {
                SelectedInstructionKind::MaterializeI64 { value } => {
                    if let Some(dst) = inst.operands.first().map(|o| o.virtual_register)
                        && !self.multi_def_vregs.contains(&dst)
                        && let Some(c) = integer_value_to_u64(*value)
                    {
                        self.gpr_const.insert(dst, c);
                        self.gpr_bytes.insert(dst, const_bytes_u64(c));
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::FrameAddress {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                } => {
                    if self.local_slots.contains(slot)
                        && let Some(dst) = inst.operands.first().map(|o| o.virtual_register)
                        && !self.multi_def_vregs.contains(&dst)
                    {
                        self.ptr_origin.insert(
                            dst,
                            PtrOrigin::Local {
                                slot: *slot,
                                offset: *byte_offset,
                            },
                        );
                        if *byte_offset == 0 {
                            self.cached_local_addr.entry(*slot).or_insert(dst);
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::CopyI64 => {
                    if inst.operands.len() == 2 {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if !self.multi_def_vregs.contains(&dst) {
                            if let Some(orig) = self.resolve_ptr(src) {
                                self.ptr_origin.insert(dst, orig);
                            }
                            if let Some(&c) = self.gpr_const.get(&src) {
                                self.gpr_const.insert(dst, c);
                            }
                            if let Some(&b) = self.gpr_bytes.get(&src) {
                                self.gpr_bytes.insert(dst, b);
                            } else {
                                self.gpr_bytes.insert(dst, self.gpr_bytes_or_symbolic(src));
                            }
                            if let Some(&lin) = self.gpr_linear_offset.get(&src) {
                                self.gpr_linear_offset.insert(dst, lin);
                            }
                            if let Some(&sc) = self.gpr_scaled.get(&src) {
                                self.gpr_scaled.insert(dst, sc);
                            }
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::ExactAddI64 { .. }
                | SelectedInstructionKind::WrappingAddI64 => {
                    if inst.operands.len() == 3 {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if !self.multi_def_vregs.contains(&dst) {
                            let matched = if let Some(&k) = self.gpr_const.get(&rhs) {
                                (!self.multi_def_vregs.contains(&lhs)).then_some((lhs, k))
                            } else if let Some(&k) = self.gpr_const.get(&lhs) {
                                (!self.multi_def_vregs.contains(&rhs)).then_some((rhs, k))
                            } else {
                                None
                            };
                            if let Some((var, k)) = matched {
                                let (root, prev_k) = self
                                    .gpr_linear_offset
                                    .get(&var)
                                    .copied()
                                    .unwrap_or((var, 0));
                                self.gpr_linear_offset
                                    .insert(dst, (root, prev_k.wrapping_add(k)));
                            }
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::ExactAddI64Immediate { immediate, .. } => {
                    if inst.operands.len() == 2 {
                        let var = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if !self.multi_def_vregs.contains(&dst)
                            && !self.multi_def_vregs.contains(&var)
                            && let Some(k) = integer_value_to_u64(*immediate)
                        {
                            let (root, prev_k) = self
                                .gpr_linear_offset
                                .get(&var)
                                .copied()
                                .unwrap_or((var, 0));
                            self.gpr_linear_offset
                                .insert(dst, (root, prev_k.wrapping_add(k)));
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::WrappingMultiplyI64 => {
                    if inst.operands.len() == 3 {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if !self.multi_def_vregs.contains(&dst) {
                            let matched = if let Some(&stride) = self.gpr_const.get(&rhs) {
                                (!self.multi_def_vregs.contains(&lhs)).then_some((lhs, stride))
                            } else if let Some(&stride) = self.gpr_const.get(&lhs) {
                                (!self.multi_def_vregs.contains(&rhs)).then_some((rhs, stride))
                            } else {
                                None
                            };
                            if let Some((idx, stride)) = matched {
                                let (root_idx, k) = self
                                    .gpr_linear_offset
                                    .get(&idx)
                                    .copied()
                                    .unwrap_or((idx, 0));
                                let extra = k.wrapping_mul(stride);
                                self.gpr_scaled.insert(dst, (root_idx, stride, extra));
                                if k == 0 {
                                    self.cached_scaled_mul
                                        .entry((root_idx, stride))
                                        .or_insert(dst);
                                }
                            }
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::ByteViewAddress => {
                    out.push(inst.clone());
                    if inst.operands.len() == 3 {
                        let lhs = inst.operands[0].virtual_register;
                        let rhs = inst.operands[1].virtual_register;
                        let dst = inst.operands[2].virtual_register;
                        if !self.multi_def_vregs.contains(&dst) {
                            let matched = [(lhs, rhs), (rhs, lhs)].into_iter().find_map(
                                |(ptr_op, idx_op)| {
                                    let Some(PtrOrigin::External {
                                        base,
                                        offset: off_l,
                                    }) = self.resolve_ptr(ptr_op)
                                    else {
                                        return None;
                                    };
                                    if self.multi_def_vregs.contains(&base) {
                                        return None;
                                    }
                                    let (root_idx, stride, extra_off) =
                                        if let Some(&sc) = self.gpr_scaled.get(&idx_op) {
                                            sc
                                        } else if let Some(&(root, off)) =
                                            self.gpr_linear_offset.get(&idx_op)
                                        {
                                            if self.multi_def_vregs.contains(&root) {
                                                return None;
                                            }
                                            (root, 1, off)
                                        } else if !self.multi_def_vregs.contains(&idx_op) {
                                            (idx_op, 1, 0)
                                        } else {
                                            return None;
                                        };
                                    let total_u64 = u64::from(off_l).checked_add(extra_off)?;
                                    if !external_offset_supported(
                                        self.environment.physical().model().architecture,
                                        total_u64,
                                    ) {
                                        return None;
                                    }
                                    Some((
                                        base,
                                        off_l,
                                        root_idx,
                                        stride,
                                        extra_off,
                                        total_u64 as u32,
                                    ))
                                },
                            );
                            if let Some((base, off_l, root_idx, stride, extra_off, total_off)) =
                                matched
                            {
                                let scaled_vreg = if stride == 1 {
                                    root_idx
                                } else if let Some(&m) =
                                    self.cached_scaled_mul.get(&(root_idx, stride))
                                {
                                    m
                                } else {
                                    let c_stride =
                                        self.get_or_materialize_gpr_const(&mut out, stride)?;
                                    let (_, m) = self.emit_def_inst(
                                        &mut out,
                                        SelectedInstructionKind::WrappingMultiplyI64,
                                        self.keys.multiply_i64,
                                        &[c_stride, root_idx],
                                        false,
                                        SelectedInstructionProvenance::default(),
                                    )?;
                                    self.cached_scaled_mul.insert((root_idx, stride), m);
                                    m
                                };
                                let indexed_base = if let Some(&b) =
                                    self.cached_indexed_base.get(&(base, scaled_vreg))
                                {
                                    b
                                } else if off_l == 0 && extra_off == 0 {
                                    self.cached_indexed_base.insert((base, scaled_vreg), dst);
                                    dst
                                } else {
                                    let (_, b) = self.emit_def_inst(
                                        &mut out,
                                        SelectedInstructionKind::ByteViewAddress,
                                        inst.constraint,
                                        &[base, scaled_vreg],
                                        false,
                                        SelectedInstructionProvenance::default(),
                                    )?;
                                    self.cached_indexed_base.insert((base, scaled_vreg), b);
                                    b
                                };
                                self.ptr_origin.insert(
                                    dst,
                                    PtrOrigin::External {
                                        base: indexed_base,
                                        offset: total_off,
                                    },
                                );
                            }
                        }
                    }
                }
                SelectedInstructionKind::AddressOffset { byte_offset } => {
                    if inst.operands.len() == 2 {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if !self.multi_def_vregs.contains(&dst)
                            && let Some(orig) = self.resolve_ptr(src)
                        {
                            match orig {
                                PtrOrigin::Local { slot, offset } => {
                                    if let Some(sum) = offset.checked_add(*byte_offset) {
                                        self.ptr_origin
                                            .insert(dst, PtrOrigin::Local { slot, offset: sum });
                                    }
                                }
                                PtrOrigin::External { base, offset } => {
                                    if let Some(sum) = offset.checked_add(*byte_offset)
                                        && external_offset_supported(
                                            self.environment.physical().model().architecture,
                                            u64::from(sum),
                                        )
                                    {
                                        self.ptr_origin
                                            .insert(dst, PtrOrigin::External { base, offset: sum });
                                    }
                                }
                            }
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::Load8 { byte_offset }
                | SelectedInstructionKind::Load16 { byte_offset }
                | SelectedInstructionKind::Load32 { byte_offset }
                | SelectedInstructionKind::Load64 { byte_offset } => {
                    let width: u32 = match inst.kind {
                        SelectedInstructionKind::Load8 { .. } => 1,
                        SelectedInstructionKind::Load16 { .. } => 2,
                        SelectedInstructionKind::Load32 { .. } => 4,
                        SelectedInstructionKind::Load64 { .. } => 8,
                        _ => unreachable!(),
                    };
                    if inst.operands.len() == 2
                        && let Some(PtrOrigin::Local { slot, offset }) =
                            self.resolve_ptr(inst.operands[0].virtual_register)
                    {
                        let dst = inst.operands[1].virtual_register;
                        let total_off = offset + *byte_offset;
                        let can_elide_flush = self.load_overlaps_pending(slot, total_off, width)
                            && self.dst_consumed_only_symbolically(
                                &orig_insts[(idx + 1)..],
                                block,
                                &block_local_ptrs,
                                dst,
                                &self.slot_bytes[&slot]
                                    [(total_off as usize)..(total_off as usize + width as usize)],
                            );
                        if !can_elide_flush {
                            self.flush_pending_overlap(&mut out, slot, total_off, width, false)?;
                        }
                        if !self.multi_def_vregs.contains(&dst) {
                            let mut bytes = [SymByte::Const(0); 8];
                            let src_slice = &self.slot_bytes[&slot]
                                [(total_off as usize)..(total_off as usize + width as usize)];
                            bytes[..(width as usize)].copy_from_slice(src_slice);
                            self.gpr_bytes.insert(dst, bytes);
                            if let Some((c, _)) = extract_const_pair(&bytes) {
                                self.gpr_const.insert(dst, c);
                            }
                            if width == 8
                                && is_pure_provenance(&inst.provenance)
                                && inst.operands[1].fixed_view.is_none()
                                && let Some(src_vreg) = match_gpr_bytes(&bytes)
                                && !self.multi_def_vregs.contains(&src_vreg)
                            {
                                if let Some(orig) = self.resolve_ptr(src_vreg) {
                                    self.ptr_origin.insert(dst, orig);
                                }
                                let copy_row =
                                    constraint_row(self.environment, self.keys.copy_i64)?;
                                out.push(SelectedInstruction {
                                    id: inst.id,
                                    kind: SelectedInstructionKind::CopyI64,
                                    constraint: self.keys.copy_i64,
                                    operands: make_operands(copy_row, &[src_vreg, dst]),
                                    implicit_uses: copy_row.implicit_uses.clone(),
                                    implicit_defs: copy_row.implicit_defs.clone(),
                                    clobbers: copy_row.clobbers.clone(),
                                    provenance: inst.provenance.clone(),
                                });
                                self.mem_delete.insert(inst.id);
                                continue;
                            }
                        }
                    } else if matches!(inst.kind, SelectedInstructionKind::Load64 { .. })
                        && inst.operands.len() == 2
                        && is_pure_provenance(&inst.provenance)
                        && let Some(PtrOrigin::External { base, offset }) =
                            self.resolve_ptr(inst.operands[0].virtual_register)
                    {
                        let dst = inst.operands[1].virtual_register;
                        if !self.multi_def_vregs.contains(&base)
                            && !self.multi_def_vregs.contains(&dst)
                            && let Some(eff_off) = offset.checked_add(*byte_offset)
                            && external_offset_supported(
                                self.environment.physical().model().architecture,
                                u64::from(eff_off),
                            )
                        {
                            self.ext_load8_origin.insert(
                                dst,
                                ExtLoad8Origin {
                                    base,
                                    offset: eff_off,
                                    inst_id: inst.id,
                                },
                            );
                        }
                    }
                    out.push(inst.clone());
                }
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(slot),
                    byte_offset,
                } if self.local_slots.contains(slot) => {
                    let val = inst.operands[0].virtual_register;
                    self.flush_pending_overlap(&mut out, *slot, *byte_offset, 8, true)?;
                    let bytes = self.gpr_bytes_or_symbolic(val);
                    let target = self.slot_bytes.get_mut(slot).unwrap();
                    target[(*byte_offset as usize)..(*byte_offset as usize + 8)]
                        .copy_from_slice(&bytes);
                    out.push(inst.clone());
                }
                SelectedInstructionKind::Store {
                    byte_offset,
                    byte_size,
                } => {
                    let ptr = inst.operands[0].virtual_register;
                    let val = inst.operands[1].virtual_register;
                    match self.resolve_ptr(ptr) {
                        Some(PtrOrigin::Local { slot, offset }) => {
                            let off = offset + *byte_offset;
                            let sz = *byte_size as u32;
                            self.flush_pending_overlap(&mut out, slot, off, sz, true)?;
                            let src_bytes = self.gpr_bytes_or_symbolic(val);
                            let target = self.slot_bytes.get_mut(&slot).unwrap();
                            target[(off as usize)..(off as usize + sz as usize)]
                                .copy_from_slice(&src_bytes[..(sz as usize)]);
                            out.push(inst.clone());
                        }
                        Some(PtrOrigin::External { base, offset })
                            if offset.checked_add(*byte_offset).is_some_and(|s| {
                                external_offset_supported(
                                    self.environment.physical().model().architecture,
                                    u64::from(s),
                                )
                            }) =>
                        {
                            let eff_off = offset + *byte_offset;
                            let arch = self.environment.physical().model().architecture;
                            let src_bytes = self.gpr_bytes_or_symbolic(val);
                            if *byte_size == 4
                                && packed_mem_offset_supported(arch, eff_off, 4)
                                && let Some(v) = match_vec_lanes(&src_bytes[0..4], 0)
                            {
                                let store_inst = self.make_inst(
                                    SelectedInstructionKind::PackedStore32 {
                                        byte_offset: eff_off,
                                    },
                                    self.packed_keys.store_32,
                                    &[base, v],
                                    inst.provenance.clone(),
                                )?;
                                self.mem_remap
                                    .entry(inst.id)
                                    .or_default()
                                    .push((false, store_inst.id));
                                out.push(store_inst);
                            } else if *byte_size == 8
                                && packed_mem_offset_supported(arch, eff_off, 8)
                                && let Some(v) = match_vec_lanes(&src_bytes[0..8], 0)
                            {
                                let store_inst = self.make_inst(
                                    SelectedInstructionKind::PackedStore64 {
                                        byte_offset: eff_off,
                                    },
                                    self.packed_keys.store_64,
                                    &[base, v],
                                    inst.provenance.clone(),
                                )?;
                                self.ext_store8_info.insert(
                                    store_inst.id,
                                    ExtStore8Info {
                                        base,
                                        offset: eff_off,
                                        source: ExtStore8Source::VecLow8(v),
                                    },
                                );
                                self.mem_remap
                                    .entry(inst.id)
                                    .or_default()
                                    .push((false, store_inst.id));
                                out.push(store_inst);
                            } else {
                                if *byte_size == 8 {
                                    if src_bytes.iter().all(|b| matches!(b, SymByte::Const(0))) {
                                        self.ext_store8_info.insert(
                                            inst.id,
                                            ExtStore8Info {
                                                base,
                                                offset: eff_off,
                                                source: ExtStore8Source::Zero,
                                            },
                                        );
                                    } else if let Some(v) = match_vec_lanes(&src_bytes[0..8], 8) {
                                        self.ext_store8_info.insert(
                                            inst.id,
                                            ExtStore8Info {
                                                base,
                                                offset: eff_off,
                                                source: ExtStore8Source::VecHigh8(v),
                                            },
                                        );
                                    }
                                }
                                out.push(inst.clone());
                            }
                            self.invalidate_ext_loads();
                        }
                        _ => {
                            self.invalidate_ext_loads();
                            out.push(inst.clone());
                        }
                    }
                }
                _ => {
                    if let Some(spec) = packed_op_spec(&inst.kind) {
                        self.promote_packed_inst(&mut out, inst, spec)?;
                    } else {
                        self.invalidate_ext_loads();
                        out.push(inst.clone());
                    }
                }
            }
        }

        // Remaining deferred Local writes are never read inside the block (and non-escaping).
        self.pending_vec_writes.clear();
        block.instructions = out;
        Ok(())
    }

    fn load_overlaps_pending(&self, slot: LocalStorageSlotId, off: u32, len: u32) -> bool {
        let Some(entries) = self.pending_vec_writes.get(&slot) else {
            return false;
        };
        let end = off.saturating_add(len);
        entries
            .iter()
            .any(|e| e.offset < end && off < e.offset.saturating_add(e.len))
    }

    /// Conservatively check whether every downstream use of `loaded_vreg` (within this block)
    /// consumes `loaded_slice` purely through Local copies or promotable External stores (including
    /// high-8-byte partner stores on the same base), meaning the memory load can avoid flushing.
    fn dst_consumed_only_symbolically(
        &self,
        rest: &[SelectedInstruction],
        block: &SelectedBlock,
        block_local_ptrs: &HashMap<VirtualRegisterId, PtrOrigin>,
        loaded_vreg: VirtualRegisterId,
        loaded_slice: &[SymByte],
    ) -> bool {
        if self.multi_def_vregs.contains(&loaded_vreg) {
            return false;
        }
        let term = terminator_instruction(&block.terminator);
        if term
            .operands
            .iter()
            .any(|op| op.virtual_register == loaded_vreg)
        {
            return false;
        }
        for succ in terminator_successors(&block.terminator) {
            if succ.bindings.iter().any(|b| {
                matches!(
                    b.transport,
                    selected_instructions::SelectedValueTransport::Registers { argument, .. }
                        if argument == loaded_vreg
                )
            }) {
                return false;
            }
            for sb in &succ.structural_bindings {
                let uses_vreg = match sb.transport {
                    selected_instructions::SelectedStructuralTransport::Address {
                        base: selected_instructions::SelectedAddressBase::Register(r),
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        base: selected_instructions::SelectedAddressBase::Register(r),
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::WholeValue {
                        argument: r,
                        ..
                    } => r == loaded_vreg,
                    _ => false,
                };
                if uses_vreg {
                    return false;
                }
            }
        }

        // Only permit CopyI64, Store64(Local), Store(Local), or Store(External) matching a
        // promotable pattern; no chained external reads or arithmetic.
        let mut tracked: HashSet<VirtualRegisterId> = HashSet::new();
        tracked.insert(loaded_vreg);
        let is_low_vec = (loaded_slice.len() == 4 || loaded_slice.len() == 8)
            && match_vec_lanes(loaded_slice, 0).is_some();
        let is_high_vec = loaded_slice.len() == 8 && match_vec_lanes(loaded_slice, 8).is_some();
        let is_const = extract_const_pair(loaded_slice).is_some();

        // Check in forward order while also tracking CopyI64 derivatives ONLY if transitive
        // CopyI64 chains don't leak to terminator (check conservatively: disallow CopyI64 unless
        // single-use? Actually check every instruction against tracked!).
        let mut copy_origin_local = HashMap::new();
        for (at, inst) in rest.iter().enumerate() {
            match &inst.kind {
                SelectedInstructionKind::CopyI64
                    if inst.operands.len() == 2
                        && tracked.contains(&inst.operands[0].virtual_register) =>
                {
                    let dst = inst.operands[1].virtual_register;
                    if self.multi_def_vregs.contains(&dst) {
                        return false;
                    }
                    if !self.dst_only_local_or_promotable_store(
                        rest,
                        block,
                        block_local_ptrs,
                        dst,
                        is_low_vec,
                        is_high_vec,
                        is_const,
                    ) {
                        return false;
                    }
                    tracked.insert(dst);
                    copy_origin_local.insert(dst, true);
                }
                SelectedInstructionKind::Store64 {
                    slot: FrameStorageSlotId::Local(s),
                    ..
                } if self.local_slots.contains(s) => {
                    if tracked.contains(&inst.operands[0].virtual_register)
                        && slot_read_later(&rest[(at + 1)..], block_local_ptrs, *s)
                    {
                        return false;
                    }
                }
                SelectedInstructionKind::Store { byte_size, .. } => {
                    if inst.operands[0].virtual_register != loaded_vreg
                        && tracked.contains(&inst.operands[0].virtual_register)
                    {
                        return false;
                    }
                    if tracked.contains(&inst.operands[1].virtual_register) {
                        let ptr = inst.operands[0].virtual_register;
                        match block_local_ptrs
                            .get(&ptr)
                            .copied()
                            .or_else(|| self.resolve_ptr(ptr))
                        {
                            Some(PtrOrigin::Local { slot, .. }) => {
                                if slot_read_later(&rest[(at + 1)..], block_local_ptrs, slot) {
                                    return false;
                                }
                            }
                            Some(PtrOrigin::External { .. }) => {
                                if (*byte_size == 4 && loaded_slice.len() == 4 && is_low_vec)
                                    || (*byte_size == 8 && loaded_slice.len() == 8 && is_low_vec)
                                {
                                    // Will emit PackedStore32 / PackedStore64 directly.
                                } else if *byte_size == 8 && is_const {
                                    // Wait: external Store(Const) still uses loaded_vreg unless
                                    // coalesced with zero partner! Conservatively flush if Const.
                                    return false;
                                } else if *byte_size == 8 && is_high_vec {
                                    // High half cannot be emitted without partner coalescing ->
                                    // conservatively require flush unless coalesced cleanly.
                                    return false;
                                } else {
                                    return false;
                                }
                            }
                            None => return false,
                        }
                    }
                }
                _ => {
                    if inst
                        .operands
                        .iter()
                        .any(|op| tracked.contains(&op.virtual_register))
                    {
                        return false;
                    }
                }
            }
        }
        let _ = copy_origin_local;
        true
    }

    fn dst_only_local_or_promotable_store(
        &self,
        rest: &[SelectedInstruction],
        block: &SelectedBlock,
        block_local_ptrs: &HashMap<VirtualRegisterId, PtrOrigin>,
        vreg: VirtualRegisterId,
        is_low_vec: bool,
        is_high_vec: bool,
        is_const: bool,
    ) -> bool {
        let term = terminator_instruction(&block.terminator);
        if term.operands.iter().any(|op| op.virtual_register == vreg) {
            return false;
        }
        for succ in terminator_successors(&block.terminator) {
            if succ.bindings.iter().any(|b| {
                matches!(
                    b.transport,
                    selected_instructions::SelectedValueTransport::Registers { argument, .. }
                        if argument == vreg
                )
            }) {
                return false;
            }
        }
        for (at, inst) in rest.iter().enumerate() {
            for (pos, op) in inst.operands.iter().enumerate() {
                if op.virtual_register != vreg || matches!(op.access, RegisterOperandAccess::Def) {
                    continue;
                }
                match &inst.kind {
                    SelectedInstructionKind::Store64 {
                        slot: FrameStorageSlotId::Local(s),
                        ..
                    } if self.local_slots.contains(s) && pos == 0 => {
                        if slot_read_later(&rest[(at + 1)..], block_local_ptrs, *s) {
                            return false;
                        }
                    }
                    SelectedInstructionKind::Store { byte_size, .. } if pos == 1 => {
                        let ptr = inst.operands[0].virtual_register;
                        match block_local_ptrs
                            .get(&ptr)
                            .copied()
                            .or_else(|| self.resolve_ptr(ptr))
                        {
                            Some(PtrOrigin::Local { slot, .. }) => {
                                if slot_read_later(&rest[(at + 1)..], block_local_ptrs, slot) {
                                    return false;
                                }
                            }
                            Some(PtrOrigin::External { .. }) => {
                                let ok = (*byte_size == 4 || *byte_size == 8) && is_low_vec;
                                let _ = (is_high_vec, is_const);
                                if !ok {
                                    return false;
                                }
                            }
                            None => return false,
                        }
                    }
                    _ => return false,
                }
            }
        }
        true
    }

    fn promote_packed_inst(
        &mut self,
        out: &mut Vec<SelectedInstruction>,
        inst: &SelectedInstruction,
        spec: PackedOpSpec,
    ) -> Result<(), StructuralRewriteError> {
        let mut remapped_reads: Vec<SelectedInstructionId> = Vec::new();
        let mut inputs = Vec::with_capacity(spec.in_count);

        // For single-instruction LoadI16x4ZeroExtend, pass provenance directly to input resolve if
        // we can produce the zero-extended vector in one instruction.
        let is_zero_ext_load = matches!(
            inst.kind,
            SelectedInstructionKind::PackedLoadI16x4ZeroExtend
        );
        for i in 0..spec.in_count {
            let need_zext = is_zero_ext_load
                || matches!(inst.kind, SelectedInstructionKind::PackedWidenU8x4ToI16x8);
            let prov_for_only = if is_zero_ext_load {
                Some(inst.provenance.clone())
            } else {
                None
            };
            let (read_id, v) = self.resolve_packed_input(
                out,
                inst.operands[i].virtual_register,
                spec.in_widths[i],
                need_zext,
                prov_for_only,
            )?;
            if let Some(id) = read_id {
                remapped_reads.push(id);
            }
            inputs.push(v);
        }

        let (main_id_opt, v_out) = match &inst.kind {
            SelectedInstructionKind::PackedAddI16x8 => {
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedAddI16x8Reg,
                    self.packed_keys.add_reg,
                    &[inputs[0], inputs[1]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedSubI16x8 => {
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedSubI16x8Reg,
                    self.packed_keys.sub_reg,
                    &[inputs[0], inputs[1]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedShuffleI16x8 { lanes } => {
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedShuffleI16x8Reg { lanes: *lanes },
                    self.packed_keys.shuffle_reg,
                    &[inputs[0], inputs[1]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedShiftRightArithmeticI16x8 { count } => {
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { count: *count },
                    self.packed_keys.shift_right_reg,
                    &[inputs[0]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedWidenU8x8ToI16x8
            | SelectedInstructionKind::PackedWidenU8x4ToI16x8 => {
                let hz = matches!(inst.kind, SelectedInstructionKind::PackedWidenU8x4ToI16x8);
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg,
                    self.packed_keys.widen_u8x8_reg,
                    &[inputs[0]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, hz);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedNarrowI16x8ToU8x8Saturating
            | SelectedInstructionKind::PackedNarrowI16x8ToU8x4Saturating => {
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedNarrowI16x8ToU8x8SaturatingReg,
                    self.packed_keys.narrow_u8x8_reg,
                    &[inputs[0]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedAddU8x16
            | SelectedInstructionKind::PackedMinI16x8
            | SelectedInstructionKind::PackedCmpGtI16x8
            | SelectedInstructionKind::PackedBitAndI16x8
            | SelectedInstructionKind::PackedBitAndNotI16x8
            | SelectedInstructionKind::PackedAddU32x4
            | SelectedInstructionKind::PackedUdotU8x16ToU32x4
            | SelectedInstructionKind::PackedBitXorU64x2
            | SelectedInstructionKind::PackedClmulStepU64x2 => {
                let (reg_kind, reg_key) = match inst.kind {
                    SelectedInstructionKind::PackedAddU8x16 => (
                        SelectedInstructionKind::PackedAddU8x16Reg,
                        self.packed_keys.add_u8x16_reg,
                    ),
                    SelectedInstructionKind::PackedMinI16x8 => (
                        SelectedInstructionKind::PackedMinI16x8Reg,
                        self.packed_keys.min_i16x8_reg,
                    ),
                    SelectedInstructionKind::PackedCmpGtI16x8 => (
                        SelectedInstructionKind::PackedCmpGtI16x8Reg,
                        self.packed_keys.cmpgt_i16x8_reg,
                    ),
                    SelectedInstructionKind::PackedBitAndI16x8 => (
                        SelectedInstructionKind::PackedBitAndI16x8Reg,
                        self.packed_keys.bit_and_i16x8_reg,
                    ),
                    SelectedInstructionKind::PackedBitAndNotI16x8 => (
                        SelectedInstructionKind::PackedBitAndNotI16x8Reg,
                        self.packed_keys.bit_andnot_i16x8_reg,
                    ),
                    SelectedInstructionKind::PackedAddU32x4 => (
                        SelectedInstructionKind::PackedAddU32x4Reg,
                        self.packed_keys
                            .add_u32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedUdotU8x16ToU32x4 => (
                        SelectedInstructionKind::PackedUdotU8x16ToU32x4Reg,
                        self.packed_keys
                            .udot_u8x16_to_u32x4_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedBitXorU64x2 => (
                        SelectedInstructionKind::PackedBitXorU64x2Reg,
                        self.packed_keys
                            .bit_xor_u64x2_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    SelectedInstructionKind::PackedClmulStepU64x2 => (
                        SelectedInstructionKind::PackedClmulStepU64x2Reg,
                        self.packed_keys
                            .clmul_step_u64x2_reg
                            .ok_or_else(StructuralRewriteError::custody)?,
                    ),
                    _ => unreachable!(),
                };
                let (id, v) = if matches!(inst.kind, SelectedInstructionKind::PackedBitXorU64x2)
                    && let Some(xor_key) = self.packed_keys.clmul_xor_u64x2_reg
                    && let Some((ca, cb, xm)) = self
                        .clmul_origin
                        .get(&inputs[0])
                        .map(|&(a, b)| (a, b, inputs[1]))
                        .or_else(|| {
                            self.clmul_origin
                                .get(&inputs[1])
                                .map(|&(a, b)| (a, b, inputs[0]))
                        }) {
                    self.emit_def_inst(
                        out,
                        SelectedInstructionKind::PackedClmulXorU64x2Reg,
                        xor_key,
                        &[ca, cb, xm],
                        true,
                        inst.provenance.clone(),
                    )?
                } else {
                    let (id, v) = self.emit_def_inst(
                        out,
                        reg_kind,
                        reg_key,
                        &[inputs[0], inputs[1]],
                        true,
                        inst.provenance.clone(),
                    )?;
                    if matches!(inst.kind, SelectedInstructionKind::PackedClmulStepU64x2) {
                        self.clmul_origin.insert(v, (inputs[0], inputs[1]));
                    }
                    (id, v)
                };
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedAbsI16x8 => {
                let (id, v) = self.emit_def_inst(
                    out,
                    SelectedInstructionKind::PackedAbsI16x8Reg,
                    self.packed_keys.abs_i16x8_reg,
                    &[inputs[0]],
                    true,
                    inst.provenance.clone(),
                )?;
                self.vec_high8_zero.insert(v, false);
                (Some(id), v)
            }
            SelectedInstructionKind::PackedLoadI16x4ZeroExtend => {
                // resolve_packed_input already got prov_for_only and returned zero-extended v.
                if remapped_reads.is_empty() && !is_pure_provenance(&inst.provenance) {
                    // Rare case: input resolved via reused register/cached const while provenance
                    // had non-empty work/obligations/edges; force an explicit instruction to carry it.
                    let (id, v) = if let Some(&v_in) = inputs.first() {
                        let ptr_origin = self.resolve_ptr(inst.operands[0].virtual_register);
                        let _ = v_in;
                        if let Some(PtrOrigin::Local { slot, offset }) = ptr_origin {
                            self.flush_pending_overlap(out, slot, offset, 8, false)?;
                            let addr = self.local_addr_vreg(out, slot)?;
                            self.emit_def_inst(
                                out,
                                SelectedInstructionKind::PackedLoad64ZeroExtend {
                                    byte_offset: offset,
                                },
                                self.packed_keys.load_64,
                                &[addr],
                                true,
                                inst.provenance.clone(),
                            )?
                        } else {
                            return Err(StructuralRewriteError::custody());
                        }
                    } else {
                        return Err(StructuralRewriteError::custody());
                    };
                    self.vec_high8_zero.insert(v, true);
                    remapped_reads.push(id);
                    (None, v)
                } else {
                    (None, inputs[0])
                }
            }
            _ => unreachable!(),
        };

        let dst_ptr = inst.operands[spec.in_count].virtual_register;
        let mut store_id_opt = None;
        match self.resolve_ptr(dst_ptr) {
            Some(PtrOrigin::Local { slot, offset }) => {
                self.record_local_vec_write(out, slot, offset, spec.out_bytes, v_out)?;
            }
            Some(PtrOrigin::External { base, offset }) => {
                let (kind, key) = match spec.out_bytes {
                    16 => (
                        SelectedInstructionKind::PackedStore128 {
                            byte_offset: offset,
                        },
                        self.packed_keys.store_128,
                    ),
                    8 => (
                        SelectedInstructionKind::PackedStore64 {
                            byte_offset: offset,
                        },
                        self.packed_keys.store_64,
                    ),
                    4 => (
                        SelectedInstructionKind::PackedStore32 {
                            byte_offset: offset,
                        },
                        self.packed_keys.store_32,
                    ),
                    _ => return Err(StructuralRewriteError::custody()),
                };
                let s_inst = self.make_inst(
                    kind,
                    key,
                    &[base, v_out],
                    if main_id_opt.is_none() && remapped_reads.is_empty() {
                        inst.provenance.clone()
                    } else {
                        SelectedInstructionProvenance::default()
                    },
                )?;
                store_id_opt = Some(s_inst.id);
                out.push(s_inst);
                self.invalidate_ext_loads();
            }
            None => return Err(StructuralRewriteError::custody()),
        }

        // Update memory_accesses mapping for `inst.id`.
        if remapped_reads.is_empty() && store_id_opt.is_none() {
            self.mem_delete.insert(inst.id);
        } else {
            let entry = self.mem_remap.entry(inst.id).or_default();
            for r in remapped_reads {
                entry.push((true, r));
            }
            if let Some(s) = store_id_opt {
                entry.push((false, s));
            }
        }
        Ok(())
    }
}

#[allow(clippy::too_many_arguments)]
fn coalesce_external_stores(
    insts: &mut Vec<SelectedInstruction>,
    ext_store8_info: &mut HashMap<SelectedInstructionId, ExtStore8Info>,
    environment: &ValidatedTargetRegisterEnvironment,
    packed_keys: &PackedRegKeys,
    vec128_class: RegisterClassId,
    local_slots: &HashSet<LocalStorageSlotId>,
    multi_def_vregs: &HashSet<VirtualRegisterId>,
    next_inst_id: &mut u32,
    next_vreg_id: &mut u32,
    added_vregs: &mut Vec<VirtualRegister>,
    mem_remap: &mut HashMap<SelectedInstructionId, Vec<(bool, SelectedInstructionId)>>,
    mem_delete: &mut HashSet<SelectedInstructionId>,
) -> Result<(), StructuralRewriteError> {
    let block_local_ptrs = collect_block_local_ptrs(insts, local_slots, multi_def_vregs);
    let mut last_zero_store: Option<(usize, VirtualRegisterId)> = None;
    let mut removed = vec![false; insts.len()];

    let mut i = 0;
    while i < insts.len() {
        if removed[i] {
            i += 1;
            continue;
        }
        let Some(info1) = ext_store8_info.get(&insts[i].id).copied() else {
            i += 1;
            continue;
        };
        if !is_pure_provenance(&insts[i].provenance) {
            i += 1;
            continue;
        }

        // Scan forward over instructions that do not touch memory or redefine `info1.base`.
        let mut match_idx = None;
        let limit = (i + 1 + MAX_EXTERNAL_COALESCE_WINDOW).min(insts.len());
        for (j, mid) in insts.iter().enumerate().take(limit).skip(i + 1) {
            if removed[j] {
                continue;
            }
            if let Some(info2) = ext_store8_info.get(&mid.id).copied()
                && info2.base == info1.base
                && (info1.offset.saturating_add(8) == info2.offset
                    || info2.offset.saturating_add(8) == info1.offset)
            {
                let compatible = match (info1.source, info2.source) {
                    (ExtStore8Source::Zero, ExtStore8Source::Zero) => Some(None),
                    (ExtStore8Source::VecLow8(v1), ExtStore8Source::VecHigh8(v2))
                        if v1 == v2 && info1.offset.saturating_add(8) == info2.offset =>
                    {
                        Some(Some(v1))
                    }
                    (ExtStore8Source::VecHigh8(v1), ExtStore8Source::VecLow8(v2))
                        if v1 == v2 && info2.offset.saturating_add(8) == info1.offset =>
                    {
                        Some(Some(v1))
                    }
                    _ => None,
                };
                if let Some(vec_opt) = compatible
                    && is_pure_provenance(&mid.provenance)
                {
                    match_idx = Some((j, info1.offset.min(info2.offset), vec_opt));
                    break;
                }
            }
            if !is_memory_barrier_free_for_coalesce(mid, local_slots, &block_local_ptrs)
                || mid.operands.iter().any(|o| {
                    matches!(
                        o.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ) && o.virtual_register == info1.base
                })
                || multi_def_vregs.contains(&info1.base)
            {
                break;
            }
        }

        if let Some((j, low_off, vec_opt)) = match_idx {
            let old1 = insts[i].id;
            removed[i] = true;
            let store_vreg = match vec_opt {
                Some(v) => v,
                None => {
                    // Keep the zero in a vector register only across a store run that
                    // the selector can cross. An intervening call can clobber every lane.
                    let reusable = last_zero_store.filter(|&(last, _)| {
                        last < i
                            && insts[last + 1..i].iter().all(|instruction| {
                                is_memory_barrier_free_for_coalesce(
                                    instruction,
                                    local_slots,
                                    &block_local_ptrs,
                                )
                            })
                    });
                    let zero = if let Some((_, zero)) = reusable {
                        zero
                    } else {
                        let z_id = SelectedInstructionId(*next_inst_id);
                        *next_inst_id += 1;
                        let z_reg = VirtualRegisterId(*next_vreg_id);
                        *next_vreg_id += 1;
                        added_vregs.push(VirtualRegister {
                            id: z_reg,
                            scalar_type: packed_vector_scalar_type(),
                            class: vec128_class,
                            origin: VirtualRegisterOrigin::InstructionScratch {
                                instruction: z_id,
                                operand: 0,
                            },
                            definition_site: None,
                            entry_fixed_view: None,
                        });
                        let z_row = constraint_row(environment, packed_keys.materialize_zero)?;
                        let z_inst = SelectedInstruction {
                            id: z_id,
                            kind: SelectedInstructionKind::PackedMaterializeZero,
                            constraint: packed_keys.materialize_zero,
                            operands: make_operands(z_row, &[z_reg]),
                            implicit_uses: z_row.implicit_uses.clone(),
                            implicit_defs: z_row.implicit_defs.clone(),
                            clobbers: z_row.clobbers.clone(),
                            provenance: SelectedInstructionProvenance::default(),
                        };
                        insts[i] = z_inst;
                        removed[i] = false;
                        z_reg
                    };
                    last_zero_store = Some((j, zero));
                    zero
                }
            };
            let coalesced_id = SelectedInstructionId(*next_inst_id);
            *next_inst_id += 1;
            let store_row = constraint_row(environment, packed_keys.store_128)?;

            let old2 = insts[j].id;
            let prov = insts[j].provenance.clone();
            insts[j] = SelectedInstruction {
                id: coalesced_id,
                kind: SelectedInstructionKind::PackedStore128 {
                    byte_offset: low_off,
                },
                constraint: packed_keys.store_128,
                operands: make_operands(store_row, &[info1.base, store_vreg]),
                implicit_uses: store_row.implicit_uses.clone(),
                implicit_defs: store_row.implicit_defs.clone(),
                clobbers: store_row.clobbers.clone(),
                provenance: prov,
            };
            mem_delete.insert(old1);
            mem_remap
                .entry(old2)
                .or_default()
                .push((false, coalesced_id));
        }
        i += 1;
    }

    if removed.iter().any(|&r| r) {
        let mut idx = 0usize;
        insts.retain(|_| {
            let keep = !removed[idx];
            idx += 1;
            keep
        });
    }
    Ok(())
}

/// Whether any of `later` may read `slot`'s memory. A load whose flush is
/// elided leaves its destination register without the slot's bytes, so a copy
/// of it stored to another local slot leaves that slot's memory stale too; the
/// elision is sound only while nothing reads that slot's memory afterwards.
/// Writing through a pointer and deriving a pointer are not reads; every other
/// use of a pointer into the slot counts as one.
fn slot_read_later(
    later: &[SelectedInstruction],
    block_local_ptrs: &HashMap<VirtualRegisterId, PtrOrigin>,
    slot: LocalStorageSlotId,
) -> bool {
    later.iter().any(|inst| {
        inst.operands.iter().enumerate().any(|(pos, op)| {
            if matches!(op.access, RegisterOperandAccess::Def) {
                return false;
            }
            let Some(&PtrOrigin::Local { slot: s, .. }) =
                block_local_ptrs.get(&op.virtual_register)
            else {
                return false;
            };
            if s != slot {
                return false;
            }
            let writes_through =
                pos == 0 && pointer_access(&inst.kind).is_some_and(|(writes, ..)| writes);
            let derives = pos == 0
                && matches!(
                    inst.kind,
                    SelectedInstructionKind::CopyI64
                        | SelectedInstructionKind::AddressOffset { .. }
                );
            !(writes_through || derives)
        })
    })
}

fn collect_block_local_ptrs(
    insts: &[SelectedInstruction],
    local_slots: &HashSet<LocalStorageSlotId>,
    multi_def_vregs: &HashSet<VirtualRegisterId>,
) -> HashMap<VirtualRegisterId, PtrOrigin> {
    let mut ptrs = HashMap::new();
    for inst in insts {
        match &inst.kind {
            SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset,
            } if local_slots.contains(slot) => {
                if let Some(dst) = inst.operands.first().map(|o| o.virtual_register)
                    && !multi_def_vregs.contains(&dst)
                {
                    ptrs.insert(
                        dst,
                        PtrOrigin::Local {
                            slot: *slot,
                            offset: *byte_offset,
                        },
                    );
                }
            }
            SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                let dst = inst.operands[1].virtual_register;
                if !multi_def_vregs.contains(&dst)
                    && let Some(&orig) = ptrs.get(&inst.operands[0].virtual_register)
                {
                    ptrs.insert(dst, orig);
                }
            }
            SelectedInstructionKind::AddressOffset { byte_offset } if inst.operands.len() == 2 => {
                let dst = inst.operands[1].virtual_register;
                if !multi_def_vregs.contains(&dst)
                    && let Some(PtrOrigin::Local { slot, offset }) =
                        ptrs.get(&inst.operands[0].virtual_register).copied()
                    && let Some(sum) = offset.checked_add(*byte_offset)
                {
                    ptrs.insert(dst, PtrOrigin::Local { slot, offset: sum });
                }
            }
            _ => {}
        }
    }
    ptrs
}

fn is_memory_barrier_free_for_coalesce(
    inst: &SelectedInstruction,
    local_slots: &HashSet<LocalStorageSlotId>,
    block_local_ptrs: &HashMap<VirtualRegisterId, PtrOrigin>,
) -> bool {
    match &inst.kind {
        _ if register_op_purity(&inst.kind).is_some() => true,
        SelectedInstructionKind::Store64 {
            slot: FrameStorageSlotId::Local(s),
            ..
        } => local_slots.contains(s),
        _ if pointer_access(&inst.kind).is_some() => {
            !inst.operands.is_empty()
                && block_local_ptrs.contains_key(&inst.operands[0].virtual_register)
        }
        _ => false,
    }
}

/// Register-only instructions that dead-code elimination may drop and store
/// coalescing may move across. `Some(true)` marks the scalar address and
/// arithmetic forms, which elimination drops when their provenance carries no
/// work or edges; `Some(false)` marks packed register forms, whose provenance
/// must also carry no obligations.
fn register_op_purity(kind: &SelectedInstructionKind) -> Option<bool> {
    match kind {
        SelectedInstructionKind::MaterializeI64 { .. }
        | SelectedInstructionKind::CopyI64
        | SelectedInstructionKind::AddressOffset { .. }
        | SelectedInstructionKind::FrameAddress { .. }
        | SelectedInstructionKind::ByteViewAddress
        | SelectedInstructionKind::WrappingMultiplyI64
        | SelectedInstructionKind::WrappingAddI64
        | SelectedInstructionKind::WrappingSubtractI64
        | SelectedInstructionKind::ExactAddI64 { .. }
        | SelectedInstructionKind::ExactAddI64Immediate { .. }
        | SelectedInstructionKind::ExactSubtractI64 { .. }
        | SelectedInstructionKind::ExactSubtractI64Immediate { .. } => Some(true),
        SelectedInstructionKind::PackedMaterializeZero
        | SelectedInstructionKind::PackedFromGpr64ZeroExtend
        | SelectedInstructionKind::PackedFromGpr64Pair
        | SelectedInstructionKind::PackedAddI16x8Reg
        | SelectedInstructionKind::PackedSubI16x8Reg
        | SelectedInstructionKind::PackedShiftRightArithmeticI16x8Reg { .. }
        | SelectedInstructionKind::PackedShuffleI16x8Reg { .. }
        | SelectedInstructionKind::PackedWidenU8x8ToI16x8Reg
        | SelectedInstructionKind::PackedNarrowI16x8ToU8x8SaturatingReg
        | SelectedInstructionKind::PackedAddU8x16Reg
        | SelectedInstructionKind::PackedMinI16x8Reg
        | SelectedInstructionKind::PackedCmpGtI16x8Reg
        | SelectedInstructionKind::PackedBitAndI16x8Reg
        | SelectedInstructionKind::PackedBitAndNotI16x8Reg
        | SelectedInstructionKind::PackedAbsI16x8Reg
        | SelectedInstructionKind::PackedAddU32x4Reg
        | SelectedInstructionKind::PackedUdotU8x16ToU32x4Reg
        | SelectedInstructionKind::PackedBitXorU64x2Reg
        | SelectedInstructionKind::PackedClmulStepU64x2Reg
        | SelectedInstructionKind::PackedClmulXorU64x2Reg => Some(false),
        _ => None,
    }
}

/// The byte window a load or store reaches through its pointer operand
/// (operand 0): whether it writes, its offset from the pointer and its width.
fn pointer_access(kind: &SelectedInstructionKind) -> Option<(bool, u32, usize)> {
    Some(match *kind {
        SelectedInstructionKind::Load8 { byte_offset } => (false, byte_offset, 1),
        SelectedInstructionKind::Load16 { byte_offset } => (false, byte_offset, 2),
        SelectedInstructionKind::Load32 { byte_offset } => (false, byte_offset, 4),
        SelectedInstructionKind::Load64 { byte_offset } => (false, byte_offset, 8),
        SelectedInstructionKind::PackedLoad128 { byte_offset } => (false, byte_offset, 16),
        SelectedInstructionKind::PackedLoad64ZeroExtend { byte_offset } => (false, byte_offset, 8),
        SelectedInstructionKind::PackedLoad32ZeroExtend { byte_offset } => (false, byte_offset, 4),
        SelectedInstructionKind::Store {
            byte_offset,
            byte_size,
        } => (true, byte_offset, byte_size as usize),
        SelectedInstructionKind::PackedStore128 { byte_offset } => (true, byte_offset, 16),
        SelectedInstructionKind::PackedStore64 { byte_offset } => (true, byte_offset, 8),
        SelectedInstructionKind::PackedStore32 { byte_offset } => (true, byte_offset, 4),
        _ => return None,
    })
}

fn eliminate_dead_local_stores(
    insts: &mut Vec<SelectedInstruction>,
    slot_sizes: &HashMap<LocalStorageSlotId, usize>,
    local_slots: &HashSet<LocalStorageSlotId>,
    multi_def_vregs: &HashSet<VirtualRegisterId>,
    protected_origin_insts: &HashSet<SelectedInstructionId>,
) -> bool {
    if local_slots.is_empty() {
        return false;
    }
    let ptr_origin = collect_block_local_ptrs(insts, local_slots, multi_def_vregs);

    let mut live_bytes: HashMap<LocalStorageSlotId, Vec<bool>> = local_slots
        .iter()
        .map(|&s| (s, vec![false; slot_sizes[&s]]))
        .collect();
    let mut removed = vec![false; insts.len()];

    for (idx, inst) in insts.iter().enumerate().rev() {
        let (writes, off, width) = match inst.kind {
            SelectedInstructionKind::Store64 {
                slot: FrameStorageSlotId::Local(slot),
                byte_offset,
            } if local_slots.contains(&slot) => (true, (slot, byte_offset as usize), 8),
            _ => {
                let Some((writes, byte_offset, width)) = pointer_access(&inst.kind) else {
                    continue;
                };
                let Some(&PtrOrigin::Local { slot, offset }) =
                    ptr_origin.get(&inst.operands[0].virtual_register)
                else {
                    continue;
                };
                (writes, (slot, (offset + byte_offset) as usize), width)
            }
        };
        let (slot, off) = off;
        let live = &mut live_bytes.get_mut(&slot).unwrap()[off..(off + width)];
        if !writes {
            live.fill(true);
        } else if !live.iter().any(|&b| b)
            && is_pure_provenance(&inst.provenance)
            && !protected_origin_insts.contains(&inst.id)
        {
            removed[idx] = true;
        } else {
            live.fill(false);
        }
    }

    let any_removed = removed.iter().any(|&r| r);
    if any_removed {
        let mut idx = 0usize;
        insts.retain(|_| {
            let keep = !removed[idx];
            idx += 1;
            keep
        });
    }
    any_removed
}

fn dce_and_copy_prop(
    function: &mut SelectedFunction,
    slot_sizes: &HashMap<LocalStorageSlotId, usize>,
    non_escaping_by_block: &HashMap<usize, HashSet<LocalStorageSlotId>>,
    multi_def_vregs: &HashSet<VirtualRegisterId>,
    folded_ext_loads: &HashSet<SelectedInstructionId>,
) {
    let reg_class_map: HashMap<VirtualRegisterId, RegisterClassId> = function
        .virtual_registers
        .iter()
        .map(|r| (r.id, r.class))
        .collect();
    let mut fixed_entry_vregs: HashSet<VirtualRegisterId> = function
        .virtual_registers
        .iter()
        .filter(|r| r.entry_fixed_view.is_some())
        .map(|r| r.id)
        .collect();
    for inst in function.blocks.iter().flat_map(block_instructions) {
        for op in &inst.operands {
            if op.fixed_view.is_some() || op.tied_to.is_some() {
                fixed_entry_vregs.insert(op.virtual_register);
            }
        }
    }

    loop {
        let mut changed = false;

        // Collect block occurrence sets so we only propagate CopyI64 when dst is local to 1 block.
        let mut vreg_blocks: HashMap<VirtualRegisterId, HashSet<usize>> = HashMap::new();
        for (b_idx, block) in function.blocks.iter().enumerate() {
            for inst in block_instructions(block) {
                for op in &inst.operands {
                    vreg_blocks
                        .entry(op.virtual_register)
                        .or_default()
                        .insert(b_idx);
                }
            }
            for succ in terminator_successors(&block.terminator) {
                successor_registers(succ, |role, register| {
                    if matches!(
                        role,
                        EdgeRegister::Argument | EdgeRegister::Parameter | EdgeRegister::Structural
                    ) {
                        vreg_blocks.entry(register).or_default().insert(b_idx);
                    }
                });
            }
        }

        // Function-wide FrameAddress -> (FrameStorageSlotId, byte_offset) tracking,
        // plus read-only slot detection so immutable Parameter/Local slots can reuse
        // Load64 / PackedLoad128 across stores to unrelated pointers and delete dead loads.
        let mut frame_slot_ptr: HashMap<VirtualRegisterId, (FrameStorageSlotId, u32)> =
            HashMap::new();
        for _ in 0..4 {
            let prev_len = frame_slot_ptr.len();
            for block in &function.blocks {
                for inst in &block.instructions {
                    match &inst.kind {
                        SelectedInstructionKind::FrameAddress { slot, byte_offset }
                            if !inst.operands.is_empty() =>
                        {
                            let dst = inst.operands[0].virtual_register;
                            if !multi_def_vregs.contains(&dst) {
                                frame_slot_ptr.insert(dst, (*slot, *byte_offset));
                            }
                        }
                        SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                            let dst = inst.operands[1].virtual_register;
                            if !multi_def_vregs.contains(&dst)
                                && let Some(&orig) =
                                    frame_slot_ptr.get(&inst.operands[0].virtual_register)
                            {
                                frame_slot_ptr.insert(dst, orig);
                            }
                        }
                        SelectedInstructionKind::AddressOffset { byte_offset }
                            if inst.operands.len() == 2 =>
                        {
                            let dst = inst.operands[1].virtual_register;
                            if !multi_def_vregs.contains(&dst)
                                && let Some(&(slot, off)) =
                                    frame_slot_ptr.get(&inst.operands[0].virtual_register)
                                && let Some(sum) = off.checked_add(*byte_offset)
                            {
                                frame_slot_ptr.insert(dst, (slot, sum));
                            }
                        }
                        _ => {}
                    }
                }
            }
            if frame_slot_ptr.len() == prev_len {
                break;
            }
        }
        let mut escaped_slots: HashSet<FrameStorageSlotId> = HashSet::new();
        for block in &function.blocks {
            for inst in &block.instructions {
                for (pos, op) in inst.operands.iter().enumerate() {
                    if matches!(op.access, RegisterOperandAccess::Def) {
                        continue;
                    }
                    let Some(&(slot, _)) = frame_slot_ptr.get(&op.virtual_register) else {
                        continue;
                    };
                    let safe_use = (pos == 0
                        && (matches!(
                            inst.kind,
                            SelectedInstructionKind::CopyI64
                                | SelectedInstructionKind::AddressOffset { .. }
                                | SelectedInstructionKind::CopyBytes
                                | SelectedInstructionKind::ZeroBytes
                        ) || pointer_access(&inst.kind).is_some()))
                        || (pos == 1 && matches!(inst.kind, SelectedInstructionKind::CopyBytes))
                        || packed_op_spec(&inst.kind).is_some_and(|spec| pos <= spec.in_count);
                    let is_call_arg = matches!(
                        inst.kind,
                        SelectedInstructionKind::CallUnit { .. }
                            | SelectedInstructionKind::CallScalar { .. }
                            | SelectedInstructionKind::CallAggregate { .. }
                            | SelectedInstructionKind::NormalizedForeignCall { .. }
                    );
                    if !safe_use && !is_call_arg {
                        escaped_slots.insert(slot);
                    }
                }
            }
            let term = terminator_instruction(&block.terminator);
            for op in &term.operands {
                if let Some(&(slot, _)) = frame_slot_ptr.get(&op.virtual_register) {
                    escaped_slots.insert(slot);
                }
            }
        }

        // Propagate CopyI64 and CSE identical Load64/PackedLoad128 from immutable FrameAddress
        // slots within each single block.
        for (b_idx, block) in function.blocks.iter_mut().enumerate() {
            let mut copy_map: HashMap<VirtualRegisterId, VirtualRegisterId> = HashMap::new();
            let mut cached_loads: HashMap<(FrameStorageSlotId, u32, bool), VirtualRegisterId> =
                HashMap::new();
            let mut cached_bva: HashMap<(VirtualRegisterId, VirtualRegisterId), VirtualRegisterId> =
                HashMap::new();
            for inst in &block.instructions {
                if matches!(inst.kind, SelectedInstructionKind::CopyI64)
                    && inst.operands.len() == 2
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[1].fixed_view.is_none()
                    && inst.operands[1].tied_to.is_none()
                    && is_pure_scalar_provenance(&inst.provenance)
                {
                    let src = inst.operands[0].virtual_register;
                    let dst = inst.operands[1].virtual_register;
                    if src != dst
                        && !multi_def_vregs.contains(&src)
                        && !multi_def_vregs.contains(&dst)
                        && !fixed_entry_vregs.contains(&src)
                        && !fixed_entry_vregs.contains(&dst)
                        && reg_class_map.get(&src) == reg_class_map.get(&dst)
                        && vreg_blocks
                            .get(&dst)
                            .is_some_and(|s| s.len() == 1 && s.contains(&b_idx))
                    {
                        let root = copy_map.get(&src).copied().unwrap_or(src);
                        copy_map.insert(dst, root);
                    }
                } else if matches!(inst.kind, SelectedInstructionKind::ByteViewAddress)
                    && inst.operands.len() == 3
                    && inst.operands[0].fixed_view.is_none()
                    && inst.operands[1].fixed_view.is_none()
                    && inst.operands[2].fixed_view.is_none()
                    && inst.operands[2].tied_to.is_none()
                    && is_pure_scalar_provenance(&inst.provenance)
                {
                    let a = copy_map
                        .get(&inst.operands[0].virtual_register)
                        .copied()
                        .unwrap_or(inst.operands[0].virtual_register);
                    let b = copy_map
                        .get(&inst.operands[1].virtual_register)
                        .copied()
                        .unwrap_or(inst.operands[1].virtual_register);
                    let dst = inst.operands[2].virtual_register;
                    if !multi_def_vregs.contains(&a)
                        && !multi_def_vregs.contains(&b)
                        && !multi_def_vregs.contains(&dst)
                        && !fixed_entry_vregs.contains(&dst)
                    {
                        let key = (a, b);
                        if let Some(&prev) = cached_bva.get(&key) {
                            if prev != dst
                                && reg_class_map.get(&prev) == reg_class_map.get(&dst)
                                && vreg_blocks
                                    .get(&dst)
                                    .is_some_and(|s| s.len() == 1 && s.contains(&b_idx))
                            {
                                copy_map.insert(dst, prev);
                            }
                        } else {
                            cached_bva.insert(key, dst);
                        }
                    }
                } else if let SelectedInstructionKind::Load64 { byte_offset }
                | SelectedInstructionKind::PackedLoad128 { byte_offset } = inst.kind
                {
                    let is_vec128 =
                        matches!(inst.kind, SelectedInstructionKind::PackedLoad128 { .. });
                    if inst.operands.len() == 2
                        && inst.operands[0].fixed_view.is_none()
                        && inst.operands[1].fixed_view.is_none()
                        && inst.operands[1].tied_to.is_none()
                        && is_pure_provenance(&inst.provenance)
                        && let Some(&(slot, base_off)) =
                            frame_slot_ptr.get(&inst.operands[0].virtual_register)
                        && let Some(total_off) = base_off.checked_add(byte_offset)
                    {
                        let dst = inst.operands[1].virtual_register;
                        if !multi_def_vregs.contains(&dst) && !fixed_entry_vregs.contains(&dst) {
                            let key = (slot, total_off, is_vec128);
                            if let Some(&prev) = cached_loads.get(&key) {
                                if prev != dst
                                    && reg_class_map.get(&prev) == reg_class_map.get(&dst)
                                    && vreg_blocks
                                        .get(&dst)
                                        .is_some_and(|s| s.len() == 1 && s.contains(&b_idx))
                                {
                                    let root = copy_map.get(&prev).copied().unwrap_or(prev);
                                    copy_map.insert(dst, root);
                                }
                            } else {
                                cached_loads.insert(key, dst);
                            }
                        }
                    }
                } else if let SelectedInstructionKind::Store64 { slot, .. } = inst.kind {
                    cached_loads.retain(|&(s, _, _), _| s != slot);
                } else if pointer_access(&inst.kind).is_some_and(|(writes, ..)| writes)
                    || matches!(
                        inst.kind,
                        SelectedInstructionKind::CopyBytes | SelectedInstructionKind::ZeroBytes
                    )
                {
                    if let Some(&(slot, _)) = inst
                        .operands
                        .first()
                        .and_then(|o| frame_slot_ptr.get(&o.virtual_register))
                    {
                        cached_loads.retain(|&(s, _, _), _| s != slot);
                    } else {
                        cached_loads.retain(|&(s, _, _), _| !escaped_slots.contains(&s));
                    }
                } else if let Some(spec) = packed_op_spec(&inst.kind) {
                    if let Some(&(slot, _)) = inst
                        .operands
                        .get(spec.in_count)
                        .and_then(|o| frame_slot_ptr.get(&o.virtual_register))
                    {
                        cached_loads.retain(|&(s, _, _), _| s != slot);
                    } else {
                        cached_loads.retain(|&(s, _, _), _| !escaped_slots.contains(&s));
                    }
                } else if register_op_purity(&inst.kind).is_none()
                    && !pointer_access(&inst.kind).is_some_and(|(writes, ..)| !writes)
                {
                    cached_loads.clear();
                }
            }
            if !copy_map.is_empty() {
                for inst in &mut block.instructions {
                    for op in &mut inst.operands {
                        if matches!(op.access, RegisterOperandAccess::Use)
                            && op.fixed_view.is_none()
                            && op.tied_to.is_none()
                            && let Some(&rep) = copy_map.get(&op.virtual_register)
                        {
                            op.virtual_register = rep;
                            changed = true;
                        }
                    }
                }
            }
        }

        // Compute global Use set across all instructions, terminators, and successor transports.
        let used = collect_used_vregs(function);
        // Protect origin instructions of still-used virtual registers so
        // `prune_dead_metadata` never drops a live register whose origin
        // instruction was removed. Once a register is unused, its defining
        // CopyI64/Load/Store is free to be eliminated.
        let protected_origin_insts: HashSet<SelectedInstructionId> = function
            .virtual_registers
            .iter()
            .filter(|r| used.contains(&r.id))
            .filter_map(|r| match r.origin {
                VirtualRegisterOrigin::InstructionScratch { instruction, .. }
                | VirtualRegisterOrigin::StructuralObservation { instruction, .. }
                | VirtualRegisterOrigin::ScalarAbiAddress { instruction, .. }
                | VirtualRegisterOrigin::SpillAddress { instruction, .. }
                | VirtualRegisterOrigin::AbiTransport { instruction, .. }
                | VirtualRegisterOrigin::InstructionResult { instruction, .. } => Some(instruction),
                _ => None,
            })
            .collect();

        for (b_idx, block) in function.blocks.iter_mut().enumerate() {
            let orig_len = block.instructions.len();
            block.instructions.retain(|inst| {
                if protected_origin_insts.contains(&inst.id) {
                    return true;
                }
                let removable = match register_op_purity(&inst.kind) {
                    Some(true) => is_pure_scalar_provenance(&inst.provenance),
                    Some(false) => is_pure_provenance(&inst.provenance),
                    None => {
                        pointer_access(&inst.kind).is_some_and(|(writes, ..)| !writes)
                            && is_pure_provenance(&inst.provenance)
                            && ((!inst.operands.is_empty()
                                && frame_slot_ptr.contains_key(&inst.operands[0].virtual_register))
                                || folded_ext_loads.contains(&inst.id))
                    }
                };
                if !removable {
                    return true;
                }
                inst.operands.iter().any(|op| {
                    matches!(
                        op.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ) && (used.contains(&op.virtual_register)
                        || multi_def_vregs.contains(&op.virtual_register))
                })
            });
            if block.instructions.len() != orig_len {
                changed = true;
            }
            if let Some(local_slots) = non_escaping_by_block.get(&b_idx)
                && eliminate_dead_local_stores(
                    &mut block.instructions,
                    slot_sizes,
                    local_slots,
                    multi_def_vregs,
                    &protected_origin_insts,
                )
            {
                changed = true;
            }
        }

        if !changed {
            break;
        }
    }
}

fn collect_used_vregs(function: &SelectedFunction) -> HashSet<VirtualRegisterId> {
    let mut used = HashSet::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                ) {
                    used.insert(op.virtual_register);
                }
            }
        }
        let term = terminator_instruction(&block.terminator);
        for op in &term.operands {
            used.insert(op.virtual_register);
        }
        for succ in terminator_successors(&block.terminator) {
            successor_registers(succ, |role, register| {
                if !matches!(role, EdgeRegister::Parameter | EdgeRegister::CaseParameter) {
                    used.insert(register);
                }
            });
        }
    }
    used
}

fn reconcile_memory_accesses(
    function: &mut SelectedFunction,
    mem_remap: &HashMap<SelectedInstructionId, Vec<(bool, SelectedInstructionId)>>,
    mem_delete: &HashSet<SelectedInstructionId>,
) {
    let mut expanded = Vec::with_capacity(function.memory_accesses.len());
    for access in function.memory_accesses.drain(..) {
        if mem_delete.contains(&access.instruction) {
            continue;
        }
        if let Some(targets) = mem_remap.get(&access.instruction) {
            let is_write = matches!(
                access.role,
                SelectedMemoryAccessRole::WritePlace
                    | SelectedMemoryAccessRole::WriteBacking
                    | SelectedMemoryAccessRole::WriteBackingSpan
                    | SelectedMemoryAccessRole::WriteLocal { .. }
                    | SelectedMemoryAccessRole::WriteOutgoing { .. }
                    | SelectedMemoryAccessRole::WriteIndexedPrimitive { .. }
                    | SelectedMemoryAccessRole::WriteIndexedStructural { .. }
                    | SelectedMemoryAccessRole::WriteByteSpan { .. }
                    | SelectedMemoryAccessRole::WriteByteSequence { .. }
                    | SelectedMemoryAccessRole::WriteElementView { .. }
            );
            let mut assigned = false;
            for &(target_is_read, new_id) in targets {
                if target_is_read != is_write {
                    let mut cloned = access.clone();
                    cloned.instruction = new_id;
                    expanded.push(cloned);
                    assigned = true;
                    break;
                }
            }
            let _ = assigned;
        } else {
            expanded.push(access);
        }
    }

    let mut surviving_insts = HashSet::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            surviving_insts.insert(inst.id);
        }
        surviving_insts.insert(terminator_instruction(&block.terminator).id);
    }
    expanded.retain(|access| surviving_insts.contains(&access.instruction));
    function.memory_accesses = expanded;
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

fn make_operands(
    row: &RegisterInstructionConstraint,
    vregs: &[VirtualRegisterId],
) -> Vec<SelectedOperand> {
    assert_eq!(row.operands.len(), vregs.len());
    row.operands
        .iter()
        .zip(vregs.iter().copied())
        .map(|(c, vreg)| SelectedOperand {
            operand: c.operand,
            virtual_register: vreg,
            access: c.access,
            class: c.class,
            fixed_view: c.fixed_view,
            tied_to: c.tied_to,
            early_clobber: c.early_clobber,
        })
        .collect()
}

fn is_pure_provenance(p: &SelectedInstructionProvenance) -> bool {
    p.work.is_empty() && p.obligations.is_empty() && p.edges.is_empty()
}

fn is_pure_scalar_provenance(p: &SelectedInstructionProvenance) -> bool {
    p.work.is_empty() && p.edges.is_empty()
}

fn integer_value_to_u64(v: IntegerValue) -> Option<u64> {
    match v {
        IntegerValue::Signed(x) => i64::try_from(x).ok().map(|n| n as u64),
        IntegerValue::Unsigned(x) => u64::try_from(x).ok(),
    }
}

fn const_bytes_u64(v: u64) -> [SymByte; 8] {
    v.to_le_bytes().map(SymByte::Const)
}

fn extract_const_pair(slice: &[SymByte]) -> Option<(u64, u64)> {
    let mut lo = [0u8; 8];
    let mut hi = [0u8; 8];
    for (idx, b) in slice.iter().enumerate() {
        let SymByte::Const(val) = *b else {
            return None;
        };
        if idx < 8 {
            lo[idx] = val;
        } else {
            hi[idx - 8] = val;
        }
    }
    Some((u64::from_le_bytes(lo), u64::from_le_bytes(hi)))
}

fn match_vec_lanes(slice: &[SymByte], start_byte: u8) -> Option<VirtualRegisterId> {
    let SymByte::VecLaneByte { vreg, byte_index } = slice.first().copied()? else {
        return None;
    };
    if byte_index != start_byte {
        return None;
    }
    for (offset, &b) in slice.iter().enumerate() {
        let SymByte::VecLaneByte {
            vreg: cand,
            byte_index: idx,
        } = b
        else {
            return None;
        };
        if cand != vreg || idx != start_byte + offset as u8 {
            return None;
        }
    }
    Some(vreg)
}

fn match_gpr_bytes(slice: &[SymByte]) -> Option<VirtualRegisterId> {
    let SymByte::GprByte {
        vreg,
        byte_index: 0,
    } = slice.first().copied()?
    else {
        return None;
    };
    for (offset, &b) in slice.iter().enumerate() {
        let SymByte::GprByte {
            vreg: cand,
            byte_index,
        } = b
        else {
            return None;
        };
        if cand != vreg || byte_index as usize != offset {
            return None;
        }
    }
    Some(vreg)
}

#[cfg(test)]
mod tests;
