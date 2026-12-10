use super::*;

const MAX_VEC256_PARAMS_PER_BLOCK: usize = 8;

/// The scalar type of every `VECTOR256` register this pass creates. A promoted
/// register holds 32 raw bytes of lanes, so it carries an unsigned 256-bit type:
/// Stage 07 reads the width from this type when it spills the register, and a
/// 256-bit width selects a 32-byte `PackedStore256`/`PackedLoad256` spill slot.
pub(super) fn packed_vec256_scalar_type() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 256).expect("u256 integer type"))
}

pub(super) fn is_vec256_instruction(kind: &SelectedInstructionKind) -> bool {
    matches!(
        kind,
        SelectedInstructionKind::PackedLoad256 { .. }
            | SelectedInstructionKind::PackedStore256 { .. }
            | SelectedInstructionKind::PackedCopy256Reg
            | SelectedInstructionKind::PackedSplatF32x8Reg
            | SelectedInstructionKind::PackedAddF32x8Reg
            | SelectedInstructionKind::PackedSubF32x8Reg
            | SelectedInstructionKind::PackedMulF32x8Reg
            | SelectedInstructionKind::PackedFmaF32x8Reg
            | SelectedInstructionKind::PackedHsumF32x8ToF32Reg
            | SelectedInstructionKind::PackedAddI16x16Reg
            | SelectedInstructionKind::PackedSubI16x16Reg
            | SelectedInstructionKind::PackedMaddI16x16ToI32x8Reg
            | SelectedInstructionKind::PackedAddI32x8Reg
            | SelectedInstructionKind::PackedSubI32x8Reg
            | SelectedInstructionKind::PackedMulI32x8Reg
            | SelectedInstructionKind::PackedPackI32x8ToI16x16Reg
            | SelectedInstructionKind::PackedNarrowI16x16ToU8x32Reg
            | SelectedInstructionKind::PackedSraI16x16Reg { .. }
            | SelectedInstructionKind::PackedSraI32x8Reg { .. }
            | SelectedInstructionKind::PackedWidenU8x16ToI16x16Reg
            | SelectedInstructionKind::PackedWidenI16x8ToI32x8Reg
            | SelectedInstructionKind::PackedAddU8x32Reg
            | SelectedInstructionKind::PackedSubU8x32Reg
            | SelectedInstructionKind::PackedXorU8x32Reg
            | SelectedInstructionKind::PackedAndU8x32Reg
            | SelectedInstructionKind::PackedOrU8x32Reg
            | SelectedInstructionKind::PackedMinU8x32Reg
            | SelectedInstructionKind::PackedMaxU8x32Reg
            | SelectedInstructionKind::PackedEqualU8x32Reg
            | SelectedInstructionKind::PackedUnpackLowWordsI16x16Reg
            | SelectedInstructionKind::PackedUnpackHighWordsI16x16Reg
            | SelectedInstructionKind::PackedPackInLanesI32x8ToI16x16Reg
            | SelectedInstructionKind::PackedUnpackLowDoublewordsI16x16Reg
            | SelectedInstructionKind::PackedUnpackHighDoublewordsI16x16Reg
            | SelectedInstructionKind::PackedUnpackLowQuadwordsI16x16Reg
            | SelectedInstructionKind::PackedUnpackHighQuadwordsI16x16Reg
            | SelectedInstructionKind::PackedNarrowPairInLanesI16x16ToU8x32Reg
            | SelectedInstructionKind::PackedBroadcastLoad64To256 { .. }
            | SelectedInstructionKind::PackedBroadcastLoad128To256 { .. }
            | SelectedInstructionKind::PackedBlendHalvesI256Reg
            | SelectedInstructionKind::PackedWidenLowInLanesU8x32Reg
            | SelectedInstructionKind::PackedWidenHighInLanesU8x32Reg
            | SelectedInstructionKind::PackedExtractLow128Of256Reg
            | SelectedInstructionKind::PackedExtractHigh128Of256Reg
    )
}

#[derive(Clone, Copy)]
struct Vec256Keys<'a> {
    load_256_key: RegisterConstraintKey,
    load_256_row: &'a RegisterInstructionConstraint,
    store_256_key: RegisterConstraintKey,
    store_256_row: &'a RegisterInstructionConstraint,
    copy_256_key: RegisterConstraintKey,
    copy_256_row: &'a RegisterInstructionConstraint,
    frame_address_key: RegisterConstraintKey,
    frame_address_row: &'a RegisterInstructionConstraint,
    vec256_class: RegisterClassId,
    gpr64_class: RegisterClassId,
}

impl<'a> Vec256Keys<'a> {
    fn resolve(
        environment: &'a ValidatedTargetRegisterEnvironment,
        keys: &SelectedConstraintKeys,
    ) -> Option<Self> {
        let load_256_key = keys.packed_load_256?;
        let store_256_key = keys.packed_store_256?;
        let copy_256_key = keys.packed_copy_256_reg?;
        let _ = keys.packed_splat_f32x8_reg?;
        let _ = keys.packed_add_f32x8_reg?;
        let _ = keys.packed_sub_f32x8_reg?;
        let _ = keys.packed_mul_f32x8_reg?;
        let _ = keys.packed_fma_f32x8_reg?;
        let _ = keys.packed_hsum_f32x8_to_f32_reg?;
        let frame_address_key = keys.frame_address?;

        let load_256_row = environment.constraint(load_256_key)?;
        let store_256_row = environment.constraint(store_256_key)?;
        let copy_256_row = environment.constraint(copy_256_key)?;
        let frame_address_row = environment.constraint(frame_address_key)?;
        environment.constraint(keys.packed_splat_f32x8_reg?)?;
        environment.constraint(keys.packed_add_f32x8_reg?)?;
        environment.constraint(keys.packed_sub_f32x8_reg?)?;
        environment.constraint(keys.packed_mul_f32x8_reg?)?;
        environment.constraint(keys.packed_fma_f32x8_reg?)?;
        environment.constraint(keys.packed_hsum_f32x8_to_f32_reg?)?;

        let vec256_class = load_256_row.operands.get(1)?.class;
        let gpr64_class = frame_address_row.operands.first()?.class;

        Some(Self {
            load_256_key,
            load_256_row,
            store_256_key,
            store_256_row,
            copy_256_key,
            copy_256_row,
            frame_address_key,
            frame_address_row,
            vec256_class,
            gpr64_class,
        })
    }
}

struct Vec256SlotAnalysis {
    non_escaping_slots: HashSet<LocalStorageSlotId>,
    ptr_to_slot_global: HashMap<VirtualRegisterId, (usize, LocalStorageSlotId, u32)>,
    structural_edge_read_slots: HashMap<usize, HashSet<LocalStorageSlotId>>,
    structural_edge_written_slots: HashMap<usize, HashSet<LocalStorageSlotId>>,
}

/// Analyze local slots that can safely be promoted to `VECTOR256` registers.
/// Unlike the 128-bit slot analysis, this also admits `StructuralBlockParameter`
/// and `EdgeSnapshot` slots so loop-carried `[f32; 8]` state parameters and
/// edge-transfer copies stay in `ymm` registers across loop backedges.
fn analyze_vec256_slots(
    function: &SelectedFunction,
    slot_sizes: &HashMap<LocalStorageSlotId, usize>,
    multi_def_vregs: &HashSet<VirtualRegisterId>,
) -> Vec256SlotAnalysis {
    let mut touched_slots: HashSet<LocalStorageSlotId> = HashSet::new();
    let mut escaped: HashSet<LocalStorageSlotId> = HashSet::new();
    let mut structural_edge_read_slots: HashMap<usize, HashSet<LocalStorageSlotId>> =
        HashMap::new();
    let mut structural_edge_written_slots: HashMap<usize, HashSet<LocalStorageSlotId>> =
        HashMap::new();
    let block_id_to_idx: HashMap<SelectedBlockId, usize> = function
        .blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (b.id, i))
        .collect();

    for (slot, &size) in slot_sizes {
        let candidate = matches!(
            slot,
            LocalStorageSlotId::Structural { .. }
                | LocalStorageSlotId::Inlined { .. }
                | LocalStorageSlotId::StructuralBlockParameter { .. }
                | LocalStorageSlotId::EdgeSnapshot { .. }
        );
        if !candidate || !(32..=MAX_TRACKED_SLOT_BYTES).contains(&size) {
            escaped.insert(*slot);
        }
    }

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

    for (block_idx, block) in function.blocks.iter().enumerate() {
        for inst in &block.instructions {
            match inst.kind.slot_ref() {
                Some(selected_instructions::InstructionSlotRef::Frame(
                    selected_instructions::FrameSlotAccess {
                        slot: FrameStorageSlotId::Local(s),
                        byte_offset,
                        access: selected_instructions::FrameSlotAccessKind::Address,
                    },
                )) => {
                    touched_slots.insert(s);
                    let size = slot_sizes.get(&s).copied().unwrap_or(0);
                    if (byte_offset as usize) > size
                        || inst.operands.len() != 1
                        || multi_def_vregs.contains(&inst.operands[0].virtual_register)
                    {
                        escaped.insert(s);
                    }
                }
                Some(selected_instructions::InstructionSlotRef::Frame(
                    selected_instructions::FrameSlotAccess {
                        slot: FrameStorageSlotId::Local(s),
                        byte_offset,
                        access:
                            selected_instructions::FrameSlotAccessKind::Load { byte_width }
                            | selected_instructions::FrameSlotAccessKind::Store { byte_width },
                    },
                )) => {
                    touched_slots.insert(s);
                    let size = slot_sizes.get(&s).copied().unwrap_or(0);
                    if (byte_offset as usize).saturating_add(usize::from(byte_width)) > size {
                        escaped.insert(s);
                    }
                }
                Some(selected_instructions::InstructionSlotRef::DedicatedLocal {
                    slot, ..
                }) => {
                    escaped.insert(slot);
                }
                Some(selected_instructions::InstructionSlotRef::Frame(_)) | None => {}
            }
        }
        let term = terminator_instruction(&block.terminator);
        if let Some(s) = term.kind.local_slot() {
            escaped.insert(s);
        }
        for succ in terminator_successors(&block.terminator) {
            if matches!(succ.role, SelectedSuccessorRole::EdgeTransferContinuation) {
                // EdgeTransfer blocks have already materialized their structural_bindings
                // as explicit Load/Store instructions in the block body.
                continue;
            }
            let target_idx = block_id_to_idx.get(&succ.block).copied();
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
                        structural_edge_read_slots
                            .entry(block_idx)
                            .or_default()
                            .insert(s);
                        if let Some(t) = target_idx {
                            structural_edge_written_slots
                                .entry(t)
                                .or_default()
                                .insert(destination);
                        } else {
                            escaped.insert(destination);
                        }
                    }
                    selected_instructions::SelectedStructuralTransport::WholeValue {
                        destination,
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::Address {
                        destination,
                        ..
                    }
                    | selected_instructions::SelectedStructuralTransport::ScalarReference {
                        destination,
                        ..
                    } => {
                        if let Some(t) = target_idx {
                            structural_edge_written_slots
                                .entry(t)
                                .or_default()
                                .insert(destination);
                        } else {
                            escaped.insert(destination);
                        }
                    }
                    selected_instructions::SelectedStructuralTransport::Unused => {}
                }
            }
        }
    }

    let mut ptr_to_slot_global: HashMap<VirtualRegisterId, (usize, LocalStorageSlotId, u32)> =
        HashMap::new();
    for (block_idx, block) in function.blocks.iter().enumerate() {
        for inst in &block.instructions {
            if let SelectedInstructionKind::FrameAddress {
                slot: FrameStorageSlotId::Local(s),
                byte_offset,
            } = &inst.kind
                && !escaped.contains(s)
                && inst.operands.len() == 1
                && !multi_def_vregs.contains(&inst.operands[0].virtual_register)
            {
                ptr_to_slot_global.insert(
                    inst.operands[0].virtual_register,
                    (block_idx, *s, *byte_offset),
                );
            }
        }
    }
    for _ in 0..8 {
        let prev = ptr_to_slot_global.len();
        for (block_idx, block) in function.blocks.iter().enumerate() {
            for inst in &block.instructions {
                #[allow(clippy::wildcard_enum_match_arm)]
                // Pointer-propagation recognizes only CopyI64 and AddressOffset; other ops do not propagate pointers.
                match &inst.kind {
                    SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if let Some(&(_, s, off)) = ptr_to_slot_global.get(&src) {
                            if !multi_def_vregs.contains(&dst) {
                                ptr_to_slot_global.entry(dst).or_insert((block_idx, s, off));
                            } else {
                                escaped.insert(s);
                            }
                        }
                    }
                    SelectedInstructionKind::AddressOffset { byte_offset }
                        if inst.operands.len() == 2 =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if let Some(&(_, s, off)) = ptr_to_slot_global.get(&src) {
                            let size = slot_sizes.get(&s).copied().unwrap_or(0);
                            if !multi_def_vregs.contains(&dst)
                                && let Some(sum) = off.checked_add(*byte_offset)
                                && (sum as usize) <= size
                            {
                                ptr_to_slot_global.entry(dst).or_insert((block_idx, s, sum));
                            } else {
                                escaped.insert(s);
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        if ptr_to_slot_global.len() == prev {
            break;
        }
    }

    for block in &function.blocks {
        for inst in &block.instructions {
            for (op_pos, op) in inst.operands.iter().enumerate() {
                if matches!(op.access, RegisterOperandAccess::Def) {
                    continue;
                }
                let Some(&(_, s, off)) = ptr_to_slot_global.get(&op.virtual_register) else {
                    continue;
                };
                let size = slot_sizes.get(&s).copied().unwrap_or(0);
                #[allow(clippy::wildcard_enum_match_arm)]
                // Escape check delegates to exhaustive pointer_access/packed_op_spec and fails closed (`false`) on unknown uses.
                let ok = match &inst.kind {
                    SelectedInstructionKind::CopyI64
                    | SelectedInstructionKind::AddressOffset { .. } => op_pos == 0,
                    _ => {
                        if let Some((_, byte_offset, width)) = pointer_access(&inst.kind) {
                            op_pos == 0 && (off as usize) + (byte_offset as usize) + width <= size
                        } else if let Some(spec) = packed_op_spec(&inst.kind) {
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
            let is_et_cont = matches!(succ.role, SelectedSuccessorRole::EdgeTransferContinuation);
            successor_registers(succ, |role, register| {
                let escapes = match role {
                    EdgeRegister::Argument => true,
                    EdgeRegister::Structural => !is_et_cont,
                    EdgeRegister::Parameter | EdgeRegister::Case | EdgeRegister::CaseParameter => {
                        false
                    }
                };
                if escapes && let Some(&(_, s, _)) = ptr_to_slot_global.get(&register) {
                    escaped.insert(s);
                }
            });
        }
    }

    let non_escaping_slots: HashSet<LocalStorageSlotId> = touched_slots
        .into_iter()
        .filter(|slot| !escaped.contains(slot))
        .collect();
    ptr_to_slot_global.retain(|_, (_, s, _)| non_escaping_slots.contains(s));

    Vec256SlotAnalysis {
        non_escaping_slots,
        ptr_to_slot_global,
        structural_edge_read_slots,
        structural_edge_written_slots,
    }
}

fn overlap_mask_32(c_off: u32, off: u32, len: u32) -> u32 {
    let c_end = c_off.saturating_add(32);
    let end = off.saturating_add(len);
    let lo = c_off.max(off);
    let hi = c_end.min(end);
    if lo >= hi {
        return 0;
    }
    let mut mask = 0u32;
    for b in lo..hi {
        mask |= 1u32 << (b - c_off);
    }
    mask
}

fn compute_vec256_chunk_liveness(
    function: &SelectedFunction,
    slot_sizes: &HashMap<LocalStorageSlotId, usize>,
    analysis: &Vec256SlotAnalysis,
    cfg: &CfgInfo,
) -> (Vec<(LocalStorageSlotId, u32)>, Vec<Vec<bool>>) {
    let mut touched: BTreeSet<(LocalStorageSlotId, u32)> = BTreeSet::new();
    for block in &function.blocks {
        for inst in &block.instructions {
            #[allow(clippy::wildcard_enum_match_arm)]
            // Targeted 256-bit load/store collector; other ops do not seed 256-bit chunks.
            let byte_offset = match inst.kind {
                SelectedInstructionKind::PackedLoad256 { byte_offset }
                | SelectedInstructionKind::PackedStore256 { byte_offset } => byte_offset,
                _ => continue,
            };
            let Some(op0) = inst.operands.first() else {
                continue;
            };
            let Some(&(_, slot, base_off)) = analysis.ptr_to_slot_global.get(&op0.virtual_register)
            else {
                continue;
            };
            let Some(total_off) = base_off.checked_add(byte_offset) else {
                continue;
            };
            let size = slot_sizes.get(&slot).copied().unwrap_or(0);
            if (total_off as usize) + 32 <= size {
                touched.insert((slot, total_off));
            }
        }
    }
    let chunks: Vec<(LocalStorageSlotId, u32)> = touched.into_iter().collect();
    let m = chunks.len();
    let n = function.blocks.len();
    if m == 0 || n == 0 {
        return (chunks, vec![Vec::new(); n]);
    }
    let mut slot_chunk_indices: HashMap<LocalStorageSlotId, Vec<usize>> = HashMap::new();
    for (ci, &(slot, _)) in chunks.iter().enumerate() {
        slot_chunk_indices.entry(slot).or_default().push(ci);
    }

    let mut chunk_use = vec![vec![false; m]; n];
    let mut chunk_kill = vec![vec![false; m]; n];

    for (b_idx, block) in function.blocks.iter().enumerate() {
        let mut written_mask = vec![0u32; m];
        for inst in &block.instructions {
            if let Some((FrameStorageSlotId::Local(s), writes, byte_offset, width)) =
                direct_frame_access(&inst.kind)
            {
                if let Some(indices) = slot_chunk_indices.get(&s) {
                    for &ci in indices {
                        let mask = overlap_mask_32(chunks[ci].1, byte_offset, width as u32);
                        if mask != 0 {
                            if writes {
                                written_mask[ci] |= mask;
                                if written_mask[ci] == u32::MAX {
                                    chunk_kill[b_idx][ci] = true;
                                }
                            } else if (mask & !written_mask[ci]) != 0 {
                                chunk_use[b_idx][ci] = true;
                            }
                        }
                    }
                }
                continue;
            }
            if let Some((writes, byte_offset, width)) = pointer_access(&inst.kind) {
                if let Some(op0) = inst.operands.first()
                    && let Some(&(_, s, off)) =
                        analysis.ptr_to_slot_global.get(&op0.virtual_register)
                    && let Some(indices) = slot_chunk_indices.get(&s)
                {
                    let total_off = off.saturating_add(byte_offset);
                    for &ci in indices {
                        let mask = overlap_mask_32(chunks[ci].1, total_off, width as u32);
                        if mask != 0 {
                            if writes {
                                written_mask[ci] |= mask;
                                if written_mask[ci] == u32::MAX {
                                    chunk_kill[b_idx][ci] = true;
                                }
                            } else if (mask & !written_mask[ci]) != 0 {
                                chunk_use[b_idx][ci] = true;
                            }
                        }
                    }
                }
                continue;
            }
            if !matches!(
                inst.kind,
                SelectedInstructionKind::CopyI64
                    | SelectedInstructionKind::AddressOffset { .. }
                    | SelectedInstructionKind::FrameAddress { .. }
            ) {
                for op in &inst.operands {
                    if !matches!(op.access, RegisterOperandAccess::Def)
                        && let Some(&(_, s, _)) =
                            analysis.ptr_to_slot_global.get(&op.virtual_register)
                        && let Some(indices) = slot_chunk_indices.get(&s)
                    {
                        for &ci in indices {
                            if written_mask[ci] != u32::MAX {
                                chunk_use[b_idx][ci] = true;
                            }
                        }
                    }
                }
            }
        }
    }

    let mut live_in = vec![vec![false; m]; n];
    loop {
        let mut changed = false;
        for &b_idx in cfg.rpo.iter().rev() {
            let mut out = vec![false; m];
            for &(_, succ) in &cfg.succs[b_idx] {
                for ci in 0..m {
                    out[ci] |= live_in[succ][ci];
                }
            }
            if let Some(read_slots) = analysis.structural_edge_read_slots.get(&b_idx) {
                for s in read_slots {
                    if let Some(indices) = slot_chunk_indices.get(s) {
                        for &ci in indices {
                            out[ci] = true;
                        }
                    }
                }
            }
            for ci in 0..m {
                let next_in = chunk_use[b_idx][ci] || (out[ci] && !chunk_kill[b_idx][ci]);
                if next_in != live_in[b_idx][ci] {
                    live_in[b_idx][ci] = next_in;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    (chunks, live_in)
}

#[derive(Clone)]
struct Vec256BlockParam {
    slot: LocalStorageSlotId,
    offset: u32,
    param_vreg: VirtualRegisterId,
    param_source_value: ValueId,
    parameter_index: usize,
}

#[derive(Clone)]
struct SavedVec256State {
    slot_vec256: HashMap<(LocalStorageSlotId, u32), VirtualRegisterId>,
    slot_qwords: HashMap<(LocalStorageSlotId, u32), [Option<VirtualRegisterId>; 4]>,
    gpr_qword: HashMap<VirtualRegisterId, (VirtualRegisterId, u8)>,
    pending_flush: HashSet<(LocalStorageSlotId, u32)>,
    ptr_origin: HashMap<VirtualRegisterId, (LocalStorageSlotId, u32)>,
}

fn has_fixed_or_tied(inst: &SelectedInstruction) -> bool {
    inst.operands
        .iter()
        .any(|o| o.fixed_view.is_some() || o.tied_to.is_some())
}

fn alloc_scratch_vreg(
    next_vreg_id: &mut u32,
    added_vregs: &mut Vec<VirtualRegister>,
    scalar_type: ScalarType,
    class: RegisterClassId,
    inst_id: SelectedInstructionId,
    operand: u16,
) -> VirtualRegisterId {
    let id = VirtualRegisterId(*next_vreg_id);
    *next_vreg_id = next_vreg_id.saturating_add(1);
    added_vregs.push(VirtualRegister {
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

fn gpr_u64_scalar_type() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 integer type"))
}

fn build_inst(
    id: SelectedInstructionId,
    kind: SelectedInstructionKind,
    key: RegisterConstraintKey,
    row: &RegisterInstructionConstraint,
    vregs: &[VirtualRegisterId],
    provenance: SelectedInstructionProvenance,
) -> SelectedInstruction {
    SelectedInstruction {
        id,
        kind,
        constraint: key,
        operands: make_operands(row, vregs),
        implicit_uses: row.implicit_uses.clone(),
        implicit_defs: row.implicit_defs.clone(),
        clobbers: row.clobbers.clone(),
        provenance,
    }
}

/// Promote 256-bit `VECTOR256` (`f32x8`) local slots and loop-carried `[f32; 8]`
/// parameters to `ymm` registers and `BlockParameter`s, forwarding values through
/// `PackedStore256`/`PackedLoad256` and 4x8-byte `Load64`/`Store` copy chains.
///
/// Returns the set of non-escaping 256-bit local slots (including
/// `StructuralBlockParameter` and `EdgeSnapshot` slots) so the subsequent
/// `dce_and_copy_prop` pass can eliminate dead local stores into them.
#[allow(clippy::too_many_arguments)]
pub(super) fn promote_vec256(
    function: &mut SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    keys: &SelectedConstraintKeys,
    slot_sizes: &HashMap<LocalStorageSlotId, usize>,
    multi_def_vregs: &HashSet<VirtualRegisterId>,
    next_inst_id: &mut u32,
    next_vreg_id: &mut u32,
    next_value_id: &mut u64,
    mem_delete: &mut HashSet<SelectedInstructionId>,
) -> Result<
    (
        HashSet<LocalStorageSlotId>,
        HashMap<usize, HashSet<LocalStorageSlotId>>,
    ),
    StructuralRewriteError,
> {
    let Some(vk) = Vec256Keys::resolve(environment, keys) else {
        return Ok((HashSet::new(), HashMap::new()));
    };
    let has_vec256 = function.blocks.iter().any(|b| {
        b.instructions
            .iter()
            .any(|i| is_vec256_instruction(&i.kind))
    });
    if !has_vec256 || function.blocks.is_empty() {
        return Ok((HashSet::new(), HashMap::new()));
    }

    let analysis = analyze_vec256_slots(function, slot_sizes, multi_def_vregs);
    let cfg = analyze_cfg(function);
    let n = function.blocks.len();
    let entry_idx = function.block_index(function.entry_block).unwrap_or(0);

    // Any reachable non-entry block with a single incoming edge (even from a
    // ConditionalBranch) is strictly dominated by its unique predecessor and can
    // inherit its symbolic VECTOR256 state directly without BlockParameters.
    let mut inherits_from_pred: Vec<Option<usize>> = vec![None; n];
    for p in 0..n {
        if !cfg.reachable[p] {
            continue;
        }
        let succs = terminator_successors(&function.blocks[p].terminator);
        for &(edge_ord, s) in &cfg.succs[p] {
            let Some(edge) = succs.get(edge_ord) else {
                continue;
            };
            let structural_ok = edge.structural_case.is_none()
                && (matches!(edge.role, SelectedSuccessorRole::EdgeTransferContinuation)
                    || edge.structural_bindings.iter().all(|sb| {
                        matches!(
                            sb.transport,
                            selected_instructions::SelectedStructuralTransport::Unused
                        )
                    }));
            if cfg.reachable[s]
                && s != entry_idx
                && s != p
                && cfg.incoming_edges[s].len() == 1
                && structural_ok
            {
                inherits_from_pred[s] = Some(p);
            }
        }
    }

    let (chunks, chunk_live_in) =
        compute_vec256_chunk_liveness(function, slot_sizes, &analysis, &cfg);

    let mut added_vregs: Vec<VirtualRegister> = Vec::new();
    let mut block_vec256_params: Vec<Vec<Vec256BlockParam>> = vec![Vec::new(); n];

    if !chunks.is_empty() {
        for b in 0..n {
            if !cfg.reachable[b]
                || b == entry_idx
                || inherits_from_pred[b].is_some()
                || cfg.incoming_edges[b].is_empty()
                || cfg.in_call_cycle[b]
            {
                continue;
            }
            if !matches!(function.blocks[b].origin, SelectedBlockOrigin::Source(_)) {
                continue;
            }
            let source_block = function.blocks[b].source_block();
            let mut base_len: Option<usize> = None;
            let mut edges_ok = true;
            for &(p, edge_ord) in &cfg.incoming_edges[b] {
                let succs = terminator_successors(&function.blocks[p].terminator);
                let Some(edge) = succs.get(edge_ord) else {
                    edges_ok = false;
                    break;
                };
                let structural_ok = edge.structural_case.is_none()
                    && (matches!(edge.role, SelectedSuccessorRole::EdgeTransferContinuation)
                        || edge.structural_bindings.iter().all(|sb| {
                            matches!(
                                sb.transport,
                                selected_instructions::SelectedStructuralTransport::Unused
                            )
                        }));
                if !cfg.reachable[p]
                    || edge.psi_edge.is_none()
                    || matches!(edge.role, SelectedSuccessorRole::CaseDispatchContinuation)
                    || !structural_ok
                {
                    edges_ok = false;
                    break;
                }
                if let Some(prev_len) = base_len {
                    if prev_len != edge.bindings.len() {
                        edges_ok = false;
                        break;
                    }
                } else {
                    base_len = Some(edge.bindings.len());
                }
            }
            let Some(base_len) = base_len.filter(|_| edges_ok) else {
                continue;
            };
            let existing_params_ok = function.virtual_registers.iter().all(|r| {
                !matches!(
                    r.origin,
                    VirtualRegisterOrigin::BlockParameter {
                        block,
                        parameter_index,
                        ..
                    } if block == function.blocks[b].id && parameter_index >= base_len
                )
            });
            if !existing_params_ok {
                continue;
            }

            let written_on_entry = analysis.structural_edge_written_slots.get(&b);
            let mut param_idx = base_len;
            for (ci, &(slot, offset)) in chunks.iter().enumerate() {
                if block_vec256_params[b].len() >= MAX_VEC256_PARAMS_PER_BLOCK {
                    break;
                }
                if !chunk_live_in[b][ci] || written_on_entry.is_some_and(|set| set.contains(&slot))
                {
                    continue;
                }
                let param_vreg = VirtualRegisterId(*next_vreg_id);
                *next_vreg_id = next_vreg_id.saturating_add(1);
                let param_source_value = alloc_value_id(next_value_id);
                let position =
                    u32::try_from(param_idx).map_err(|_| StructuralRewriteError::custody())?;
                added_vregs.push(VirtualRegister {
                    id: param_vreg,
                    scalar_type: packed_vec256_scalar_type(),
                    class: vk.vec256_class,
                    origin: VirtualRegisterOrigin::BlockParameter {
                        source_value: param_source_value,
                        block: function.blocks[b].id,
                        parameter_index: param_idx,
                    },
                    definition_site: Some(ValueDefinitionSite::BlockParameter {
                        block: source_block,
                        position,
                    }),
                    entry_fixed_view: None,
                });
                block_vec256_params[b].push(Vec256BlockParam {
                    slot,
                    offset,
                    param_vreg,
                    param_source_value,
                    parameter_index: param_idx,
                });
                param_idx += 1;
            }
        }
    }

    let mut slot_chunk_lookup: HashMap<(LocalStorageSlotId, u32), usize> = HashMap::new();
    for (ci, &chunk) in chunks.iter().enumerate() {
        slot_chunk_lookup.insert(chunk, ci);
    }

    let mut forwarded_state: HashMap<usize, SavedVec256State> = HashMap::new();

    for &block_idx in &cfg.rpo {
        let mut slot_vec256: HashMap<(LocalStorageSlotId, u32), VirtualRegisterId> = HashMap::new();
        let mut slot_qwords: HashMap<(LocalStorageSlotId, u32), [Option<VirtualRegisterId>; 4]> =
            HashMap::new();
        let mut gpr_qword: HashMap<VirtualRegisterId, (VirtualRegisterId, u8)> = HashMap::new();
        let mut pending_flush: HashSet<(LocalStorageSlotId, u32)> = HashSet::new();
        let mut ext_vec256: HashMap<(VirtualRegisterId, u32), VirtualRegisterId> = HashMap::new();
        let mut ptr_origin: HashMap<VirtualRegisterId, (LocalStorageSlotId, u32)> = HashMap::new();
        let mut local_addr: HashMap<(LocalStorageSlotId, u32), VirtualRegisterId> = HashMap::new();

        if let Some(saved) = forwarded_state.remove(&block_idx) {
            slot_vec256 = saved.slot_vec256;
            slot_qwords = saved.slot_qwords;
            gpr_qword = saved.gpr_qword;
            pending_flush = saved.pending_flush;
            ptr_origin = saved.ptr_origin;
        } else {
            for (&vreg, &(def_b, slot, offset)) in &analysis.ptr_to_slot_global {
                if def_b != block_idx && cfg.dom[block_idx][def_b] {
                    ptr_origin.insert(vreg, (slot, offset));
                }
            }
            for vp in &block_vec256_params[block_idx] {
                slot_vec256.insert((vp.slot, vp.offset), vp.param_vreg);
                pending_flush.insert((vp.slot, vp.offset));
            }
        }

        let mut out: Vec<SelectedInstruction> =
            Vec::with_capacity(function.blocks[block_idx].instructions.len());

        let emit_local_addr =
            |slot: LocalStorageSlotId,
             offset: u32,
             out: &mut Vec<SelectedInstruction>,
             local_addr: &mut HashMap<(LocalStorageSlotId, u32), VirtualRegisterId>,
             next_inst_id: &mut u32,
             next_vreg_id: &mut u32,
             added_vregs: &mut Vec<VirtualRegister>|
             -> VirtualRegisterId {
                if let Some(&addr) = local_addr.get(&(slot, offset)) {
                    return addr;
                }
                let id = SelectedInstructionId(*next_inst_id);
                *next_inst_id = next_inst_id.saturating_add(1);
                let vreg = alloc_scratch_vreg(
                    next_vreg_id,
                    added_vregs,
                    gpr_u64_scalar_type(),
                    vk.gpr64_class,
                    id,
                    0,
                );
                out.push(build_inst(
                    id,
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset: offset,
                    },
                    vk.frame_address_key,
                    vk.frame_address_row,
                    &[vreg],
                    SelectedInstructionProvenance::default(),
                ));
                local_addr.insert((slot, offset), vreg);
                vreg
            };

        let flush_chunk =
            |slot: LocalStorageSlotId,
             off: u32,
             out: &mut Vec<SelectedInstruction>,
             slot_vec256: &HashMap<(LocalStorageSlotId, u32), VirtualRegisterId>,
             pending_flush: &mut HashSet<(LocalStorageSlotId, u32)>,
             local_addr: &mut HashMap<(LocalStorageSlotId, u32), VirtualRegisterId>,
             next_inst_id: &mut u32,
             next_vreg_id: &mut u32,
             added_vregs: &mut Vec<VirtualRegister>| {
                if !pending_flush.remove(&(slot, off)) {
                    return;
                }
                let Some(&ymm) = slot_vec256.get(&(slot, off)) else {
                    return;
                };
                let addr = emit_local_addr(
                    slot,
                    off,
                    out,
                    local_addr,
                    next_inst_id,
                    next_vreg_id,
                    added_vregs,
                );
                let store_id = SelectedInstructionId(*next_inst_id);
                *next_inst_id = next_inst_id.saturating_add(1);
                out.push(build_inst(
                    store_id,
                    SelectedInstructionKind::PackedStore256 { byte_offset: 0 },
                    vk.store_256_key,
                    vk.store_256_row,
                    &[addr, ymm],
                    SelectedInstructionProvenance::default(),
                ));
            };

        let flush_overlapping =
            |slot: LocalStorageSlotId,
             start: u32,
             len: u32,
             out: &mut Vec<SelectedInstruction>,
             slot_vec256: &HashMap<(LocalStorageSlotId, u32), VirtualRegisterId>,
             pending_flush: &mut HashSet<(LocalStorageSlotId, u32)>,
             local_addr: &mut HashMap<(LocalStorageSlotId, u32), VirtualRegisterId>,
             next_inst_id: &mut u32,
             next_vreg_id: &mut u32,
             added_vregs: &mut Vec<VirtualRegister>| {
                let end = start.saturating_add(len);
                let mut to_flush: Vec<u32> = pending_flush
                    .iter()
                    .filter_map(|&(s, off)| {
                        (s == slot && off < end && start < off.saturating_add(32)).then_some(off)
                    })
                    .collect();
                to_flush.sort_unstable();
                for off in to_flush {
                    flush_chunk(
                        slot,
                        off,
                        out,
                        slot_vec256,
                        pending_flush,
                        local_addr,
                        next_inst_id,
                        next_vreg_id,
                        added_vregs,
                    );
                }
            };

        let invalidate_overlapping =
            |slot: LocalStorageSlotId,
             start: u32,
             len: u32,
             slot_vec256: &mut HashMap<(LocalStorageSlotId, u32), VirtualRegisterId>,
             slot_qwords: &mut HashMap<
                (LocalStorageSlotId, u32),
                [Option<VirtualRegisterId>; 4],
            >,
             pending_flush: &mut HashSet<(LocalStorageSlotId, u32)>| {
                let end = start.saturating_add(len);
                slot_vec256.retain(|&(s, off), _| {
                    !(s == slot && off < end && start < off.saturating_add(32))
                });
                slot_qwords.retain(|&(s, off), _| {
                    !(s == slot && off < end && start < off.saturating_add(32))
                });
                pending_flush.retain(|&(s, off)| {
                    !(s == slot && off < end && start < off.saturating_add(32))
                });
            };

        for mut inst in std::mem::take(&mut function.blocks[block_idx].instructions) {
            if !has_fixed_or_tied(&inst) {
                #[allow(clippy::wildcard_enum_match_arm)]
                // Specialized vec256 fast-paths; unmatched instructions fall through to general direct_frame_access/pointer_access/effect fallback below.
                match inst.kind {
                    SelectedInstructionKind::FrameAddress {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset,
                    } if inst.operands.len() == 1 => {
                        let dst = inst.operands[0].virtual_register;
                        gpr_qword.remove(&dst);
                        if analysis.non_escaping_slots.contains(&slot)
                            && !multi_def_vregs.contains(&dst)
                        {
                            ptr_origin.insert(dst, (slot, byte_offset));
                            local_addr.entry((slot, byte_offset)).or_insert(dst);
                        }
                        out.push(inst);
                        continue;
                    }
                    SelectedInstructionKind::CopyI64 if inst.operands.len() == 2 => {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        gpr_qword.remove(&dst);
                        if !multi_def_vregs.contains(&dst) {
                            if let Some(&orig) = ptr_origin.get(&src) {
                                ptr_origin.insert(dst, orig);
                            }
                            if let Some(&qw) = gpr_qword.get(&src) {
                                gpr_qword.insert(dst, qw);
                            }
                        }
                        out.push(inst);
                        continue;
                    }
                    SelectedInstructionKind::AddressOffset { byte_offset }
                        if inst.operands.len() == 2 =>
                    {
                        let src = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        gpr_qword.remove(&dst);
                        if !multi_def_vregs.contains(&dst)
                            && let Some(&(slot, base_off)) = ptr_origin.get(&src)
                            && let Some(sum) = base_off.checked_add(byte_offset)
                        {
                            ptr_origin.insert(dst, (slot, sum));
                        }
                        out.push(inst);
                        continue;
                    }
                    SelectedInstructionKind::PackedLoad256 { byte_offset }
                        if inst.operands.len() == 2 =>
                    {
                        let ptr = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        if let Some(&(slot, base_off)) = ptr_origin.get(&ptr)
                            && let Some(total_off) = base_off.checked_add(byte_offset)
                        {
                            if let Some(&cached) = slot_vec256.get(&(slot, total_off)) {
                                inst.kind = SelectedInstructionKind::PackedCopy256Reg;
                                inst.constraint = vk.copy_256_key;
                                inst.operands = make_operands(vk.copy_256_row, &[cached, dst]);
                                inst.implicit_uses = vk.copy_256_row.implicit_uses.clone();
                                inst.implicit_defs = vk.copy_256_row.implicit_defs.clone();
                                inst.clobbers = vk.copy_256_row.clobbers.clone();
                                mem_delete.insert(inst.id);
                                out.push(inst);
                                continue;
                            }
                            flush_overlapping(
                                slot,
                                total_off,
                                32,
                                &mut out,
                                &slot_vec256,
                                &mut pending_flush,
                                &mut local_addr,
                                next_inst_id,
                                next_vreg_id,
                                &mut added_vregs,
                            );
                            if !multi_def_vregs.contains(&dst) {
                                slot_vec256.insert((slot, total_off), dst);
                            }
                            out.push(inst);
                            continue;
                        }
                        if !multi_def_vregs.contains(&ptr) {
                            if let Some(&cached) = ext_vec256.get(&(ptr, byte_offset)) {
                                inst.kind = SelectedInstructionKind::PackedCopy256Reg;
                                inst.constraint = vk.copy_256_key;
                                inst.operands = make_operands(vk.copy_256_row, &[cached, dst]);
                                inst.implicit_uses = vk.copy_256_row.implicit_uses.clone();
                                inst.implicit_defs = vk.copy_256_row.implicit_defs.clone();
                                inst.clobbers = vk.copy_256_row.clobbers.clone();
                                mem_delete.insert(inst.id);
                                out.push(inst);
                                continue;
                            }
                            if !multi_def_vregs.contains(&dst) {
                                ext_vec256.insert((ptr, byte_offset), dst);
                            }
                        }
                        out.push(inst);
                        continue;
                    }
                    SelectedInstructionKind::PackedStore256 { byte_offset }
                        if inst.operands.len() == 2 =>
                    {
                        let ptr = inst.operands[0].virtual_register;
                        let val = inst.operands[1].virtual_register;
                        if let Some(&(slot, base_off)) = ptr_origin.get(&ptr)
                            && let Some(total_off) = base_off.checked_add(byte_offset)
                        {
                            // Flush any partially overlapping pending chunks (not exact match).
                            let end = total_off.saturating_add(32);
                            let mut partial: Vec<u32> = pending_flush
                                .iter()
                                .filter_map(|&(s, off)| {
                                    (s == slot
                                        && off != total_off
                                        && off < end
                                        && total_off < off.saturating_add(32))
                                    .then_some(off)
                                })
                                .collect();
                            partial.sort_unstable();
                            for off in partial {
                                flush_chunk(
                                    slot,
                                    off,
                                    &mut out,
                                    &slot_vec256,
                                    &mut pending_flush,
                                    &mut local_addr,
                                    next_inst_id,
                                    next_vreg_id,
                                    &mut added_vregs,
                                );
                            }
                            invalidate_overlapping(
                                slot,
                                total_off,
                                32,
                                &mut slot_vec256,
                                &mut slot_qwords,
                                &mut pending_flush,
                            );
                            if !multi_def_vregs.contains(&val) {
                                slot_vec256.insert((slot, total_off), val);
                            }
                        } else {
                            ext_vec256.clear();
                        }
                        out.push(inst);
                        continue;
                    }
                    SelectedInstructionKind::Load64 { byte_offset } if inst.operands.len() == 2 => {
                        let ptr = inst.operands[0].virtual_register;
                        let dst = inst.operands[1].virtual_register;
                        gpr_qword.remove(&dst);
                        if let Some(&(slot, base_off)) = ptr_origin.get(&ptr)
                            && let Some(total_off) = base_off.checked_add(byte_offset)
                        {
                            if !multi_def_vregs.contains(&dst) {
                                let matched = slot_vec256.iter().find_map(|(&(s, c_off), &ymm)| {
                                    if s == slot
                                        && total_off >= c_off
                                        && total_off < c_off.saturating_add(32)
                                        && (total_off - c_off).is_multiple_of(8)
                                    {
                                        Some((ymm, ((total_off - c_off) / 8) as u8))
                                    } else {
                                        None
                                    }
                                });
                                if let Some(qw) = matched {
                                    gpr_qword.insert(dst, qw);
                                }
                            }
                            flush_overlapping(
                                slot,
                                total_off,
                                8,
                                &mut out,
                                &slot_vec256,
                                &mut pending_flush,
                                &mut local_addr,
                                next_inst_id,
                                next_vreg_id,
                                &mut added_vregs,
                            );
                        }
                        out.push(inst);
                        continue;
                    }
                    SelectedInstructionKind::Store {
                        byte_offset,
                        byte_size: 8,
                    } if inst.operands.len() == 2 => {
                        let ptr = inst.operands[0].virtual_register;
                        let val = inst.operands[1].virtual_register;
                        if let Some(&(slot, base_off)) = ptr_origin.get(&ptr)
                            && let Some(total_off) = base_off.checked_add(byte_offset)
                        {
                            flush_overlapping(
                                slot,
                                total_off,
                                8,
                                &mut out,
                                &slot_vec256,
                                &mut pending_flush,
                                &mut local_addr,
                                next_inst_id,
                                next_vreg_id,
                                &mut added_vregs,
                            );
                            if let Some(&(ymm, q)) = gpr_qword.get(&val)
                                && let Some(chunk_off) = total_off.checked_sub(u32::from(q) * 8)
                                && (chunk_off as usize) + 32
                                    <= slot_sizes.get(&slot).copied().unwrap_or(0)
                            {
                                let end = total_off.saturating_add(8);
                                slot_vec256.retain(|&(s, off), _| {
                                    !(s == slot && off < end && total_off < off.saturating_add(32))
                                });
                                slot_qwords.retain(|&(s, off), _| {
                                    !(s == slot
                                        && off != chunk_off
                                        && off < end
                                        && total_off < off.saturating_add(32))
                                });
                                let entry =
                                    slot_qwords.entry((slot, chunk_off)).or_insert([None; 4]);
                                entry[q as usize] = Some(ymm);
                                if *entry == [Some(ymm); 4] {
                                    slot_vec256.insert((slot, chunk_off), ymm);
                                }
                            } else {
                                invalidate_overlapping(
                                    slot,
                                    total_off,
                                    8,
                                    &mut slot_vec256,
                                    &mut slot_qwords,
                                    &mut pending_flush,
                                );
                            }
                        } else {
                            ext_vec256.clear();
                        }
                        out.push(inst);
                        continue;
                    }
                    SelectedInstructionKind::Store64 {
                        slot: FrameStorageSlotId::Local(slot),
                        byte_offset,
                    } if !inst.operands.is_empty() => {
                        let val = inst.operands[0].virtual_register;
                        if analysis.non_escaping_slots.contains(&slot) {
                            flush_overlapping(
                                slot,
                                byte_offset,
                                8,
                                &mut out,
                                &slot_vec256,
                                &mut pending_flush,
                                &mut local_addr,
                                next_inst_id,
                                next_vreg_id,
                                &mut added_vregs,
                            );
                            if let Some(&(ymm, q)) = gpr_qword.get(&val)
                                && let Some(chunk_off) = byte_offset.checked_sub(u32::from(q) * 8)
                                && (chunk_off as usize) + 32
                                    <= slot_sizes.get(&slot).copied().unwrap_or(0)
                            {
                                let end = byte_offset.saturating_add(8);
                                slot_vec256.retain(|&(s, off), _| {
                                    !(s == slot
                                        && off < end
                                        && byte_offset < off.saturating_add(32))
                                });
                                slot_qwords.retain(|&(s, off), _| {
                                    !(s == slot
                                        && off != chunk_off
                                        && off < end
                                        && byte_offset < off.saturating_add(32))
                                });
                                let entry =
                                    slot_qwords.entry((slot, chunk_off)).or_insert([None; 4]);
                                entry[q as usize] = Some(ymm);
                                if *entry == [Some(ymm); 4] {
                                    slot_vec256.insert((slot, chunk_off), ymm);
                                }
                            } else {
                                invalidate_overlapping(
                                    slot,
                                    byte_offset,
                                    8,
                                    &mut slot_vec256,
                                    &mut slot_qwords,
                                    &mut pending_flush,
                                );
                            }
                        }
                        out.push(inst);
                        continue;
                    }
                    // Fall through to the general exhaustive fallback below.
                    _ => {}
                }
            }

            // General fallback for all other instructions.
            if let Some((FrameStorageSlotId::Local(slot), writes, byte_offset, width)) =
                direct_frame_access(&inst.kind)
            {
                if analysis.non_escaping_slots.contains(&slot) {
                    flush_overlapping(
                        slot,
                        byte_offset,
                        width as u32,
                        &mut out,
                        &slot_vec256,
                        &mut pending_flush,
                        &mut local_addr,
                        next_inst_id,
                        next_vreg_id,
                        &mut added_vregs,
                    );
                    if writes {
                        invalidate_overlapping(
                            slot,
                            byte_offset,
                            width as u32,
                            &mut slot_vec256,
                            &mut slot_qwords,
                            &mut pending_flush,
                        );
                    }
                }
            } else if let Some((writes, byte_offset, width)) = pointer_access(&inst.kind) {
                if let Some(op0) = inst.operands.first()
                    && let Some(&(slot, base_off)) = ptr_origin.get(&op0.virtual_register)
                {
                    let total_off = base_off.saturating_add(byte_offset);
                    flush_overlapping(
                        slot,
                        total_off,
                        width as u32,
                        &mut out,
                        &slot_vec256,
                        &mut pending_flush,
                        &mut local_addr,
                        next_inst_id,
                        next_vreg_id,
                        &mut added_vregs,
                    );
                    if writes {
                        invalidate_overlapping(
                            slot,
                            total_off,
                            width as u32,
                            &mut slot_vec256,
                            &mut slot_qwords,
                            &mut pending_flush,
                        );
                    }
                } else if writes {
                    ext_vec256.clear();
                }
            } else if register_op_purity(&inst.kind).is_none() {
                // Any call or unknown memory op invalidates external vector cache, and
                // defensively flushes any local slot whose pointer it consumes.
                ext_vec256.clear();
                for op in &inst.operands {
                    if !matches!(op.access, RegisterOperandAccess::Def)
                        && let Some(&(slot, _)) = ptr_origin.get(&op.virtual_register)
                    {
                        let sz = slot_sizes.get(&slot).copied().unwrap_or(0) as u32;
                        flush_overlapping(
                            slot,
                            0,
                            sz,
                            &mut out,
                            &slot_vec256,
                            &mut pending_flush,
                            &mut local_addr,
                            next_inst_id,
                            next_vreg_id,
                            &mut added_vregs,
                        );
                        invalidate_overlapping(
                            slot,
                            0,
                            sz,
                            &mut slot_vec256,
                            &mut slot_qwords,
                            &mut pending_flush,
                        );
                    }
                }
            }

            for op in &inst.operands {
                if matches!(
                    op.access,
                    RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                ) {
                    gpr_qword.remove(&op.virtual_register);
                    ext_vec256.retain(|&(base, _), &mut v| {
                        base != op.virtual_register && v != op.virtual_register
                    });
                }
            }
            out.push(inst);
        }

        let inheriting_succs: Vec<usize> = cfg.succs[block_idx]
            .iter()
            .filter_map(|&(_, s)| (inherits_from_pred[s] == Some(block_idx)).then_some(s))
            .collect();
        let all_succs_inherit = !cfg.succs[block_idx].is_empty()
            && inheriting_succs.len() == cfg.succs[block_idx].len();

        if all_succs_inherit {
            let saved = SavedVec256State {
                slot_vec256,
                slot_qwords,
                gpr_qword,
                pending_flush,
                ptr_origin,
            };
            for target_idx in inheriting_succs {
                forwarded_state.insert(target_idx, saved.clone());
            }
        } else {
            // 1. Resolve incoming `VECTOR256` BlockParameter arguments for every promoted successor.
            let mut resolved_edges: Vec<(usize, Vec<(&Vec256BlockParam, VirtualRegisterId)>)> =
                Vec::new();
            for &(edge_ord, succ_idx) in &cfg.succs[block_idx] {
                if block_vec256_params[succ_idx].is_empty() {
                    continue;
                }
                let mut pairs = Vec::with_capacity(block_vec256_params[succ_idx].len());
                for vp in &block_vec256_params[succ_idx] {
                    let arg_vreg = if let Some(&cached) = slot_vec256.get(&(vp.slot, vp.offset)) {
                        cached
                    } else {
                        let addr = emit_local_addr(
                            vp.slot,
                            vp.offset,
                            &mut out,
                            &mut local_addr,
                            next_inst_id,
                            next_vreg_id,
                            &mut added_vregs,
                        );
                        let load_id = SelectedInstructionId(*next_inst_id);
                        *next_inst_id = next_inst_id.saturating_add(1);
                        let vreg = alloc_scratch_vreg(
                            next_vreg_id,
                            &mut added_vregs,
                            packed_vec256_scalar_type(),
                            vk.vec256_class,
                            load_id,
                            1,
                        );
                        out.push(build_inst(
                            load_id,
                            SelectedInstructionKind::PackedLoad256 { byte_offset: 0 },
                            vk.load_256_key,
                            vk.load_256_row,
                            &[addr, vreg],
                            SelectedInstructionProvenance::default(),
                        ));
                        slot_vec256.insert((vp.slot, vp.offset), vreg);
                        vreg
                    };
                    pairs.push((vp, arg_vreg));
                }
                resolved_edges.push((edge_ord, pairs));
            }

            // 2. Flush any pending BlockParameter chunks that may be observed in memory by an
            //    unpromoted non-inheriting successor or a `structural_bindings` edge read.
            let mut pending_list: Vec<(LocalStorageSlotId, u32)> =
                pending_flush.iter().copied().collect();
            pending_list.sort();
            for (slot, offset) in pending_list {
                let mut needs_flush = analysis
                    .structural_edge_read_slots
                    .get(&block_idx)
                    .is_some_and(|set| set.contains(&slot));
                if !needs_flush {
                    if let Some(&ci) = slot_chunk_lookup.get(&(slot, offset)) {
                        for &(_, succ_idx) in &cfg.succs[block_idx] {
                            if inherits_from_pred[succ_idx] == Some(block_idx) {
                                continue;
                            }
                            if chunk_live_in[succ_idx][ci]
                                && !block_vec256_params[succ_idx]
                                    .iter()
                                    .any(|vp| vp.slot == slot && vp.offset == offset)
                            {
                                needs_flush = true;
                                break;
                            }
                        }
                    } else if cfg.succs[block_idx]
                        .iter()
                        .any(|&(_, s)| inherits_from_pred[s] != Some(block_idx))
                    {
                        needs_flush = true;
                    }
                }
                if needs_flush {
                    flush_chunk(
                        slot,
                        offset,
                        &mut out,
                        &slot_vec256,
                        &mut pending_flush,
                        &mut local_addr,
                        next_inst_id,
                        next_vreg_id,
                        &mut added_vregs,
                    );
                }
            }

            if !inheriting_succs.is_empty() {
                let saved = SavedVec256State {
                    slot_vec256: slot_vec256.clone(),
                    slot_qwords: slot_qwords.clone(),
                    gpr_qword: gpr_qword.clone(),
                    pending_flush: pending_flush.clone(),
                    ptr_origin: ptr_origin.clone(),
                };
                for target_idx in inheriting_succs {
                    forwarded_state.insert(target_idx, saved.clone());
                }
            }

            // 3. Attach edge bindings, inserting `PackedCopy256Reg` when needed to avoid
            //    duplicate edge arguments, `early_clobber`, or `SameHomeComponents` interference.
            if !resolved_edges.is_empty() {
                let mut def_info: HashMap<VirtualRegisterId, (usize, bool)> = HashMap::new();
                let mut last_use: HashMap<VirtualRegisterId, usize> = HashMap::new();
                for (inst_idx, inst) in out.iter().enumerate() {
                    for op in &inst.operands {
                        if matches!(
                            op.access,
                            RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                        ) {
                            def_info.insert(op.virtual_register, (inst_idx, op.early_clobber));
                        }
                        if matches!(
                            op.access,
                            RegisterOperandAccess::Use | RegisterOperandAccess::UseDef
                        ) {
                            last_use.insert(op.virtual_register, inst_idx);
                        }
                    }
                }
                let block_param_set: HashSet<VirtualRegisterId> = block_vec256_params[block_idx]
                    .iter()
                    .map(|p| p.param_vreg)
                    .collect();

                for (edge_ord, pairs) in resolved_edges {
                    let mut used_on_edge: HashSet<VirtualRegisterId> = HashSet::new();
                    let mut final_bindings = Vec::with_capacity(pairs.len());
                    for (vp, mut arg_vreg) in pairs {
                        let matching_param_in_b = block_vec256_params[block_idx]
                            .iter()
                            .find(|p| p.slot == vp.slot && p.offset == vp.offset)
                            .map(|p| p.param_vreg);
                        let dup_on_edge = !used_on_edge.insert(arg_vreg);
                        let is_param_mismatch = block_param_set.contains(&arg_vreg)
                            && Some(arg_vreg) != matching_param_in_b;
                        let is_ec_or_interferes = if let Some(&(def_idx, is_ec)) =
                            def_info.get(&arg_vreg)
                        {
                            is_ec
                                || matching_param_in_b
                                    .is_some_and(|p| last_use.get(&p).is_some_and(|&u| u > def_idx))
                        } else {
                            Some(arg_vreg) != matching_param_in_b
                        };
                        let unsupported_origin = added_vregs
                            .iter()
                            .chain(function.virtual_registers.iter())
                            .find(|r| r.id == arg_vreg)
                            .is_some_and(|r| {
                                r.scalar_type != packed_vec256_scalar_type()
                                    || !matches!(
                                        r.origin,
                                        VirtualRegisterOrigin::EntryParameter { .. }
                                            | VirtualRegisterOrigin::BlockParameter { .. }
                                            | VirtualRegisterOrigin::InstructionResult { .. }
                                            | VirtualRegisterOrigin::InstructionScratch { .. }
                                    )
                            });
                        if dup_on_edge
                            || is_param_mismatch
                            || is_ec_or_interferes
                            || unsupported_origin
                        {
                            let copy_id = SelectedInstructionId(*next_inst_id);
                            *next_inst_id = next_inst_id.saturating_add(1);
                            let copied = alloc_scratch_vreg(
                                next_vreg_id,
                                &mut added_vregs,
                                packed_vec256_scalar_type(),
                                vk.vec256_class,
                                copy_id,
                                1,
                            );
                            out.push(build_inst(
                                copy_id,
                                SelectedInstructionKind::PackedCopy256Reg,
                                vk.copy_256_key,
                                vk.copy_256_row,
                                &[arg_vreg, copied],
                                SelectedInstructionProvenance::default(),
                            ));
                            arg_vreg = copied;
                        }
                        let arg_sv = ensure_edge_arg_source_value(
                            arg_vreg,
                            &mut added_vregs,
                            &mut function.virtual_registers,
                            next_value_id,
                        )
                        .ok_or_else(StructuralRewriteError::custody)?;
                        final_bindings.push((vp, arg_vreg, arg_sv));
                    }
                    let succ_edge = selected_instructions::terminator_successors_mut(
                        &mut function.blocks[block_idx].terminator,
                    )
                    .into_iter()
                    .nth(edge_ord)
                    .ok_or_else(StructuralRewriteError::custody)?;
                    for (vp, arg_vreg, arg_sv) in final_bindings {
                        debug_assert_eq!(succ_edge.bindings.len(), vp.parameter_index);
                        succ_edge.bindings.push(SelectedValueBinding {
                            semantic: ValueBinding {
                                argument: arg_sv,
                                parameter: vp.param_source_value,
                                scalar_type: packed_vec256_scalar_type(),
                            },
                            transport: SelectedValueTransport::Registers {
                                argument: arg_vreg,
                                parameter: vp.param_vreg,
                            },
                        });
                    }
                }
            }
        }

        function.blocks[block_idx].instructions = out;
    }

    function.virtual_registers.extend(added_vregs);

    Ok((
        analysis.non_escaping_slots,
        analysis.structural_edge_read_slots,
    ))
}
