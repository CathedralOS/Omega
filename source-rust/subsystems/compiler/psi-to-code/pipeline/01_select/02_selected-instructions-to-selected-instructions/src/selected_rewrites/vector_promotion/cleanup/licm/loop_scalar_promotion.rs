//! Loop-carried scalar field promotion (loop SROA) for mutable structs and
//! non-escaping local storage slots.
//!
//! Within a natural loop (call-free, or with at most 2 direct internal calls),
//! when a loop-invariant pointer addresses a non-escaping local slot or an
//! exclusively borrowed `@mutable` / owned structural parameter, and a
//! fixed-offset scalar field `(offset, width)` is both read and written inside
//! the loop with no aliasing or overlapping accesses, this pass:
//! 1. Allocates a scalar virtual register `field_reg` and loads the field once
//!    in the loop preheader.
//! 2. Replaces in-loop loads with `CopyI64(dst, field_reg)` and in-loop stores
//!    with `CopyI64` / `ZeroExtendU{8,16,32}` into `field_reg` (preserving exact
//!    sub-word zero-extension semantics across all CFG paths, including inlined
//!    `SelectedBlockOrigin::Operation` blocks).
//! 3. Flushes `field_reg` to memory before any in-loop direct call and reloads
//!    it immediately after.
//! 4. Writes `field_reg` back to memory on every loop exit edge (and before
//!    `Return` / `TailCall` terminators inside the loop).
//!
//! Downstream `dce_and_copy_prop`, `fold_known_widths`, and register coalescing
//! fold the inserted copies and redundant extensions away.

// Promotes loop-carried scalar fields of non-escaping local slots and exclusive
// `@mutable`/owned structural parameters into GPRs across natural loops.

use super::super::*;
use super::{
    FlatBlockGraph, LicmPtrRoot, LoopPressureInputs, LoopPtrOrigins, LoopWriteScratch,
    PressureScratch, PtrOriginInfo, PtrOriginScratch, SmallSet, VregStampMap,
    analyze_loop_writes_with_scratch, build_pointer_origins_into,
    collect_borrowed_view_places_into, compute_dominators_if_cyclic, dominates, lookup_block_pos,
};
use crate::selected_rewrites::successors::terminator_successors_mut;
use selected_instructions::scratch::{StampMap, StampSet};
use selected_instructions::{
    SelectedAddressBase, SelectedCaseDispatchSource, SelectedCasePayloadTransport,
    SelectedMemoryAccess, SelectedMemoryAccessOrigin, SelectedMemoryAccessRole,
    SelectedStructuralTransport, SelectedSuccessor, SelectedValueTransport,
};
use semantic_vocabulary::PlaceId;
use terminal_psi::StructuralAccess;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct FieldKey {
    root: LicmPtrRoot,
    total_offset: u32,
    width: u8,
}

const NO_FIELD_ACCESS: u32 = u32::MAX;

#[derive(Clone, Copy)]
struct FieldAccessRef {
    block_index: usize,
    instruction_index: usize,
    is_store: bool,
    next: u32,
}

struct FieldCandidate {
    key: FieldKey,
    effective_base_ptr: VirtualRegisterId,
    load_count: usize,
    store_count: usize,
    load_constraint: Option<RegisterConstraintKey>,
    store_constraint: Option<RegisterConstraintKey>,
    access_place: Option<PlaceId>,
    access_role_is_local: Option<LocalStorageSlotId>,
    first_access: u32,
    last_access: u32,
}

fn scalar_load_width_and_offset(kind: &SelectedInstructionKind) -> Option<(u32, u8)> {
    #[allow(clippy::wildcard_enum_match_arm)]
    match kind {
        SelectedInstructionKind::Load64 { byte_offset } => Some((*byte_offset, 8)),
        SelectedInstructionKind::Load32 { byte_offset } => Some((*byte_offset, 4)),
        SelectedInstructionKind::Load16 { byte_offset } => Some((*byte_offset, 2)),
        SelectedInstructionKind::Load8 { byte_offset } => Some((*byte_offset, 1)),
        _ => None,
    }
}

fn scalar_store_width_and_offset(kind: &SelectedInstructionKind) -> Option<(u32, u8)> {
    #[allow(clippy::wildcard_enum_match_arm)]
    match kind {
        SelectedInstructionKind::Store {
            byte_offset,
            byte_size,
        } if matches!(*byte_size, 1 | 2 | 4 | 8) => Some((*byte_offset, *byte_size)),
        _ => None,
    }
}

fn offset_fits_scalar_encoding(
    architecture: target::Architecture,
    byte_offset: u32,
    width: u8,
) -> bool {
    let width_u32 = u32::from(width);
    match architecture {
        target::Architecture::Aarch64 => {
            byte_offset.is_multiple_of(width_u32) && byte_offset / width_u32 <= 4095
        }
        target::Architecture::X86_64 => byte_offset <= i32::MAX as u32,
        target::Architecture::Riscv64 | target::Architecture::Wasm32 => byte_offset <= 2047,
        target::Architecture::Wasm64 | target::Architecture::Alpha => false,
    }
}

fn u64_scalar_type() -> ScalarType {
    ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 scalar type"))
}

fn ranges_overlap(offset_a: u32, width_a: u8, offset_b: u32, width_b: u8) -> bool {
    let end_a = u64::from(offset_a) + u64::from(width_a);
    let end_b = u64::from(offset_b) + u64::from(width_b);
    u64::from(offset_a) < end_b && u64::from(offset_b) < end_a
}

fn memory_access_is_disqualifying_other_op(kind: &SelectedInstructionKind) -> bool {
    #[allow(clippy::wildcard_enum_match_arm)]
    match kind {
        SelectedInstructionKind::Load64 { .. }
        | SelectedInstructionKind::Load32 { .. }
        | SelectedInstructionKind::Load16 { .. }
        | SelectedInstructionKind::Load8 { .. }
        | SelectedInstructionKind::Store { .. } => false,
        _ => kind.memory_effect() != selected_instructions::MemoryEffect::None,
    }
}

fn is_direct_internal_call(kind: &SelectedInstructionKind) -> bool {
    kind.call_target().is_some()
        && !matches!(kind, SelectedInstructionKind::NormalizedForeignCall { .. })
}

fn make_scalar_load_instruction(
    instruction_id: SelectedInstructionId,
    width: u8,
    byte_offset: u32,
    base_pointer: VirtualRegisterId,
    destination_vreg: VirtualRegisterId,
    constraint: RegisterConstraintKey,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Option<SelectedInstruction> {
    let row = environment.constraint(constraint)?;
    if row.operands.len() != 2 {
        return None;
    }
    let kind = match width {
        1 => SelectedInstructionKind::Load8 { byte_offset },
        2 => SelectedInstructionKind::Load16 { byte_offset },
        4 => SelectedInstructionKind::Load32 { byte_offset },
        8 => SelectedInstructionKind::Load64 { byte_offset },
        _ => return None,
    };
    Some(SelectedInstruction {
        id: instruction_id,
        kind,
        constraint,
        operands: make_operands(row, &[base_pointer, destination_vreg]).into(),
        implicit_uses: (row.implicit_uses.as_slice()).into(),
        implicit_defs: (row.implicit_defs.as_slice()).into(),
        clobbers: (row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    })
}

fn make_scalar_store_instruction(
    instruction_id: SelectedInstructionId,
    width: u8,
    byte_offset: u32,
    base_pointer: VirtualRegisterId,
    val_vreg: VirtualRegisterId,
    constraint: RegisterConstraintKey,
    environment: &ValidatedTargetRegisterEnvironment,
) -> Option<SelectedInstruction> {
    let row = environment.constraint(constraint)?;
    if row.operands.len() != 2 {
        return None;
    }
    let kind = match width {
        1 | 2 | 4 | 8 => SelectedInstructionKind::Store {
            byte_offset,
            byte_size: width,
        },
        _ => return None,
    };
    Some(SelectedInstruction {
        id: instruction_id,
        kind,
        constraint,
        operands: make_operands(row, &[base_pointer, val_vreg]).into(),
        implicit_uses: (row.implicit_uses.as_slice()).into(),
        implicit_defs: (row.implicit_defs.as_slice()).into(),
        clobbers: (row.clobbers.as_slice()).into(),
        provenance: SelectedInstructionProvenance::default(),
    })
}

fn make_copy_or_zext_instruction(
    instruction_id: SelectedInstructionId,
    width: u8,
    source_vreg: VirtualRegisterId,
    destination_vreg: VirtualRegisterId,
    provenance: SelectedInstructionProvenance,
    copy_key: RegisterConstraintKey,
    copy_row: &RegisterInstructionConstraint,
) -> SelectedInstruction {
    let kind = match width {
        1 => SelectedInstructionKind::ZeroExtendU8,
        2 => SelectedInstructionKind::ZeroExtendU16,
        4 => SelectedInstructionKind::ZeroExtendU32,
        _ => SelectedInstructionKind::CopyI64,
    };
    SelectedInstruction {
        id: instruction_id,
        kind,
        constraint: copy_key,
        operands: make_operands(copy_row, &[source_vreg, destination_vreg]).into(),
        implicit_uses: copy_row.implicit_uses.as_slice().into(),
        implicit_defs: copy_row.implicit_defs.as_slice().into(),
        clobbers: copy_row.clobbers.as_slice().into(),
        provenance,
    }
}

fn build_cfg_graphs_into(
    function: &SelectedFunction,
    blocks_sorted: bool,
    block_index_by_id: &StampMap<usize>,
    succ_offsets: &mut Vec<usize>,
    succ_targets: &mut Vec<usize>,
    pred_offsets: &mut Vec<usize>,
    pred_targets: &mut Vec<usize>,
) {
    let num_blocks = function.blocks.len();
    succ_offsets.clear();
    succ_offsets.reserve(num_blocks + 1);
    succ_targets.clear();
    let mut pred_counts = vec![0usize; num_blocks];
    for block in &function.blocks {
        succ_offsets.push(succ_targets.len());
        for succ in terminator_successors(&block.terminator) {
            if let Some(target_idx) = lookup_block_pos(
                &function.blocks,
                blocks_sorted,
                block_index_by_id,
                succ.block,
            ) {
                succ_targets.push(target_idx);
                pred_counts[target_idx] += 1;
            }
        }
    }
    succ_offsets.push(succ_targets.len());
    pred_offsets.clear();
    pred_offsets.reserve(num_blocks + 1);
    let mut total_preds = 0usize;
    for &count in &pred_counts {
        pred_offsets.push(total_preds);
        total_preds += count;
    }
    pred_offsets.push(total_preds);
    pred_targets.clear();
    pred_targets.resize(total_preds, 0usize);
    pred_counts.copy_from_slice(&pred_offsets[..num_blocks]);
    for source_index in 0..num_blocks {
        for &target_idx in &succ_targets[succ_offsets[source_index]..succ_offsets[source_index + 1]]
        {
            let slot = pred_counts[target_idx];
            pred_targets[slot] = source_index;
            pred_counts[target_idx] = slot + 1;
        }
    }
}

#[derive(Default)]
pub(super) struct ScalarPromotionScratch {
    promoted_headers: ScratchArena<SelectedBlockId>,
    promoted_field_regs: StampSet,
    owned_succ_offsets: ScratchArena<usize>,
    owned_succ_targets: ScratchArena<usize>,
    owned_pred_offsets: ScratchArena<usize>,
    owned_pred_targets: ScratchArena<usize>,
    in_loop_mark: ScratchArena<u32>,
    worklist: ScratchArena<usize>,
    loop_ptr_overlay: VregStampMap<(LicmPtrRoot, u32)>,
    loop_ptr_edges: ScratchArena<(VirtualRegisterId, VirtualRegisterId, Option<u32>)>,
    loop_ptr_queue: ScratchArena<VirtualRegisterId>,
    discovered_loops: ScratchArena<(usize, usize, usize)>,
    discovered_members: ScratchArena<usize>,
    in_loop_bits: ScratchArena<bool>,
    settled_blocks: StampSet,
    obligation_mem_insts: StampSet,
    accesses_flat: ScratchArena<(SelectedInstructionId, PlaceId, SelectedMemoryAccessRole)>,
    owned_block_index: StampMap<usize>,
    owned_view_places: ScratchArena<PlaceId>,
    owned_borrowed_types: ScratchArena<semantic_vocabulary::StructuralTypeId>,
    owned_ptr_info: PtrOriginInfo,
    owned_ptr_scratch: PtrOriginScratch,
    owned_gpr_vregs: StampMap<usize>,
    owned_param_block_list: ScratchArena<(VirtualRegisterId, usize)>,
    loop_defs: StampSet,
    invariant_header_parameters: StampMap<VirtualRegisterId>,
    invariant_header_param_list: ScratchArena<(VirtualRegisterId, VirtualRegisterId)>,
    outside_preds: ScratchArena<usize>,
    call_blocks: ScratchArena<usize>,
    disqualified_places: ScratchArena<PlaceId>,
}

#[inline]
fn accesses_for_inst(
    accesses: &[(SelectedInstructionId, PlaceId, SelectedMemoryAccessRole)],
    inst_id: SelectedInstructionId,
) -> &[(SelectedInstructionId, PlaceId, SelectedMemoryAccessRole)] {
    if accesses.is_empty() {
        return &[];
    }
    let start = accesses.partition_point(|&(id, _, _)| id < inst_id);
    if start >= accesses.len() || accesses[start].0 != inst_id {
        return &[];
    }
    let mut end = start + 1;
    while end < accesses.len() && accesses[end].0 == inst_id {
        end += 1;
    }
    &accesses[start..end]
}

#[derive(Clone, Copy)]
pub(super) struct ScalarPromotionInputs<'a> {
    pub(super) allocatable_gprs: usize,
    pub(super) environment: &'a ValidatedTargetRegisterEnvironment,
    pub(super) initial_block_index_by_id: &'a StampMap<usize>,
    pub(super) initial_ptr_info: Option<&'a PtrOriginInfo>,
    pub(super) initial_view_places: Option<&'a [PlaceId]>,
    pub(super) initial_gpr_vregs: Option<(&'a StampMap<usize>, usize)>,
    pub(super) initial_block_params_csr: Option<(&'a [usize], &'a [VirtualRegisterId])>,
    pub(super) initial_loops: Option<(&'a [(usize, usize, usize)], &'a [usize])>,
}

/// Promotes loop-carried scalar fields of non-escaping local slots and
/// exclusively borrowed `@mutable` / owned structural parameters into scalar
/// virtual registers across natural loops.
#[allow(clippy::too_many_arguments)]
pub(super) fn promote_loop_scalar_fields(
    function: &mut SelectedFunction,
    inputs: ScalarPromotionInputs<'_>,
    slot_size_of: &impl Fn(LocalStorageSlotId) -> usize,
    is_multi_def: &impl Fn(VirtualRegisterId) -> bool,
    initial_cfg: &mut Option<super::InitialLoopCfg<'_>>,
    pressure_scratch: &mut PressureScratch,
    write_scratch: &mut LoopWriteScratch,
    promo_scratch: &mut ScalarPromotionScratch,
) -> bool {
    let ScalarPromotionInputs {
        allocatable_gprs,
        environment,
        initial_block_index_by_id,
        initial_ptr_info,
        initial_view_places,
        initial_gpr_vregs,
        initial_block_params_csr,
        initial_loops,
    } = inputs;
    let num_blocks = function.blocks.len();
    if num_blocks < 2 {
        return false;
    }
    let keys = environment.selected_keys();
    let Some(copy_row) = environment.constraint(keys.copy_i64) else {
        return false;
    };
    if copy_row.operands.len() != 2
        || !copy_row.implicit_uses.is_empty()
        || !copy_row.implicit_defs.is_empty()
        || !copy_row.clobbers.is_empty()
    {
        return false;
    }
    let gpr64_class = copy_row.operands[0].class;
    let Some(jump_row) = environment.constraint(keys.jump) else {
        return false;
    };
    let reserve = super::gpr_pressure_reserve(allocatable_gprs);
    if allocatable_gprs <= reserve {
        return false;
    }
    let architecture = environment.target().architecture;

    let mut total_changed = false;
    promo_scratch.promoted_headers.reset();
    promo_scratch.promoted_field_regs.clear();

    for pass in 0..8 {
        let cur_num_blocks = function.blocks.len();
        let reused = initial_cfg.take();
        let (blocks_sorted, block_index_by_id, entry_idx, succs, preds, doms) =
            if let Some(cfg) = reused {
                (
                    cfg.blocks_sorted,
                    initial_block_index_by_id,
                    cfg.entry_idx,
                    cfg.succs,
                    cfg.preds,
                    cfg.doms,
                )
            } else {
                let blocks_sorted = function.blocks.iter().is_sorted_by_key(|block| block.id);
                promo_scratch.owned_block_index.clear();
                if !blocks_sorted {
                    promo_scratch.owned_block_index.prepare_len(cur_num_blocks);
                    for (block_idx, block) in function.blocks.iter().enumerate() {
                        promo_scratch
                            .owned_block_index
                            .insert(block.id.0, block_idx);
                    }
                }
                let Some(entry_idx) = lookup_block_pos(
                    &function.blocks,
                    blocks_sorted,
                    &promo_scratch.owned_block_index,
                    function.entry_block,
                ) else {
                    break;
                };
                build_cfg_graphs_into(
                    function,
                    blocks_sorted,
                    &promo_scratch.owned_block_index,
                    promo_scratch.owned_succ_offsets.retained(),
                    promo_scratch.owned_succ_targets.retained(),
                    promo_scratch.owned_pred_offsets.retained(),
                    promo_scratch.owned_pred_targets.retained(),
                );
                let succs = FlatBlockGraph {
                    offsets: promo_scratch.owned_succ_offsets.as_slice(),
                    targets: promo_scratch.owned_succ_targets.as_slice(),
                };
                let preds = FlatBlockGraph {
                    offsets: promo_scratch.owned_pred_offsets.as_slice(),
                    targets: promo_scratch.owned_pred_targets.as_slice(),
                };
                let Some(doms) =
                    compute_dominators_if_cyclic(cur_num_blocks, entry_idx, &preds, &succs)
                else {
                    break;
                };
                (
                    blocks_sorted,
                    &promo_scratch.owned_block_index,
                    entry_idx,
                    succs,
                    preds,
                    doms,
                )
            };

        let (loops_slice, members_slice): (&[(usize, usize, usize)], &[usize]) = if pass == 0
            && let Some(shared) = initial_loops
        {
            shared
        } else {
            let discovered_loops = promo_scratch.discovered_loops.reset();
            let discovered_members = promo_scratch.discovered_members.reset();
            let in_loop_mark = promo_scratch.in_loop_mark.filled(cur_num_blocks, 0u32);
            let worklist = promo_scratch.worklist.reset();
            let mut in_loop_epoch: u32 = 0;
            for header_index in 0..cur_num_blocks {
                if !doms.is_reachable(header_index)
                    || promo_scratch
                        .promoted_headers
                        .as_slice()
                        .contains(&function.blocks[header_index].id)
                {
                    continue;
                }
                worklist.clear();
                for &pred_idx in preds.neighbors(header_index) {
                    if dominates(&doms, header_index, pred_idx) {
                        worklist.push(pred_idx);
                    }
                }
                if worklist.is_empty() {
                    continue;
                }
                in_loop_epoch = in_loop_epoch.wrapping_add(1);
                if in_loop_epoch == 0 {
                    in_loop_mark.fill(0);
                    in_loop_epoch = 1;
                }
                in_loop_mark[header_index] = in_loop_epoch;
                let start = discovered_members.len();
                discovered_members.push(header_index);
                while let Some(node) = worklist.pop() {
                    if in_loop_mark[node] != in_loop_epoch {
                        in_loop_mark[node] = in_loop_epoch;
                        discovered_members.push(node);
                        for &pred_idx in preds.neighbors(node) {
                            if in_loop_mark[pred_idx] != in_loop_epoch {
                                worklist.push(pred_idx);
                            }
                        }
                    }
                }
                let ordered = &mut discovered_members[start..];
                if !ordered.is_sorted() {
                    ordered.sort_unstable();
                }
                discovered_loops.push((ordered.len(), header_index, start));
            }
            if !discovered_loops.is_sorted() {
                discovered_loops.sort_unstable();
            }
            (
                promo_scratch.discovered_loops.as_slice(),
                promo_scratch.discovered_members.as_slice(),
            )
        };
        if loops_slice.is_empty() {
            break;
        }

        // Promotion requires at least one scalar store (`cand.store_count > 0`) inside
        // an eligible loop. Exit before building per-function access/pointer tables when
        // no discovered loop contains a scalar store.
        let any_loop_has_scalar_store = loops_slice.iter().any(|&(len, header, start)| {
            !promo_scratch
                .promoted_headers
                .as_slice()
                .contains(&function.blocks[header].id)
                && members_slice[start..start + len].iter().any(|&block_idx| {
                    function.blocks[block_idx]
                        .instructions
                        .iter()
                        .any(|inst| scalar_store_width_and_offset(&inst.kind).is_some())
                })
        });
        if !any_loop_has_scalar_store {
            break;
        }

        let has_settlements =
            cleanup::collect_settled_blocks_into(function, &mut promo_scratch.settled_blocks);
        let settled_blocks = &promo_scratch.settled_blocks;
        let view_places: &[PlaceId] = if pass == 0
            && let Some(shared) = initial_view_places
        {
            shared
        } else {
            collect_borrowed_view_places_into(
                function,
                promo_scratch.owned_view_places.retained(),
                promo_scratch.owned_borrowed_types.retained(),
            );
            promo_scratch.owned_view_places.as_slice()
        };
        let ptr_info: &PtrOriginInfo = if pass == 0
            && let Some(shared) = initial_ptr_info
        {
            shared
        } else {
            let promoted_regs_ref = &promo_scratch.promoted_field_regs;
            build_pointer_origins_into(
                function,
                |vreg: VirtualRegisterId| is_multi_def(vreg) || promoted_regs_ref.contains(vreg.0),
                &mut promo_scratch.owned_ptr_info,
                &mut promo_scratch.owned_ptr_scratch,
            );
            &promo_scratch.owned_ptr_info
        };
        let obligation_mem_insts = &mut promo_scratch.obligation_mem_insts;
        obligation_mem_insts.clear();
        let accesses_flat = promo_scratch.accesses_flat.reset();
        accesses_flat.reserve(function.memory_accesses.len());
        for access in &function.memory_accesses {
            if super::super::is_obligation_memory_role(&access.role) {
                obligation_mem_insts.insert(access.instruction.0);
            }
            accesses_flat.push((access.instruction, access.place, access.role));
        }
        if !accesses_flat.is_sorted_by_key(|&(id, _, _)| id) {
            accesses_flat.sort_by_key(|&(id, _, _)| id);
        }
        let accesses_flat_slice = accesses_flat.as_slice();

        let (gpr_vregs, num_gpr_vregs): (&StampMap<usize>, usize) = if pass == 0
            && let Some(shared) = initial_gpr_vregs
        {
            shared
        } else {
            promo_scratch.owned_gpr_vregs.clear();
            let mut count = 0usize;
            for vreg in &function.virtual_registers {
                if vreg.class == gpr64_class
                    && !promo_scratch.owned_gpr_vregs.contains_key(vreg.id.0)
                {
                    promo_scratch.owned_gpr_vregs.insert(vreg.id.0, count);
                    count += 1;
                }
            }
            (&promo_scratch.owned_gpr_vregs, count)
        };
        let block_params_csr = (pass == 0).then_some(initial_block_params_csr).flatten();
        let owned_param_block_list = promo_scratch.owned_param_block_list.reset();
        if block_params_csr.is_none() {
            for vreg in &function.virtual_registers {
                if let VirtualRegisterOrigin::BlockParameter { block, .. } = vreg.origin
                    && let Some(block_idx) =
                        lookup_block_pos(&function.blocks, blocks_sorted, block_index_by_id, block)
                {
                    owned_param_block_list.push((vreg.id, block_idx));
                }
            }
        }
        let owned_param_block_slice = owned_param_block_list.as_slice();
        let mut promoted_one_this_pass = false;
        let in_loop_bits = promo_scratch.in_loop_bits.filled(cur_num_blocks, false);
        let loop_ptr_overlay = &mut promo_scratch.loop_ptr_overlay;
        let loop_ptr_edges = promo_scratch.loop_ptr_edges.retained();
        let loop_ptr_queue = promo_scratch.loop_ptr_queue.retained();
        let loop_defs = &mut promo_scratch.loop_defs;
        let invariant_header_parameters = &mut promo_scratch.invariant_header_parameters;
        let invariant_header_param_list = promo_scratch.invariant_header_param_list.retained();
        let outside_preds = promo_scratch.outside_preds.retained();
        let call_blocks = promo_scratch.call_blocks.retained();
        let disqualified_places = promo_scratch.disqualified_places.retained();
        let promoted_headers = promo_scratch.promoted_headers.retained();
        let promoted_field_regs = &mut promo_scratch.promoted_field_regs;

        for &(loop_len, header, member_start) in loops_slice {
            if promoted_headers.contains(&function.blocks[header].id) {
                continue;
            }
            let ordered_loop_blocks = &members_slice[member_start..member_start + loop_len];
            if has_settlements
                && ordered_loop_blocks
                    .iter()
                    .any(|&block_idx| settled_blocks.contains(function.blocks[block_idx].id.0))
            {
                continue;
            }
            let loop_has_scalar_store = ordered_loop_blocks.iter().any(|&block_idx| {
                function.blocks[block_idx]
                    .instructions
                    .iter()
                    .any(|inst| scalar_store_width_and_offset(&inst.kind).is_some())
            });
            if !loop_has_scalar_store {
                continue;
            }
            in_loop_bits.fill(false);
            for &node in ordered_loop_blocks {
                in_loop_bits[node] = true;
            }
            let in_loop: &[bool] = in_loop_bits;

            // Require a unique non-loop preheader that jumps unconditionally to header.
            outside_preds.clear();
            for &pred_idx in preds.neighbors(header) {
                if !in_loop[pred_idx] && !outside_preds.contains(&pred_idx) {
                    outside_preds.push(pred_idx);
                }
            }
            if outside_preds.len() != 1 {
                continue;
            }
            let preheader = outside_preds[0];
            if has_settlements && settled_blocks.contains(function.blocks[preheader].id.0) {
                continue;
            }
            if !dominates(&doms, preheader, header) {
                continue;
            }
            let preheader_jump_ok = matches!(
                &function.blocks[preheader].terminator,
                SelectedTerminator::Jump { successor, .. }
                    if successor.block == function.blocks[header].id
                        && successor.structural_case.is_none()
            );
            if !preheader_jump_ok {
                continue;
            }

            // Allow call-free loops or loops with at most 2 direct internal calls
            // (flush promoted fields before each call, reload after). Reject foreign calls,
            // call/trap terminators (other than Return/TailCall which flush on exit),
            // or other call/barrier instructions.
            let mut body_direct_call_count = 0usize;
            let mut has_unsupported_call = false;
            call_blocks.clear();
            for &block_idx in ordered_loop_blocks {
                if matches!(
                    function.blocks[block_idx].terminator,
                    SelectedTerminator::InvokeNoNormal { .. }
                        | SelectedTerminator::OperationInvokeNoNormal { .. }
                        | SelectedTerminator::OperationTrap { .. }
                        | SelectedTerminator::PrivilegeExit { .. }
                ) {
                    has_unsupported_call = true;
                    break;
                }
                for instruction in &function.blocks[block_idx].instructions {
                    if is_call_like_inst(&instruction.kind)
                        || instruction.kind.memory_effect()
                            == selected_instructions::MemoryEffect::CallOrBarrier
                    {
                        if is_direct_internal_call(&instruction.kind) {
                            body_direct_call_count += 1;
                            if !call_blocks.contains(&block_idx) {
                                call_blocks.push(block_idx);
                            }
                        } else {
                            has_unsupported_call = true;
                            break;
                        }
                    }
                }
                if has_unsupported_call || body_direct_call_count > 2 {
                    break;
                }
            }
            if has_unsupported_call || body_direct_call_count > 2 {
                continue;
            }

            // Collect loop-defined virtual registers and invariant header parameters.
            loop_defs.clear();
            if let Some((offsets, params)) = block_params_csr {
                for &block_idx in ordered_loop_blocks {
                    for &vreg_id in &params[offsets[block_idx]..offsets[block_idx + 1]] {
                        loop_defs.insert(vreg_id.0);
                    }
                }
            } else {
                for &(vreg_id, block_idx) in owned_param_block_slice {
                    if in_loop[block_idx] {
                        loop_defs.insert(vreg_id.0);
                    }
                }
            }
            for &block_idx in ordered_loop_blocks {
                for instruction in &function.blocks[block_idx].instructions {
                    for operand in &instruction.operands {
                        if matches!(
                            operand.access,
                            RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                        ) {
                            loop_defs.insert(operand.virtual_register.0);
                        }
                    }
                }
                for operand in
                    &terminator_instruction(&function.blocks[block_idx].terminator).operands
                {
                    if matches!(
                        operand.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ) {
                        loop_defs.insert(operand.virtual_register.0);
                    }
                }
            }

            invariant_header_parameters.clear();
            invariant_header_param_list.clear();
            if let SelectedTerminator::Jump { successor, .. } =
                &function.blocks[preheader].terminator
            {
                for binding in &successor.bindings {
                    if let SelectedValueTransport::Registers {
                        argument,
                        parameter,
                    } = binding.transport
                    {
                        let mut all_backedges_preserve = true;
                        for &pred_idx in preds.neighbors(header) {
                            if !in_loop[pred_idx] {
                                continue;
                            }
                            for edge in terminator_successors(&function.blocks[pred_idx].terminator)
                            {
                                if edge.block != function.blocks[header].id {
                                    continue;
                                }
                                let preserved = edge.bindings.iter().any(|edge_binding| {
                                    matches!(
                                        edge_binding.transport,
                                        SelectedValueTransport::Registers {
                                            argument: back_arg,
                                            parameter: back_param,
                                        } if back_param == parameter
                                            && (back_arg == parameter || back_arg == argument)
                                    )
                                });
                                if !preserved {
                                    all_backedges_preserve = false;
                                    break;
                                }
                            }
                            if !all_backedges_preserve {
                                break;
                            }
                        }
                        if all_backedges_preserve
                            && !loop_defs.contains(argument.0)
                            && !is_multi_def(argument)
                            && !promoted_field_regs.contains(argument.0)
                        {
                            invariant_header_parameters.insert(parameter.0, argument);
                            invariant_header_param_list.push((parameter, argument));
                        }
                    }
                }
            }

            // Propagate invariant header parameters into a zero-copy loop-local overlay
            // only when at least one pass-through header param maps to a known pointer
            // origin; otherwise borrow `ptr_info.origins` directly with zero clone/BFS.
            let has_invariant_ptr_origin = invariant_header_param_list
                .iter()
                .any(|&(_, outside)| ptr_info.origins.get(&outside).is_some());
            let loop_ptr_origins: LoopPtrOrigins<'_> = if !has_invariant_ptr_origin {
                LoopPtrOrigins::base_only(&ptr_info.origins)
            } else {
                loop_ptr_overlay.clear();
                loop_ptr_queue.clear();
                for &(param, outside) in invariant_header_param_list.iter() {
                    if let Some(&origin) = ptr_info.origins.get(&outside) {
                        loop_ptr_overlay.insert(param, origin);
                        loop_ptr_queue.push(param);
                    }
                }
                loop_ptr_edges.clear();
                for &block_idx in ordered_loop_blocks {
                    for instruction in &function.blocks[block_idx].instructions {
                        if matches!(instruction.kind, SelectedInstructionKind::CopyI64)
                            && instruction.operands.len() == 2
                            && instruction.operands[0].access == RegisterOperandAccess::Use
                            && instruction.operands[1].access == RegisterOperandAccess::Def
                        {
                            let source = instruction.operands[0].virtual_register;
                            let destination = instruction.operands[1].virtual_register;
                            if !is_multi_def(destination)
                                && !promoted_field_regs.contains(destination.0)
                            {
                                loop_ptr_edges.push((source, destination, None));
                            }
                        } else if let SelectedInstructionKind::AddressOffset { byte_offset } =
                            instruction.kind
                            && instruction.operands.len() == 2
                            && instruction.operands[0].access == RegisterOperandAccess::Use
                            && instruction.operands[1].access == RegisterOperandAccess::Def
                        {
                            let source = instruction.operands[0].virtual_register;
                            let destination = instruction.operands[1].virtual_register;
                            if !is_multi_def(destination)
                                && !promoted_field_regs.contains(destination.0)
                            {
                                loop_ptr_edges.push((source, destination, Some(byte_offset)));
                            }
                        }
                    }
                }
                if !loop_ptr_edges.is_empty() {
                    loop_ptr_edges.sort_unstable_by_key(|&(source, _, _)| source);
                    let mut q_head = 0usize;
                    while q_head < loop_ptr_queue.len() {
                        let source = loop_ptr_queue[q_head];
                        q_head += 1;
                        let Some(&(root, base_off)) = loop_ptr_overlay
                            .get(&source)
                            .or_else(|| ptr_info.origins.get(&source))
                        else {
                            continue;
                        };
                        let start = loop_ptr_edges
                            .partition_point(|&(edge_source, _, _)| edge_source < source);
                        for &(edge_source, destination, maybe_offset) in &loop_ptr_edges[start..] {
                            if edge_source != source {
                                break;
                            }
                            if loop_ptr_overlay.get(&destination).is_some()
                                || ptr_info.origins.get(&destination).is_some()
                            {
                                continue;
                            }
                            let origin = match maybe_offset {
                                None => (root, base_off),
                                Some(byte_offset) => {
                                    let Some(total_off) = base_off.checked_add(byte_offset) else {
                                        continue;
                                    };
                                    (root, total_off)
                                }
                            };
                            loop_ptr_overlay.insert(destination, origin);
                            loop_ptr_queue.push(destination);
                        }
                    }
                }
                LoopPtrOrigins::with_overlay(&ptr_info.origins, loop_ptr_overlay)
            };

            let write_summary = analyze_loop_writes_with_scratch(
                function,
                ordered_loop_blocks,
                loop_ptr_origins,
                write_scratch,
                true,
            );
            if write_summary.has_unknown_ptr_write || write_summary.has_unknown_write {
                continue;
            }

            // Ensure all exit edges are cleanly writable.
            let mut exit_edges_ok = true;
            for &block_idx in ordered_loop_blocks {
                let is_jump = matches!(
                    function.blocks[block_idx].terminator,
                    SelectedTerminator::Jump { .. }
                );
                for edge in terminator_successors(&function.blocks[block_idx].terminator) {
                    let Some(target_idx) = lookup_block_pos(
                        &function.blocks,
                        blocks_sorted,
                        block_index_by_id,
                        edge.block,
                    ) else {
                        exit_edges_ok = false;
                        break;
                    };
                    if !in_loop[target_idx] {
                        if edge.structural_case.is_some() {
                            exit_edges_ok = false;
                            break;
                        }
                        if !is_jump {
                            let has_structural_binding =
                                edge.structural_bindings.iter().any(|binding| {
                                    !matches!(
                                        binding.transport,
                                        selected_instructions::SelectedStructuralTransport::Unused
                                    )
                                });
                            let target_settled = has_settlements
                                && settled_blocks.contains(function.blocks[target_idx].id.0);
                            let can_prepend = preds.neighbors(target_idx).len() == 1
                                && target_idx != entry_idx
                                && !target_settled
                                && !has_structural_binding
                                && matches!(
                                    function.blocks[target_idx].origin,
                                    SelectedBlockOrigin::Source(_)
                                );
                            let can_split = edge.role == SelectedSuccessorRole::Semantic
                                && edge.psi_edge.is_some()
                                && matches!(
                                    function.blocks[target_idx].origin,
                                    SelectedBlockOrigin::Source(_)
                                );
                            if !can_prepend && !can_split {
                                exit_edges_ok = false;
                                break;
                            }
                        }
                    }
                }
                if !exit_edges_ok {
                    break;
                }
            }
            if !exit_edges_ok {
                continue;
            }

            let resolve_root_base_ptr = |root: LicmPtrRoot,
                                         ptr_vreg: VirtualRegisterId,
                                         base_off: u32|
             -> Option<VirtualRegisterId> {
                if base_off == 0 {
                    if !loop_defs.contains(ptr_vreg.0) {
                        return Some(ptr_vreg);
                    }
                    if let Some(&outside) = invariant_header_parameters.get(ptr_vreg.0) {
                        return Some(outside);
                    }
                }
                if let LicmPtrRoot::StructuralParam { place, .. } = root
                    && let Some(&(root_vreg, def_block)) = ptr_info.param_root_vreg.get(&place)
                    && !loop_defs.contains(root_vreg.0)
                    && def_block.is_none_or(|db| dominates(&doms, db, preheader))
                {
                    return Some(root_vreg);
                }
                None
            };

            let mut disqualified_roots: SmallSet<LicmPtrRoot> = SmallSet::new();
            disqualified_places.clear();
            let mut disqualify_all_structural_params = false;
            let mut candidates: Vec<FieldCandidate> = Vec::new();
            let mut candidate_accesses: Vec<FieldAccessRef> = Vec::new();
            let record_untracked_access =
                |inst_id: SelectedInstructionId,
                 disqualified_roots: &mut SmallSet<LicmPtrRoot>,
                 disqualified_places: &mut Vec<PlaceId>,
                 disqualify_all_structural_params: &mut bool| {
                    let entries = accesses_for_inst(accesses_flat_slice, inst_id);
                    if !entries.is_empty() {
                        for &(_, place, role) in entries {
                            if !disqualified_places.contains(&place) {
                                disqualified_places.push(place);
                            }
                            if let SelectedMemoryAccessRole::ReadLocal { slot }
                            | SelectedMemoryAccessRole::WriteLocal { slot }
                            | SelectedMemoryAccessRole::AddressLocal { slot } = role
                            {
                                disqualified_roots.insert(LicmPtrRoot::Local(slot));
                            }
                        }
                    } else {
                        *disqualify_all_structural_params = true;
                    }
                };

            let disqualify_edge_ptr =
                |vreg: VirtualRegisterId,
                 disqualified_roots: &mut SmallSet<LicmPtrRoot>,
                 disqualified_places: &mut Vec<PlaceId>,
                 disqualify_all_structural_params: &mut bool| {
                    if let Some(&(root, _)) = loop_ptr_origins.get(&vreg) {
                        if matches!(root, LicmPtrRoot::External(_)) {
                            *disqualify_all_structural_params = true;
                        } else {
                            disqualified_roots.insert(root);
                            if let LicmPtrRoot::StructuralParam { place, .. } = root
                                && !disqualified_places.contains(&place)
                            {
                                disqualified_places.push(place);
                            }
                        }
                    } else {
                        *disqualify_all_structural_params = true;
                    }
                };

            // Preheader loads are inserted BEFORE `preheader`'s Jump terminator, so any
            // local slot initialized by `preheader`'s structural_bindings is not yet valid
            // at the load insertion point.
            if let SelectedTerminator::Jump { successor, .. } =
                &function.blocks[preheader].terminator
            {
                for binding in &successor.structural_bindings {
                    match binding.transport {
                        SelectedStructuralTransport::Unused => {}
                        SelectedStructuralTransport::WholeValue { destination, .. }
                        | SelectedStructuralTransport::ScalarReference { destination, .. }
                        | SelectedStructuralTransport::Address { destination, .. } => {
                            disqualified_roots.insert(LicmPtrRoot::Local(destination));
                            if let Some(place) = destination.structural_place()
                                && !disqualified_places.contains(&place)
                            {
                                disqualified_places.push(place);
                            }
                        }
                    }
                }
            }

            // A `@mutable` structural parameter passed through a non-exit edge into a
            // `BlockParameter` not tracked by `invariant_header_params` (or a case payload)
            // creates an untracked alias register; disqualify that place.
            for (source_index, block) in function.blocks.iter().enumerate() {
                let source_in_loop = in_loop[source_index];
                for succ in terminator_successors(&block.terminator) {
                    let target_in_loop = lookup_block_pos(
                        &function.blocks,
                        blocks_sorted,
                        block_index_by_id,
                        succ.block,
                    )
                    .is_some_and(|block_index| in_loop[block_index]);
                    if source_in_loop && !target_in_loop {
                        continue;
                    }
                    for binding in &succ.bindings {
                        if let SelectedValueTransport::Registers {
                            argument,
                            parameter,
                        } = binding.transport
                            && !invariant_header_parameters.contains_key(parameter.0)
                            && let Some(&(
                                LicmPtrRoot::StructuralParam {
                                    place,
                                    access: StructuralAccess::MutableBorrow,
                                },
                                _,
                            )) = loop_ptr_origins.get(&argument)
                            && !disqualified_places.contains(&place)
                        {
                            disqualified_places.push(place);
                        }
                    }
                    if let Some(case) = &succ.structural_case {
                        for payload in &case.payloads {
                            if let SelectedCasePayloadTransport::Registers { argument, .. } =
                                payload.transport
                                && let Some(&(
                                    LicmPtrRoot::StructuralParam {
                                        place,
                                        access: StructuralAccess::MutableBorrow,
                                    },
                                    _,
                                )) = loop_ptr_origins.get(&argument)
                                && !disqualified_places.contains(&place)
                            {
                                disqualified_places.push(place);
                            }
                        }
                    }
                }
            }

            for &block_idx in ordered_loop_blocks {
                for succ in terminator_successors(&function.blocks[block_idx].terminator) {
                    let target_in_loop = lookup_block_pos(
                        &function.blocks,
                        blocks_sorted,
                        block_index_by_id,
                        succ.block,
                    )
                    .is_some_and(|block_index| in_loop[block_index]);
                    for binding in &succ.structural_bindings {
                        match binding.transport {
                            SelectedStructuralTransport::Unused => {}
                            SelectedStructuralTransport::WholeValue {
                                argument,
                                destination,
                                ..
                            } => {
                                disqualified_roots.insert(LicmPtrRoot::Local(destination));
                                if let Some(place) = destination.structural_place()
                                    && !disqualified_places.contains(&place)
                                {
                                    disqualified_places.push(place);
                                }
                                if target_in_loop {
                                    disqualify_edge_ptr(
                                        argument,
                                        &mut disqualified_roots,
                                        disqualified_places,
                                        &mut disqualify_all_structural_params,
                                    );
                                    let argument_place = binding.semantic.argument.place;
                                    if !disqualified_places.contains(&argument_place) {
                                        disqualified_places.push(argument_place);
                                    }
                                }
                            }
                            SelectedStructuralTransport::ScalarReference {
                                base,
                                destination,
                                ..
                            }
                            | SelectedStructuralTransport::Address {
                                base, destination, ..
                            } => {
                                disqualified_roots.insert(LicmPtrRoot::Local(destination));
                                if let Some(place) = destination.structural_place()
                                    && !disqualified_places.contains(&place)
                                {
                                    disqualified_places.push(place);
                                }
                                if target_in_loop {
                                    match base {
                                        SelectedAddressBase::Local(slot) => {
                                            disqualified_roots.insert(LicmPtrRoot::Local(slot));
                                            if let Some(place) = slot.structural_place()
                                                && !disqualified_places.contains(&place)
                                            {
                                                disqualified_places.push(place);
                                            }
                                        }
                                        SelectedAddressBase::Register(reg) => {
                                            disqualify_edge_ptr(
                                                reg,
                                                &mut disqualified_roots,
                                                disqualified_places,
                                                &mut disqualify_all_structural_params,
                                            );
                                        }
                                    }
                                    let argument_place = binding.semantic.argument.place;
                                    if !disqualified_places.contains(&argument_place) {
                                        disqualified_places.push(argument_place);
                                    }
                                }
                            }
                        }
                    }
                    if target_in_loop && let Some(case) = &succ.structural_case {
                        match case.source {
                            SelectedCaseDispatchSource::Local { slot } => {
                                disqualified_roots.insert(LicmPtrRoot::Local(slot));
                                if let Some(place) = slot.structural_place()
                                    && !disqualified_places.contains(&place)
                                {
                                    disqualified_places.push(place);
                                }
                            }
                            SelectedCaseDispatchSource::Borrowed { pointer, .. } => {
                                disqualify_edge_ptr(
                                    pointer,
                                    &mut disqualified_roots,
                                    disqualified_places,
                                    &mut disqualify_all_structural_params,
                                );
                            }
                        }
                        if let Some(place) = case.source.place()
                            && !disqualified_places.contains(&place)
                        {
                            disqualified_places.push(place);
                        }
                    }
                }
                for (instruction_index, instruction) in
                    function.blocks[block_idx].instructions.iter().enumerate()
                {
                    if is_direct_internal_call(&instruction.kind) {
                        continue;
                    }
                    if let Some((slot, ..)) = direct_frame_access(&instruction.kind) {
                        if let FrameStorageSlotId::Local(local_slot) = slot {
                            disqualified_roots.insert(LicmPtrRoot::Local(local_slot));
                            if let Some(place) = local_slot.structural_place()
                                && !disqualified_places.contains(&place)
                            {
                                disqualified_places.push(place);
                            }
                        }
                        continue;
                    }
                    if memory_access_is_disqualifying_other_op(&instruction.kind) {
                        let mut matched_known_root = false;
                        let mut saw_external_root = false;
                        for operand in &instruction.operands {
                            if let Some(&(root, _)) =
                                loop_ptr_origins.get(&operand.virtual_register)
                            {
                                if matches!(root, LicmPtrRoot::External(_)) {
                                    saw_external_root = true;
                                } else {
                                    disqualified_roots.insert(root);
                                    matched_known_root = true;
                                }
                            }
                        }
                        let recorded_entries =
                            accesses_for_inst(accesses_flat_slice, instruction.id);
                        for &(_, place, role) in recorded_entries {
                            if !disqualified_places.contains(&place) {
                                disqualified_places.push(place);
                            }
                            if let SelectedMemoryAccessRole::ReadLocal { slot }
                            | SelectedMemoryAccessRole::WriteLocal { slot }
                            | SelectedMemoryAccessRole::AddressLocal { slot } = role
                            {
                                disqualified_roots.insert(LicmPtrRoot::Local(slot));
                            }
                        }
                        let is_known_ptr = |vreg: VirtualRegisterId| {
                            loop_ptr_origins
                                .get(&vreg)
                                .is_some_and(|&(root, _)| !matches!(root, LicmPtrRoot::External(_)))
                        };
                        let has_untracked_copy_endpoint =
                            matches!(instruction.kind, SelectedInstructionKind::CopyBytes)
                                && !(instruction.operands.len() >= 2
                                    && is_known_ptr(instruction.operands[0].virtual_register)
                                    && is_known_ptr(instruction.operands[1].virtual_register));
                        if ((!matched_known_root || saw_external_root)
                            && recorded_entries.is_empty())
                            || (has_untracked_copy_endpoint && recorded_entries.len() < 2)
                        {
                            disqualify_all_structural_params = true;
                        }
                        continue;
                    }

                    let load_info = scalar_load_width_and_offset(&instruction.kind);
                    let store_info = scalar_store_width_and_offset(&instruction.kind);
                    if let Some((byte_offset, width)) = load_info.or(store_info) {
                        let is_store = store_info.is_some();
                        if instruction.operands.len() != 2 {
                            record_untracked_access(
                                instruction.id,
                                &mut disqualified_roots,
                                disqualified_places,
                                &mut disqualify_all_structural_params,
                            );
                            continue;
                        }
                        let ptr_vreg = instruction.operands[0].virtual_register;
                        let Some(&(root, base_off)) = loop_ptr_origins
                            .get(&ptr_vreg)
                            .filter(|&&(root, _)| !matches!(root, LicmPtrRoot::External(_)))
                        else {
                            record_untracked_access(
                                instruction.id,
                                &mut disqualified_roots,
                                disqualified_places,
                                &mut disqualify_all_structural_params,
                            );
                            continue;
                        };
                        let value_op = &instruction.operands[1];
                        let expected_value_access = if is_store {
                            RegisterOperandAccess::Use
                        } else {
                            RegisterOperandAccess::Def
                        };
                        if instruction.operands[0].access != RegisterOperandAccess::Use
                            || instruction.operands[0].fixed_view.is_some()
                            || instruction.operands[0].tied_to.is_some()
                            || instruction.operands[0].early_clobber
                            || value_op.access != expected_value_access
                            || value_op.fixed_view.is_some()
                            || value_op.tied_to.is_some()
                            || value_op.early_clobber
                            || !instruction.implicit_uses.is_empty()
                            || !instruction.implicit_defs.is_empty()
                            || !instruction.clobbers.is_empty()
                            || instruction.provenance.has_any_obligations()
                            || !gpr_vregs.contains_key(value_op.virtual_register.0)
                        {
                            disqualified_roots.insert(root);
                            continue;
                        }
                        let Some(total_offset) = base_off.checked_add(byte_offset) else {
                            disqualified_roots.insert(root);
                            continue;
                        };
                        if obligation_mem_insts.contains(instruction.id.0) {
                            disqualified_roots.insert(root);
                            continue;
                        }
                        let root_eligible = match root {
                            LicmPtrRoot::Local(slot) => {
                                !ptr_info.escaped_locals.contains(&slot)
                                    && (total_offset as usize)
                                        .checked_add(usize::from(width))
                                        .is_some_and(|end| end <= slot_size_of(slot))
                            }
                            LicmPtrRoot::StructuralParam { place, access } => {
                                view_places.binary_search(&place).is_err()
                                    && matches!(
                                        access,
                                        StructuralAccess::MutableBorrow | StructuralAccess::Owned
                                    )
                                    && !(access == StructuralAccess::Owned
                                        && ptr_info.escaped_owned_params.contains(&place))
                                    && !(access == StructuralAccess::MutableBorrow
                                        && ptr_info.escaped_mutable_params.contains(&place))
                            }
                            LicmPtrRoot::ReadOnlyStatic { .. }
                            | LicmPtrRoot::ReadOnlyStaticContent { .. }
                            | LicmPtrRoot::Incoming { .. }
                            | LicmPtrRoot::External(_) => false,
                        };
                        if !root_eligible {
                            continue;
                        }
                        if !offset_fits_scalar_encoding(architecture, total_offset, width) {
                            disqualified_roots.insert(root);
                            continue;
                        }
                        let Some(effective_base_ptr) =
                            resolve_root_base_ptr(root, ptr_vreg, base_off)
                        else {
                            disqualified_roots.insert(root);
                            continue;
                        };

                        let key = FieldKey {
                            root,
                            total_offset,
                            width,
                        };
                        let access_id = candidate_accesses.len() as u32;
                        candidate_accesses.push(FieldAccessRef {
                            block_index: block_idx,
                            instruction_index,
                            is_store,
                            next: NO_FIELD_ACCESS,
                        });
                        if let Some(existing) = candidates.iter_mut().find(|cand| cand.key == key) {
                            if is_store {
                                existing.store_count += 1;
                                existing
                                    .store_constraint
                                    .get_or_insert(instruction.constraint);
                            } else {
                                existing.load_count += 1;
                                existing
                                    .load_constraint
                                    .get_or_insert(instruction.constraint);
                            }
                            candidate_accesses[existing.last_access as usize].next = access_id;
                            existing.last_access = access_id;
                        } else {
                            let (access_place, access_role_is_local) =
                                match accesses_for_inst(accesses_flat_slice, instruction.id).last()
                                {
                                    Some(&(
                                        _,
                                        place,
                                        SelectedMemoryAccessRole::ReadLocal { slot },
                                    ))
                                    | Some(&(
                                        _,
                                        place,
                                        SelectedMemoryAccessRole::WriteLocal { slot },
                                    )) => (Some(place), Some(slot)),
                                    Some(&(_, place, _)) => (Some(place), None),
                                    None => (None, None),
                                };
                            candidates.push(FieldCandidate {
                                key,
                                effective_base_ptr,
                                load_count: usize::from(!is_store),
                                store_count: usize::from(is_store),
                                load_constraint: (!is_store).then_some(instruction.constraint),
                                store_constraint: is_store.then_some(instruction.constraint),
                                access_place,
                                access_role_is_local,
                                first_access: access_id,
                                last_access: access_id,
                            });
                        }
                    }
                }
            }

            // Disqualify overlapping fields on the same root.
            let mut overlapping = vec![false; candidates.len()];
            for idx_a in 0..candidates.len() {
                for idx_b in (idx_a + 1)..candidates.len() {
                    if candidates[idx_a].key.root == candidates[idx_b].key.root
                        && ranges_overlap(
                            candidates[idx_a].key.total_offset,
                            candidates[idx_a].key.width,
                            candidates[idx_b].key.total_offset,
                            candidates[idx_b].key.width,
                        )
                    {
                        overlapping[idx_a] = true;
                        overlapping[idx_b] = true;
                    }
                }
            }

            // Filter eligible, profitable candidates.
            let mut viable: Vec<FieldCandidate> = Vec::new();
            for (cand_idx, mut cand) in candidates.into_iter().enumerate() {
                let place_disqualified = match cand.key.root {
                    LicmPtrRoot::StructuralParam { place, .. } => {
                        disqualify_all_structural_params || disqualified_places.contains(&place)
                    }
                    LicmPtrRoot::Local(slot) => slot
                        .structural_place()
                        .is_some_and(|place| disqualified_places.contains(&place)),
                    LicmPtrRoot::ReadOnlyStatic { .. }
                    | LicmPtrRoot::ReadOnlyStaticContent { .. }
                    | LicmPtrRoot::Incoming { .. }
                    | LicmPtrRoot::External(_) => false,
                };
                if overlapping[cand_idx]
                    || disqualified_roots.contains(&cand.key.root)
                    || place_disqualified
                {
                    continue;
                }
                if cand.store_count == 0
                    || (cand.load_count + cand.store_count) < 2 * (body_direct_call_count + 1)
                {
                    continue;
                }
                if cand.load_constraint.is_none() {
                    cand.load_constraint = match cand.key.width {
                        1 => keys.load8,
                        2 => keys.load16,
                        4 => keys.load32,
                        8 => keys.load64,
                        _ => None,
                    };
                }
                if cand.store_constraint.is_none() {
                    cand.store_constraint = keys.store;
                }
                let load_row_ok = cand
                    .load_constraint
                    .and_then(|key| environment.constraint(key))
                    .is_some_and(|row| {
                        row.operands.len() == 2
                            && row.implicit_uses.is_empty()
                            && row.implicit_defs.is_empty()
                            && row.clobbers.is_empty()
                    });
                let store_row_ok = cand
                    .store_constraint
                    .and_then(|key| environment.constraint(key))
                    .is_some_and(|row| {
                        row.operands.len() == 2
                            && row.implicit_uses.is_empty()
                            && row.implicit_defs.is_empty()
                            && row.clobbers.is_empty()
                    });
                if !load_row_ok || !store_row_ok {
                    continue;
                }
                viable.push(cand);
            }

            if viable.is_empty() {
                continue;
            }

            let peak_gpr = pressure_scratch.compute_loop_peak_class_live(
                function,
                LoopPressureInputs {
                    in_loop,
                    ordered: ordered_loop_blocks,
                    succs: &succs,
                    blocks_sorted,
                    block_index_by_id,
                    class_vreg_ordinal: gpr_vregs,
                    num_class_vregs: num_gpr_vregs,
                    block_params_csr,
                },
            );
            // Charge one live GPR per field for the entire loop, even when
            // later copy folding can shorten its lifetime. The machine capacity
            // already excludes reserved units and aliases on this target.
            let gpr_headroom = allocatable_gprs.saturating_sub(peak_gpr.saturating_add(reserve));
            if gpr_headroom == 0 {
                continue;
            }
            viable.sort_by_key(|field| {
                (
                    std::cmp::Reverse(field.load_count + field.store_count),
                    field.key.total_offset,
                    field.key.width,
                )
            });
            viable.truncate(gpr_headroom);
            let selected = viable;
            let num_fields = selected.len();

            let mut next_inst_id = function
                .blocks
                .iter()
                .flat_map(|block| {
                    block
                        .instructions
                        .iter()
                        .map(|instruction| instruction.id.0)
                        .chain(std::iter::once(
                            terminator_instruction(&block.terminator).id.0,
                        ))
                })
                .max()
                .unwrap_or(0)
                .saturating_add(1);
            let first_vreg_id = function
                .virtual_registers
                .iter()
                .map(|vreg| vreg.id.0)
                .max()
                .unwrap_or(0)
                .saturating_add(1);
            let mut next_block_id = function
                .blocks
                .iter()
                .map(|block| block.id.0)
                .max()
                .unwrap_or(0)
                .saturating_add(1);

            // 1. Build preheader entry loads into a staging buffer before mutating
            //    `preheader` so an aborted candidate never leaves partial instructions.
            let mut field_regs: Vec<VirtualRegisterId> = Vec::with_capacity(num_fields);
            let mut new_vregs: Vec<VirtualRegister> = Vec::with_capacity(num_fields);
            let mut preheader_loads: Vec<SelectedInstruction> = Vec::with_capacity(num_fields);
            let mut new_mem_accesses: Vec<SelectedMemoryAccess> = Vec::new();
            let mut deleted_mem_insts = StampSet::new();

            for (field_offset, cand) in selected.iter().enumerate() {
                let load_inst_id = SelectedInstructionId(next_inst_id);
                next_inst_id += 1;
                let field_register = VirtualRegisterId(first_vreg_id + field_offset as u32);
                new_vregs.push(VirtualRegister {
                    id: field_register,
                    scalar_type: u64_scalar_type(),
                    class: gpr64_class,
                    origin: VirtualRegisterOrigin::InstructionScratch {
                        instruction: load_inst_id,
                        operand: 1,
                    },
                    definition_site: None,
                    entry_fixed_view: None,
                });
                let Some(load_inst) = make_scalar_load_instruction(
                    load_inst_id,
                    cand.key.width,
                    cand.key.total_offset,
                    cand.effective_base_ptr,
                    field_register,
                    cand.load_constraint.expect("checked above"),
                    environment,
                ) else {
                    field_regs.clear();
                    break;
                };
                preheader_loads.push(load_inst);
                if let Some(place) = cand.access_place {
                    let role = match cand.access_role_is_local {
                        Some(slot) => SelectedMemoryAccessRole::ReadLocal { slot },
                        None => SelectedMemoryAccessRole::ReadPlace,
                    };
                    new_mem_accesses.push(SelectedMemoryAccess {
                        instruction: load_inst_id,
                        origin: SelectedMemoryAccessOrigin::Block(
                            function.blocks[preheader].source_block(),
                        ),
                        place,
                        byte_offset: cand.key.total_offset,
                        byte_count: u32::from(cand.key.width),
                        role,
                    });
                }
                field_regs.push(field_register);
            }
            if field_regs.len() != num_fields {
                continue;
            }
            function.blocks[preheader]
                .instructions
                .extend(preheader_loads);

            // Build quick lookup from `(block_idx, inst_idx)` to `(field_idx, is_store)`.
            let mut rewrite_map: Vec<Vec<(usize, usize, bool)>> = vec![Vec::new(); cur_num_blocks];
            for (field_index, cand) in selected.iter().enumerate() {
                let mut access_cursor = cand.first_access;
                while access_cursor != NO_FIELD_ACCESS {
                    let access_ref = &candidate_accesses[access_cursor as usize];
                    rewrite_map[access_ref.block_index].push((
                        access_ref.instruction_index,
                        field_index,
                        access_ref.is_store,
                    ));
                    access_cursor = access_ref.next;
                }
            }
            for entries in &mut rewrite_map {
                entries.sort_unstable_by_key(|&(instruction_index, _, _)| instruction_index);
            }

            // 2. Rewrite in-loop loads/stores and flush/reload around direct calls.
            for &block_idx in ordered_loop_blocks {
                let block_has_call = call_blocks.contains(&block_idx);
                if rewrite_map[block_idx].is_empty() && !block_has_call {
                    continue;
                }
                let old_insts = std::mem::take(&mut function.blocks[block_idx].instructions);
                let mut new_insts = Vec::with_capacity(old_insts.len());
                let mut cursor = 0usize;
                let entries = &rewrite_map[block_idx];
                let origin_blk = function.blocks[block_idx].source_block();
                for (instruction_index, instruction) in old_insts.into_iter().enumerate() {
                    if cursor < entries.len() && entries[cursor].0 == instruction_index {
                        let (_, field_index, is_store) = entries[cursor];
                        cursor += 1;
                        deleted_mem_insts.insert(instruction.id.0);
                        let field_register = field_regs[field_index];
                        let width = selected[field_index].key.width;
                        if is_store {
                            let stored_val = instruction.operands[1].virtual_register;
                            new_insts.push(make_copy_or_zext_instruction(
                                instruction.id,
                                width,
                                stored_val,
                                field_register,
                                instruction.provenance,
                                keys.copy_i64,
                                copy_row,
                            ));
                        } else {
                            let destination_vreg = instruction.operands[1].virtual_register;
                            new_insts.push(make_copy_or_zext_instruction(
                                instruction.id,
                                8,
                                field_register,
                                destination_vreg,
                                instruction.provenance,
                                keys.copy_i64,
                                copy_row,
                            ));
                        }
                    } else if is_direct_internal_call(&instruction.kind) {
                        for (field_index, cand) in selected.iter().enumerate() {
                            let store_id = SelectedInstructionId(next_inst_id);
                            next_inst_id += 1;
                            if let Some(store_inst) = make_scalar_store_instruction(
                                store_id,
                                cand.key.width,
                                cand.key.total_offset,
                                cand.effective_base_ptr,
                                field_regs[field_index],
                                cand.store_constraint.expect("checked above"),
                                environment,
                            ) {
                                new_insts.push(store_inst);
                                if let Some(place) = cand.access_place {
                                    let role = match cand.access_role_is_local {
                                        Some(slot) => SelectedMemoryAccessRole::WriteLocal { slot },
                                        None => SelectedMemoryAccessRole::WritePlace,
                                    };
                                    new_mem_accesses.push(SelectedMemoryAccess {
                                        instruction: store_id,
                                        origin: SelectedMemoryAccessOrigin::Block(origin_blk),
                                        place,
                                        byte_offset: cand.key.total_offset,
                                        byte_count: u32::from(cand.key.width),
                                        role,
                                    });
                                }
                            }
                        }
                        new_insts.push(instruction);
                        for (field_index, cand) in selected.iter().enumerate() {
                            let load_id = SelectedInstructionId(next_inst_id);
                            next_inst_id += 1;
                            if let Some(load_inst) = make_scalar_load_instruction(
                                load_id,
                                cand.key.width,
                                cand.key.total_offset,
                                cand.effective_base_ptr,
                                field_regs[field_index],
                                cand.load_constraint.expect("checked above"),
                                environment,
                            ) {
                                new_insts.push(load_inst);
                                if let Some(place) = cand.access_place {
                                    let role = match cand.access_role_is_local {
                                        Some(slot) => SelectedMemoryAccessRole::ReadLocal { slot },
                                        None => SelectedMemoryAccessRole::ReadPlace,
                                    };
                                    new_mem_accesses.push(SelectedMemoryAccess {
                                        instruction: load_id,
                                        origin: SelectedMemoryAccessOrigin::Block(origin_blk),
                                        place,
                                        byte_offset: cand.key.total_offset,
                                        byte_count: u32::from(cand.key.width),
                                        role,
                                    });
                                }
                            }
                        }
                    } else {
                        new_insts.push(instruction);
                    }
                }
                function.blocks[block_idx].instructions = new_insts;
            }

            // 3. Emit exit writebacks for every loop exit.
            let mut new_exit_blocks: Vec<SelectedBlock> = Vec::new();
            let build_writeback_stores = |origin_block: semantic_vocabulary::BlockId,
                                          next_inst_id_ref: &mut u32,
                                          mem_accesses_out: &mut Vec<SelectedMemoryAccess>|
             -> Vec<SelectedInstruction> {
                let mut stores = Vec::with_capacity(num_fields);
                for (field_index, cand) in selected.iter().enumerate() {
                    let store_id = SelectedInstructionId(*next_inst_id_ref);
                    *next_inst_id_ref += 1;
                    if let Some(store_inst) = make_scalar_store_instruction(
                        store_id,
                        cand.key.width,
                        cand.key.total_offset,
                        cand.effective_base_ptr,
                        field_regs[field_index],
                        cand.store_constraint.expect("checked above"),
                        environment,
                    ) {
                        stores.push(store_inst);
                        if let Some(place) = cand.access_place {
                            let role = match cand.access_role_is_local {
                                Some(slot) => SelectedMemoryAccessRole::WriteLocal { slot },
                                None => SelectedMemoryAccessRole::WritePlace,
                            };
                            mem_accesses_out.push(SelectedMemoryAccess {
                                instruction: store_id,
                                origin: SelectedMemoryAccessOrigin::Block(origin_block),
                                place,
                                byte_offset: cand.key.total_offset,
                                byte_count: u32::from(cand.key.width),
                                role,
                            });
                        }
                    }
                }
                stores
            };

            for &block_idx in ordered_loop_blocks {
                match &function.blocks[block_idx].terminator {
                    SelectedTerminator::Return { .. } | SelectedTerminator::TailCall { .. } => {
                        let origin_blk = function.blocks[block_idx].source_block();
                        let stores = build_writeback_stores(
                            origin_blk,
                            &mut next_inst_id,
                            &mut new_mem_accesses,
                        );
                        function.blocks[block_idx].instructions.extend(stores);
                    }
                    SelectedTerminator::Jump { successor, .. } => {
                        let target_idx = lookup_block_pos(
                            &function.blocks,
                            blocks_sorted,
                            block_index_by_id,
                            successor.block,
                        );
                        if let Some(t_idx) = target_idx
                            && !in_loop[t_idx]
                        {
                            let origin_blk = function.blocks[block_idx].source_block();
                            let stores = build_writeback_stores(
                                origin_blk,
                                &mut next_inst_id,
                                &mut new_mem_accesses,
                            );
                            function.blocks[block_idx].instructions.extend(stores);
                        }
                    }
                    SelectedTerminator::EliminateEmpty { .. }
                    | SelectedTerminator::InvokeNoNormal { .. }
                    | SelectedTerminator::OperationInvokeNoNormal { .. }
                    | SelectedTerminator::OperationTrap { .. }
                    | SelectedTerminator::Crash { .. }
                    | SelectedTerminator::PrivilegeExit { .. }
                    | SelectedTerminator::HostedExitProcess { .. } => {}
                    SelectedTerminator::ConditionalBranch { .. }
                    | SelectedTerminator::ConditionalBranchZero { .. }
                    | SelectedTerminator::ConditionalBranchU64LessThan { .. }
                    | SelectedTerminator::ConditionalBranchI64LessThan { .. }
                    | SelectedTerminator::ConditionalBranchU64GreaterOrEqual { .. }
                    | SelectedTerminator::ConditionalBranchI64GreaterOrEqual { .. }
                    | SelectedTerminator::ConditionalBranchU64LessOrEqual { .. }
                    | SelectedTerminator::ConditionalBranchU64GreaterThan { .. } => {
                        let succ_info: Vec<(Option<usize>, bool)> =
                            terminator_successors(&function.blocks[block_idx].terminator)
                                .iter()
                                .map(|edge| {
                                    let target_opt = lookup_block_pos(
                                        &function.blocks,
                                        blocks_sorted,
                                        block_index_by_id,
                                        edge.block,
                                    );
                                    let has_structural_binding =
                                        edge.structural_bindings.iter().any(|binding| {
                                            !matches!(
                                    binding.transport,
                                    selected_instructions::SelectedStructuralTransport::Unused
                                )
                                        });
                                    (target_opt, has_structural_binding)
                                })
                                .collect();
                        let mut prepend_targets: Vec<usize> = Vec::new();
                        let mut split_edges: Vec<(usize, usize)> = Vec::new();
                        for (edge_ord, &(target_opt, has_structural_binding)) in
                            succ_info.iter().enumerate()
                        {
                            if let Some(target_idx) = target_opt
                                && !in_loop[target_idx]
                            {
                                let target_settled = has_settlements
                                    && settled_blocks.contains(function.blocks[target_idx].id.0);
                                if preds.neighbors(target_idx).len() == 1
                                    && target_idx != entry_idx
                                    && !target_settled
                                    && !has_structural_binding
                                    && matches!(
                                        function.blocks[target_idx].origin,
                                        SelectedBlockOrigin::Source(_)
                                    )
                                {
                                    if !prepend_targets.contains(&target_idx) {
                                        prepend_targets.push(target_idx);
                                    }
                                } else {
                                    split_edges.push((edge_ord, target_idx));
                                }
                            }
                        }
                        for target_idx in prepend_targets {
                            let origin_blk = function.blocks[target_idx].source_block();
                            let mut stores = build_writeback_stores(
                                origin_blk,
                                &mut next_inst_id,
                                &mut new_mem_accesses,
                            );
                            let existing =
                                std::mem::take(&mut function.blocks[target_idx].instructions);
                            stores.extend(existing);
                            function.blocks[target_idx].instructions = stores;
                        }
                        for (edge_ord, target_idx) in split_edges {
                            let target_source_block = function.blocks[target_idx].source_block();
                            let wb_block_id = SelectedBlockId(next_block_id);
                            next_block_id += 1;
                            let jump_inst_id = SelectedInstructionId(next_inst_id);
                            next_inst_id += 1;
                            let stores = build_writeback_stores(
                                target_source_block,
                                &mut next_inst_id,
                                &mut new_mem_accesses,
                            );
                            let mut succs_mut = terminator_successors_mut(
                                &mut function.blocks[block_idx].terminator,
                            );
                            let edge = &mut succs_mut[edge_ord];
                            let orig_target = edge.block;
                            let orig_source_target = edge.source_target;
                            let orig_psi_edge = edge
                                .psi_edge
                                .expect("critical exit edge verified to have psi_edge");
                            let orig_bindings = std::mem::take(&mut edge.bindings);
                            let orig_structural_bindings =
                                std::mem::take(&mut edge.structural_bindings);
                            edge.block = wb_block_id;

                            let wb_origin = SelectedBlockOrigin::EdgeTransfer {
                                edge: orig_psi_edge,
                                target: orig_source_target,
                            };
                            let wb_jump = SelectedTerminator::Jump {
                                instruction: SelectedInstruction {
                                    id: jump_inst_id,
                                    kind: SelectedInstructionKind::Jump,
                                    constraint: keys.jump,
                                    operands: Default::default(),
                                    implicit_uses: (jump_row.implicit_uses.as_slice()).into(),
                                    implicit_defs: (jump_row.implicit_defs.as_slice()).into(),
                                    clobbers: (jump_row.clobbers.as_slice()).into(),
                                    provenance: SelectedInstructionProvenance::default(),
                                },
                                successor: SelectedSuccessor {
                                    block: orig_target,
                                    role: SelectedSuccessorRole::EdgeTransferContinuation,
                                    source_target: orig_source_target,
                                    psi_edge: Some(orig_psi_edge),
                                    structural_case: None,
                                    bindings: orig_bindings,
                                    structural_bindings: orig_structural_bindings,
                                    work: Vec::new(),
                                },
                            };
                            new_exit_blocks.push(SelectedBlock {
                                id: wb_block_id,
                                origin: wb_origin,
                                instructions: stores,
                                terminator: wb_jump,
                            });
                        }
                    }
                }
            }

            // 4. Commit new blocks, vregs, and memory_accesses.
            function.blocks.extend(new_exit_blocks);
            function.virtual_registers.extend(new_vregs);
            if !function.memory_accesses.is_empty() || !new_mem_accesses.is_empty() {
                function
                    .memory_accesses
                    .retain(|access| !deleted_mem_insts.contains(access.instruction.0));
                function.memory_accesses.extend(new_mem_accesses);
            }

            for &field_register in &field_regs {
                promoted_field_regs.insert(field_register.0);
            }
            promoted_headers.push(function.blocks[header].id);
            total_changed = true;
            promoted_one_this_pass = true;
            break;
        }

        if !promoted_one_this_pass {
            break;
        }
    }

    total_changed
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::selected_rewrites::vector_promotion::fixtures::*;
    use semantic_vocabulary::{MachineId, StructuralTypeId};
    use target::NativeTarget;
    use target_vocabulary::LegalizedStructuralContract;

    fn promote_fields(target: NativeTarget, defer_stores: bool) -> Vec<u32> {
        let environment =
            register_environment::baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let general = environment.constraint(keys.copy_i64).unwrap().operands[0].class;
        let vector = environment
            .constraint(keys.packed_load_128.unwrap())
            .unwrap()
            .operands[1]
            .class;
        let instruction = |id, kind, key, registers: &[VirtualRegisterId]| {
            let row = environment.constraint(key).unwrap();
            instruction_from_constraint_row(
                SelectedInstructionId(id),
                kind,
                key,
                plain_register_operands(row, registers),
                row,
            )
        };
        let pointer = VirtualRegisterId(0);
        let place = PlaceId::new(1).unwrap();
        let mut registers = vec![structural_parameter_register(
            pointer,
            general,
            u64_scalar_type(),
            place,
            0,
        )];
        let mut body = Vec::new();
        let mut stores = Vec::new();
        for field in 0..16 {
            let byte_offset = field * 8;
            let load_id = field * 3;
            let loaded = VirtualRegisterId(2 * field + 1);
            let updated = VirtualRegisterId(2 * field + 2);
            for (register, id) in [(loaded, load_id), (updated, load_id + 1)] {
                registers.push(scratch_virtual_register(
                    register,
                    general,
                    u64_scalar_type(),
                    SelectedInstructionId(id),
                    1,
                ));
            }
            body.push(instruction(
                load_id,
                SelectedInstructionKind::Load64 { byte_offset },
                keys.load64.unwrap(),
                &[pointer, loaded],
            ));
            body.push(instruction(
                load_id + 1,
                SelectedInstructionKind::WrappingAddI64Immediate { offset: 1 },
                keys.add_i64_immediate,
                &[loaded, updated],
            ));
            let store = instruction(
                load_id + 2,
                SelectedInstructionKind::Store {
                    byte_offset,
                    byte_size: 8,
                },
                keys.store.unwrap(),
                &[pointer, updated],
            );
            if defer_stores {
                stores.push(store);
            } else {
                body.push(store);
            }
        }
        body.extend(stores);
        // The last field is hottest. Even a constrained bank should select it first.
        let condition = VirtualRegisterId(33);
        registers.push(scratch_virtual_register(
            condition,
            general,
            u64_scalar_type(),
            SelectedInstructionId(48),
            1,
        ));
        body.push(instruction(
            48,
            SelectedInstructionKind::Load64 { byte_offset: 120 },
            keys.load64.unwrap(),
            &[pointer, condition],
        ));
        body.push(instruction(
            49,
            SelectedInstructionKind::CompareI64Zero,
            keys.compare_i64_zero,
            &[condition],
        ));
        let mut contracts = empty_contracts(MachineId::new(1).unwrap(), registers);
        contracts.structural = Some(LegalizedStructuralContract {
            parameters: vec![legalized_structural_parameter(
                place,
                0,
                StructuralTypeId::new(1).unwrap(),
                StructuralAccess::MutableBorrow,
            )]
            .into(),
            result: None,
            structural_types: Default::default(),
            structural_places: Default::default(),
            entry_claims: Default::default(),
            block_entry_claims: Default::default(),
            published_service_ceiling: Default::default(),
        });
        let mut function = SelectedFunction {
            contracts: std::sync::Arc::new(contracts),
            entry_block: SelectedBlockId(0),
            blocks: vec![
                block_from_raw_ids(0, 1, vec![], jump_to(50, keys.jump, 1, 2, 1)),
                block_from_raw_ids(
                    1,
                    2,
                    body,
                    SelectedTerminator::ConditionalBranch {
                        instruction: instruction(
                            51,
                            SelectedInstructionKind::ConditionalBranchNonZero,
                            keys.conditional_branch,
                            &[],
                        ),
                        when_nonzero: successor_from_raw_ids(1, 2, 2),
                        when_zero: successor_from_raw_ids(2, 3, 3),
                    },
                ),
                block_from_raw_ids(
                    2,
                    3,
                    vec![],
                    return_unit_terminator(52, keys.return_unit, 4),
                ),
            ]
            .into(),
        };
        super::super::hoist_loop_invariants(&mut function, &environment, vector, |_| 0, |_| false);
        let promoted: Vec<_> = function.blocks[0]
            .instructions
            .iter()
            .filter_map(|instruction| {
                scalar_load_width_and_offset(&instruction.kind).map(|(offset, _)| offset)
            })
            .collect();
        let stored_offsets = |block: usize| {
            function.blocks[block]
                .instructions
                .iter()
                .filter_map(|instruction| {
                    scalar_store_width_and_offset(&instruction.kind).map(|(offset, _)| offset)
                })
                .collect::<Vec<_>>()
        };
        assert_eq!(stored_offsets(2), promoted);
        let remaining = stored_offsets(1);
        assert_eq!(remaining.len() + promoted.len(), 16);
        assert!(remaining.iter().all(|offset| !promoted.contains(offset)));
        promoted
    }

    #[test]
    fn promotes_sixteen_fields_with_headroom_and_prioritizes_hot_fields_under_pressure() {
        let arm = promote_fields(NativeTarget::macos_arm64(), false);
        assert_eq!(arm.len(), 16);
        let x86 = promote_fields(NativeTarget::linux_x64(), false);
        assert!(x86.len() < arm.len());
        assert_eq!(x86.first(), Some(&120));
    }

    #[test]
    fn simultaneously_live_updates_leave_no_x86_registers_for_promotion() {
        assert!(promote_fields(NativeTarget::linux_x64(), true).is_empty());
    }
}
