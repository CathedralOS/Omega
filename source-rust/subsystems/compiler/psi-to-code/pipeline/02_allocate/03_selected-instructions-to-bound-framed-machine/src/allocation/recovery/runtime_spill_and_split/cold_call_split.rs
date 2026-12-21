// Keep call clobbers and temporary pressure on conditional loop paths local to those paths.

use std::sync::Arc;

use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{RegisterOperandAccess, RegisterUnitId};
use selected_instructions::{
    FrameStorageSlotId, FunctionLiveRanges, LiveRangePoint, LocalStorageSlotId, SelectedBlockId,
    SelectedFunction, SelectedInstruction, SelectedInstructionId, SelectedInstructionKind,
    SelectedLocalStorageSlot, SelectedProgram, VirtualRegister, VirtualRegisterId,
    VirtualRegisterOrigin, terminator_successors,
};
use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};

use super::runtime_spill::derivation::{
    SpillAccessConstraints, SpillTransferKind, verify_spill_constraints,
};
use super::runtime_spill::{
    BlockDominance, SpillWidth, StorageDefinition, StoragePosition, next_instruction_id,
    next_register_id, slot::BlockUsePositions, unit_effects,
};
use crate::allocation::ValidatedSelectedAnalysis;
use crate::allocation::assignment::same_home::SameHomeComponents;
use crate::allocation::rewrites::settlement_gaps;

use crate::register_mask::UnitBitSet;

fn is_body_call_with_clobbers(inst: &SelectedInstruction) -> bool {
    !inst.clobbers.is_empty()
        && (inst.kind.call_target().is_some()
            || matches!(
                inst.kind,
                SelectedInstructionKind::NormalizedForeignCall { .. }
            ))
}

/// A conditional block can be bypassed on the way to the latch. Use a structural
/// heuristic because selected successors carry no execution frequencies.
fn conditional_loop_blocks(body: &SelectedFunction, dominance: &BlockDominance) -> Vec<bool> {
    let block_count = body.blocks.len();
    let mut cold = vec![false; block_count];
    if block_count < 2 {
        return cold;
    }
    let mut latches: Vec<usize> = Vec::new();
    let mut backedges: Vec<(usize, usize)> = Vec::new();
    let mut pred_counts = vec![0usize; block_count];
    let mut seen_stamp = vec![0u32; block_count];
    let mut stamp = 0u32;
    for (src_idx, block) in body.blocks.iter().enumerate() {
        stamp += 1;
        let mut is_latch = false;
        for succ in terminator_successors(&block.terminator) {
            if let Some(dst_idx) = body.block_index(succ.block)
                && seen_stamp[dst_idx] != stamp
            {
                seen_stamp[dst_idx] = stamp;
                pred_counts[dst_idx] += 1;
                if dominance.dominates(dst_idx, src_idx) {
                    backedges.push((dst_idx, src_idx));
                    is_latch = true;
                }
            }
        }
        if is_latch {
            latches.push(src_idx);
        }
    }
    if backedges.is_empty() {
        return cold;
    }

    // Build flat CSR predecessor list (`pred_offsets` + `pred_sources`) in 2 allocations.
    let mut pred_offsets = Vec::with_capacity(block_count + 1);
    let mut total_preds = 0usize;
    for &count in &pred_counts {
        pred_offsets.push(total_preds);
        total_preds += count;
    }
    pred_offsets.push(total_preds);
    let mut pred_write = pred_offsets[..block_count].to_vec();
    let mut pred_sources = vec![0usize; total_preds];
    for (src_idx, block) in body.blocks.iter().enumerate() {
        stamp += 1;
        for succ in terminator_successors(&block.terminator) {
            if let Some(dst_idx) = body.block_index(succ.block)
                && seen_stamp[dst_idx] != stamp
            {
                seen_stamp[dst_idx] = stamp;
                let slot = pred_write[dst_idx];
                pred_sources[slot] = src_idx;
                pred_write[dst_idx] = slot + 1;
            }
        }
    }

    if backedges.len() > 1 && !backedges.is_sorted() {
        backedges.sort_unstable();
    }

    let mut in_natural_loop = vec![false; block_count];
    let mut stack: Vec<usize> = Vec::new();
    let mut edge_cursor = 0usize;
    while edge_cursor < backedges.len() {
        let header = backedges[edge_cursor].0;
        stamp += 1;
        seen_stamp[header] = stamp;
        in_natural_loop[header] = true;
        while edge_cursor < backedges.len() && backedges[edge_cursor].0 == header {
            let latch = backedges[edge_cursor].1;
            edge_cursor += 1;
            if seen_stamp[latch] != stamp {
                seen_stamp[latch] = stamp;
                in_natural_loop[latch] = true;
                stack.push(latch);
            }
        }
        while let Some(node) = stack.pop() {
            let pred_range = pred_offsets[node]..pred_offsets[node + 1];
            for &pred in &pred_sources[pred_range] {
                if seen_stamp[pred] != stamp {
                    seen_stamp[pred] = stamp;
                    in_natural_loop[pred] = true;
                    stack.push(pred);
                }
            }
        }
    }

    for (pos, block) in body.blocks.iter().enumerate() {
        if block.instructions.is_empty() {
            continue;
        }
        // A conditional error exit can consume loop values after a call
        // without reaching the latch. Require a private exit directly from
        // the loop so a shared continuation cannot be mistaken for cold code.
        let private_exit = || {
            let [predecessor] = &pred_sources[pred_offsets[pos]..pred_offsets[pos + 1]] else {
                return false;
            };
            in_natural_loop[*predecessor]
                && terminator_successors(&block.terminator).is_empty()
                && terminator_successors(&body.blocks[*predecessor].terminator)
                    .into_iter()
                    .any(|edge| {
                        body.block_index(edge.block)
                            .is_some_and(|index| in_natural_loop[index])
                    })
        };
        if !in_natural_loop[pos] && !private_exit() {
            continue;
        }
        if latches.iter().any(|&latch| dominance.dominates(pos, latch)) {
            continue;
        }
        cold[pos] = true;
    }
    cold
}

struct CallSiteInfo<'a> {
    block_idx: usize,
    block_id: SelectedBlockId,
    inst_idx: usize,
    after_point: LiveRangePoint, // Point immediately after the call (`block_start + 2*inst_idx + 1`).
    is_cold: bool, // True when `block_idx` is a conditional cold call block in a natural loop.
    clobbers: &'a [RegisterUnitId],
    inst: &'a SelectedInstruction,
}

fn clobbers_intersect_class(clobbers: &[RegisterUnitId], class_units: &UnitBitSet) -> bool {
    clobbers.iter().any(|&unit| class_units.contains(unit))
}

fn is_live_across_call(
    range: &selected_instructions::VirtualLiveRange,
    block_id: SelectedBlockId,
    after_point: LiveRangePoint,
    inst: &SelectedInstruction,
    reg: VirtualRegisterId,
) -> bool {
    let defines_reg = inst.operands.iter().any(|op| {
        op.virtual_register == reg
            && matches!(
                op.access,
                RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
            )
    });
    if defines_reg {
        return false;
    }
    range
        .fragments
        .iter()
        .any(|f| f.block == block_id && f.start <= after_point && after_point < f.end)
}

fn build_block_call_intervals(
    block: &selected_instructions::SelectedBlock,
    call_indices: &[usize],
    reg: VirtualRegisterId,
) -> Option<Vec<(usize, usize)>> {
    let mut intervals: Vec<(usize, usize)> = Vec::new();
    for &call_idx in call_indices {
        let call_inst = &block.instructions[call_idx];
        // Never split around a call that defines `reg` or pins `reg` to a fixed view.
        if call_inst.operands.iter().any(|op| {
            op.virtual_register == reg
                && (op.fixed_view.is_some()
                    || matches!(
                        op.access,
                        RegisterOperandAccess::Def | RegisterOperandAccess::UseDef
                    ))
        }) {
            return None;
        }
        if let Some(last) = intervals.last_mut() {
            // Merge adjacent calls in the same cold block if no instruction
            // strictly between `last.1` and `call_idx` (nor `call_idx` itself)
            // touches `reg`.
            let touched_between = block.instructions[(last.1 + 1)..=call_idx]
                .iter()
                .any(|inst| inst.operands.iter().any(|op| op.virtual_register == reg));
            if !touched_between {
                last.1 = call_idx;
                continue;
            }
        }
        intervals.push((call_idx, call_idx));
    }
    (!intervals.is_empty()).then_some(intervals)
}

fn spill_width_for_register(vreg: &VirtualRegister) -> Option<SpillWidth> {
    match vreg.scalar_type {
        ScalarType::Integer(int) => match int.bits() {
            Some(8 | 16 | 32 | 64) => Some(SpillWidth::Word),
            Some(128) => Some(SpillWidth::Packed128),
            Some(256) => Some(SpillWidth::Packed256),
            Some(512) => Some(SpillWidth::Packed512),
            _ => None,
        },
        ScalarType::IeeeFloat(_) | ScalarType::BooleanBits(_) => Some(SpillWidth::Word),
        ScalarType::Callable(_) => None,
    }
}

fn address_scalar_type() -> ScalarType {
    ScalarType::Integer(
        IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 address scalar type is valid"),
    )
}

fn direct_frame_operands(
    inst_id: SelectedInstructionId,
    victim: VirtualRegisterId,
    row: &register_model::RegisterInstructionConstraint,
    addr_ty: ScalarType,
    next_reg: &mut u32,
    new_vregs: &mut Vec<VirtualRegister>,
) -> Option<([VirtualRegisterId; 2], usize)> {
    let mut vregs = [victim, victim];
    let mut len = 1usize;
    if let Some(scratch_op) = row.operands.get(1) {
        let scratch_id = VirtualRegisterId(*next_reg);
        *next_reg = next_reg.checked_add(1)?;
        new_vregs.push(VirtualRegister {
            id: scratch_id,
            scalar_type: addr_ty,
            class: scratch_op.class,
            origin: VirtualRegisterOrigin::InstructionScratch {
                instruction: inst_id,
                operand: scratch_op.operand,
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        vregs[1] = scratch_id;
        len = 2;
    }
    Some((vregs, len))
}

fn emit_cold_store(
    constraints: &SpillAccessConstraints<'_>,
    slot: LocalStorageSlotId,
    victim: VirtualRegisterId,
    next_inst: &mut u32,
    next_reg: &mut u32,
    new_vregs: &mut Vec<VirtualRegister>,
    out_insts: &mut Vec<SelectedInstruction>,
) -> Option<()> {
    let frame_slot = FrameStorageSlotId::Local(slot);
    let addr_ty = address_scalar_type();
    match constraints.transfer_kind {
        SpillTransferKind::GprWordDirectFrame | SpillTransferKind::GprWordIndirectLoad => {
            let store_id = SelectedInstructionId(*next_inst);
            *next_inst = next_inst.checked_add(1)?;
            let (vregs, vreg_len) = direct_frame_operands(
                store_id,
                victim,
                constraints.store,
                addr_ty,
                next_reg,
                new_vregs,
            )?;
            out_insts.push(crate::allocation::rewrites::instruction(
                store_id,
                SelectedInstructionKind::Store64 {
                    slot: frame_slot,
                    byte_offset: 0,
                },
                constraints.store,
                &vregs[..vreg_len],
            ));
        }
        SpillTransferKind::FloatWordDirectFrame => {
            let store_id = SelectedInstructionId(*next_inst);
            *next_inst = next_inst.checked_add(1)?;
            let (vregs, vreg_len) = direct_frame_operands(
                store_id,
                victim,
                constraints.store,
                addr_ty,
                next_reg,
                new_vregs,
            )?;
            out_insts.push(crate::allocation::rewrites::instruction(
                store_id,
                SelectedInstructionKind::StoreFloat64Frame {
                    slot: frame_slot,
                    byte_offset: 0,
                },
                constraints.store,
                &vregs[..vreg_len],
            ));
        }
        SpillTransferKind::PackedDirectFrame(width) => {
            let store_id = SelectedInstructionId(*next_inst);
            *next_inst = next_inst.checked_add(1)?;
            let (vregs, vreg_len) = direct_frame_operands(
                store_id,
                victim,
                constraints.store,
                addr_ty,
                next_reg,
                new_vregs,
            )?;
            out_insts.push(crate::allocation::rewrites::instruction(
                store_id,
                width.frame_store(frame_slot),
                constraints.store,
                &vregs[..vreg_len],
            ));
        }
        SpillTransferKind::PackedIndirect(width) => {
            let addr_inst_id = SelectedInstructionId(*next_inst);
            *next_inst = next_inst.checked_add(1)?;
            let store_id = SelectedInstructionId(*next_inst);
            *next_inst = next_inst.checked_add(1)?;
            let addr_reg_id = VirtualRegisterId(*next_reg);
            *next_reg = next_reg.checked_add(1)?;
            new_vregs.push(VirtualRegister {
                id: addr_reg_id,
                scalar_type: addr_ty,
                class: constraints.carrier_class,
                origin: VirtualRegisterOrigin::SpillAddress {
                    instruction: addr_inst_id,
                    register: victim,
                },
                definition_site: None,
                entry_fixed_view: None,
            });
            out_insts.push(crate::allocation::rewrites::instruction(
                addr_inst_id,
                SelectedInstructionKind::FrameAddress {
                    slot: frame_slot,
                    byte_offset: 0,
                },
                constraints.address,
                &[addr_reg_id],
            ));
            let kind = width.indirect_store();
            out_insts.push(crate::allocation::rewrites::instruction(
                store_id,
                kind,
                constraints.store,
                &[addr_reg_id, victim],
            ));
        }
        SpillTransferKind::FloatWordCarrierDirectFrame
        | SpillTransferKind::FloatWordCarrierIndirectLoad => return None,
    }
    Some(())
}

fn emit_cold_reload(
    constraints: &SpillAccessConstraints<'_>,
    slot: LocalStorageSlotId,
    victim: VirtualRegisterId,
    next_inst: &mut u32,
    next_reg: &mut u32,
    new_vregs: &mut Vec<VirtualRegister>,
    out_insts: &mut Vec<SelectedInstruction>,
) -> Option<()> {
    let frame_slot = FrameStorageSlotId::Local(slot);
    let addr_ty = address_scalar_type();
    match constraints.transfer_kind {
        SpillTransferKind::GprWordDirectFrame => {
            let load_id = SelectedInstructionId(*next_inst);
            *next_inst = next_inst.checked_add(1)?;
            let (vregs, vreg_len) = direct_frame_operands(
                load_id,
                victim,
                constraints.load,
                addr_ty,
                next_reg,
                new_vregs,
            )?;
            out_insts.push(crate::allocation::rewrites::instruction(
                load_id,
                SelectedInstructionKind::Load64Frame {
                    slot: frame_slot,
                    byte_offset: 0,
                },
                constraints.load,
                &vregs[..vreg_len],
            ));
        }
        SpillTransferKind::GprWordIndirectLoad => {
            let addr_inst_id = SelectedInstructionId(*next_inst);
            *next_inst = next_inst.checked_add(1)?;
            let load_id = SelectedInstructionId(*next_inst);
            *next_inst = next_inst.checked_add(1)?;
            let addr_reg_id = VirtualRegisterId(*next_reg);
            *next_reg = next_reg.checked_add(1)?;
            new_vregs.push(VirtualRegister {
                id: addr_reg_id,
                scalar_type: addr_ty,
                class: constraints.carrier_class,
                origin: VirtualRegisterOrigin::SpillAddress {
                    instruction: addr_inst_id,
                    register: victim,
                },
                definition_site: None,
                entry_fixed_view: None,
            });
            out_insts.push(crate::allocation::rewrites::instruction(
                addr_inst_id,
                SelectedInstructionKind::FrameAddress {
                    slot: frame_slot,
                    byte_offset: 0,
                },
                constraints.address,
                &[addr_reg_id],
            ));
            out_insts.push(crate::allocation::rewrites::instruction(
                load_id,
                SelectedInstructionKind::Load64 { byte_offset: 0 },
                constraints.load,
                &[addr_reg_id, victim],
            ));
        }
        SpillTransferKind::FloatWordDirectFrame => {
            let load_id = SelectedInstructionId(*next_inst);
            *next_inst = next_inst.checked_add(1)?;
            let (vregs, vreg_len) = direct_frame_operands(
                load_id,
                victim,
                constraints.load,
                addr_ty,
                next_reg,
                new_vregs,
            )?;
            out_insts.push(crate::allocation::rewrites::instruction(
                load_id,
                SelectedInstructionKind::LoadFloat64Frame {
                    slot: frame_slot,
                    byte_offset: 0,
                },
                constraints.load,
                &vregs[..vreg_len],
            ));
        }
        SpillTransferKind::PackedDirectFrame(width) => {
            let load_id = SelectedInstructionId(*next_inst);
            *next_inst = next_inst.checked_add(1)?;
            let (vregs, vreg_len) = direct_frame_operands(
                load_id,
                victim,
                constraints.load,
                addr_ty,
                next_reg,
                new_vregs,
            )?;
            out_insts.push(crate::allocation::rewrites::instruction(
                load_id,
                width.frame_load(frame_slot),
                constraints.load,
                &vregs[..vreg_len],
            ));
        }
        SpillTransferKind::PackedIndirect(width) => {
            let addr_inst_id = SelectedInstructionId(*next_inst);
            *next_inst = next_inst.checked_add(1)?;
            let load_id = SelectedInstructionId(*next_inst);
            *next_inst = next_inst.checked_add(1)?;
            let addr_reg_id = VirtualRegisterId(*next_reg);
            *next_reg = next_reg.checked_add(1)?;
            new_vregs.push(VirtualRegister {
                id: addr_reg_id,
                scalar_type: addr_ty,
                class: constraints.carrier_class,
                origin: VirtualRegisterOrigin::SpillAddress {
                    instruction: addr_inst_id,
                    register: victim,
                },
                definition_site: None,
                entry_fixed_view: None,
            });
            out_insts.push(crate::allocation::rewrites::instruction(
                addr_inst_id,
                SelectedInstructionKind::FrameAddress {
                    slot: frame_slot,
                    byte_offset: 0,
                },
                constraints.address,
                &[addr_reg_id],
            ));
            let kind = width.indirect_load();
            out_insts.push(crate::allocation::rewrites::instruction(
                load_id,
                kind,
                constraints.load,
                &[addr_reg_id, victim],
            ));
        }
        SpillTransferKind::FloatWordCarrierDirectFrame
        | SpillTransferKind::FloatWordCarrierIndirectLoad => return None,
    }
    Some(())
}

pub(crate) mod regions;

fn word_capacity(
    environment: &ValidatedTargetRegisterEnvironment,
) -> Option<(register_model::RegisterClassId, usize)> {
    let model = environment.physical().model();
    let reserved = environment.reservations().reserved_units();
    let word = environment
        .constraint(environment.selected_keys().materialize_i64)?
        .operands
        .first()?
        .class;
    let class = model.classes.iter().find(|class| class.id == word)?;
    let capacity = class
        .views
        .iter()
        .filter_map(|id| model.views.iter().find(|view| view.id == *id))
        .filter(|view| {
            view.allocatable
                && view
                    .units
                    .iter()
                    .chain(&view.write_units)
                    .all(|unit| reserved.binary_search(unit).is_err())
        })
        .count();
    Some((word, capacity))
}

/// Half-open fragments let a dying operand and its replacement share a home.
fn peak_pressure(
    function: &SelectedFunction,
    ranges: &FunctionLiveRanges,
    cold: &[bool],
    class: register_model::RegisterClassId,
) -> Vec<usize> {
    let mut changes = vec![Vec::<isize>::new(); cold.len()];
    for range in ranges
        .virtual_registers
        .iter()
        .filter(|range| range.class == class)
    {
        for fragment in &range.fragments {
            let Some(index) = function.block_index(fragment.block) else {
                continue;
            };
            if !cold[index] {
                continue;
            }
            let domain = &ranges.block_domains[index];
            let counts = &mut changes[index];
            if counts.is_empty() {
                counts.resize((domain.end.0 - domain.start.0) as usize + 1, 0);
            }
            counts[(fragment.start.0 - domain.start.0) as usize] += 1;
            counts[(fragment.end.0 - domain.start.0) as usize] -= 1;
        }
    }
    changes
        .into_iter()
        .map(|counts| {
            let mut live = 0;
            counts
                .into_iter()
                .map(|delta| {
                    live += delta;
                    live as usize
                })
                .max()
                .unwrap_or(0)
        })
        .collect()
}

/// Split one candidate around conditional calls or an over-capacity block
/// body. Both forms share the same unit-effect and settlement checks.
pub(crate) fn try_split_cold_call_register(
    source: &impl ValidatedSelectedAnalysis,
    function_index: usize,
    ranges: &FunctionLiveRanges,
    candidates: &[VirtualRegisterId],
    same_home: &SameHomeComponents,
    environment: &ValidatedTargetRegisterEnvironment,
    dominance: &BlockDominance,
) -> Option<(VirtualRegisterId, SelectedProgram)> {
    if candidates.is_empty() {
        return None;
    }
    let plan = source.selected_plan();
    let func = plan.functions.get(function_index)?;
    let cold_blocks = conditional_loop_blocks(func, dominance);
    if !cold_blocks.iter().any(|&b| b) {
        return None;
    }

    // Collect all body call sites with clobbers across the function.
    let mut call_sites: Vec<CallSiteInfo<'_>> = Vec::new();
    for (block_idx, sb) in func.blocks.iter().enumerate() {
        let domain = ranges.block_domains.get(block_idx)?;
        if domain.block != sb.id {
            return None;
        }
        let expected_len = (sb.instructions.len() as u32)
            .checked_add(1)
            .and_then(|n| n.checked_mul(2));
        if expected_len.and_then(|n| domain.start.0.checked_add(n)) != Some(domain.end.0) {
            return None;
        }
        let is_cold = cold_blocks[block_idx];
        for (inst_idx, inst) in sb.instructions.iter().enumerate() {
            if is_body_call_with_clobbers(inst) {
                let after_point = LiveRangePoint(domain.start.0 + (inst_idx as u32) * 2 + 1);
                call_sites.push(CallSiteInfo {
                    block_idx,
                    block_id: sb.id,
                    inst_idx,
                    after_point,
                    is_cold,
                    clobbers: &inst.clobbers,
                    inst,
                });
            }
        }
    }

    // Precompute allocatable units per register class in a dense Vec indexed by class ID.
    let model = environment.physical().model();
    let reserved = environment.reservations().reserved_units();
    let max_class_id = model
        .classes
        .iter()
        .map(|c| usize::from(c.id.0))
        .max()
        .unwrap_or(0);
    let (word_class, capacity) = word_capacity(environment)?;
    let mut class_units: Vec<Option<UnitBitSet>> = vec![None; max_class_id + 1];
    for class in &model.classes {
        let mut units = UnitBitSet::default();
        for &view_id in &class.views {
            if let Some(view) = model
                .views
                .get(usize::from(view_id.0))
                .filter(|view| view.id == view_id)
                .or_else(|| model.views.iter().find(|view| view.id == view_id))
                && view.allocatable
                && view
                    .units
                    .iter()
                    .chain(&view.write_units)
                    .all(|u| reserved.binary_search(u).is_err())
            {
                units.extend_slice(&view.units);
                units.extend_slice(&view.write_units);
            }
        }
        class_units[usize::from(class.id.0)] = Some(units);
    }

    let pressure = peak_pressure(func, ranges, &cold_blocks, word_class)
        .into_iter()
        .map(|peak| peak > capacity)
        .collect::<Vec<_>>();
    if !pressure.iter().any(|&over| over) && !call_sites.iter().any(|site| site.is_cold) {
        return None;
    }

    // Index ranges by virtual register ID for O(1) lookup.
    let max_reg_id = func
        .virtual_registers
        .iter()
        .map(|r| r.id.0 as usize)
        .max()
        .unwrap_or(0);
    let mut range_by_reg = vec![u32::MAX; max_reg_id + 1];
    for (idx, r) in ranges.virtual_registers.iter().enumerate() {
        if (r.virtual_register.0 as usize) < range_by_reg.len() {
            range_by_reg[r.virtual_register.0 as usize] = idx as u32;
        }
    }

    let mut block_call_indices: Vec<usize> = Vec::new();
    for &candidate in candidates {
        let Some(vreg) = func.virtual_register(candidate) else {
            continue;
        };
        if vreg.entry_fixed_view.is_some()
            || vreg.origin == VirtualRegisterOrigin::ActivationOwner
            || super::runtime_spill::is_foreign_call_return_transport(func, vreg)
        {
            continue;
        }
        let Some(units) = class_units
            .get(usize::from(vreg.class.0))
            .and_then(Option::as_ref)
        else {
            continue;
        };
        let Some(width) = spill_width_for_register(vreg) else {
            continue;
        };
        let Ok(constraints) = verify_spill_constraints(environment, vreg, width, false) else {
            continue;
        };
        if constraints.bits_conversion.is_some() {
            continue;
        }

        // Verify no member of `candidate`'s same-home component crosses a
        // non-cold call (otherwise splitting only in cold blocks cannot unlock
        // caller-saved registers for this component).
        let component_members = same_home.members_slice(candidate);
        let crosses_non_cold = component_members.iter().any(|&member| {
            let Some(&r_idx) = range_by_reg.get(member.0 as usize) else {
                return false;
            };
            if r_idx == u32::MAX {
                return false;
            }
            let r = &ranges.virtual_registers[r_idx as usize];
            call_sites.iter().any(|site| {
                !site.is_cold
                    && clobbers_intersect_class(site.clobbers, units)
                    && is_live_across_call(r, site.block_id, site.after_point, site.inst, member)
            })
        });
        if crosses_non_cold {
            continue;
        }

        let Some(&cand_r_idx) = range_by_reg.get(candidate.0 as usize) else {
            continue;
        };
        if cand_r_idx == u32::MAX {
            continue;
        }
        let cand_range = &ranges.virtual_registers[cand_r_idx as usize];

        // Stream cold-block calls crossed by `candidate` directly into per-block
        // save/reload intervals (`call_sites` is strictly ascending by `(block_idx, inst_idx)`).
        let mut intervals_by_block: Vec<(usize, Vec<(usize, usize)>)> = Vec::new();
        let mut current_block_idx: Option<usize> = None;
        block_call_indices.clear();
        let mut valid = true;
        for site in &call_sites {
            if site.is_cold
                && clobbers_intersect_class(site.clobbers, units)
                && is_live_across_call(
                    cand_range,
                    site.block_id,
                    site.after_point,
                    site.inst,
                    candidate,
                )
            {
                if let Some(prev_block) = current_block_idx
                    && prev_block != site.block_idx
                {
                    if let Some(intervals) = build_block_call_intervals(
                        &func.blocks[prev_block],
                        &block_call_indices,
                        candidate,
                    ) {
                        intervals_by_block.push((prev_block, intervals));
                    } else {
                        valid = false;
                        break;
                    }
                    block_call_indices.clear();
                }
                current_block_idx = Some(site.block_idx);
                block_call_indices.push(site.inst_idx);
            }
        }
        if valid && let Some(last_block) = current_block_idx {
            if let Some(intervals) =
                build_block_call_intervals(&func.blocks[last_block], &block_call_indices, candidate)
            {
                intervals_by_block.push((last_block, intervals));
            } else {
                valid = false;
            }
        }
        // A full-body split also covers any calls in that body. Never hide
        // an operand or overwrite a definition with the saved entry value.
        if valid && vreg.class == word_class {
            for fragment in &cand_range.fragments {
                let block_index = func.block_index(fragment.block)?;
                if !pressure[block_index] {
                    continue;
                }
                let domain = &ranges.block_domains[block_index];
                let block = &func.blocks[block_index];
                if fragment.start != domain.start
                    || fragment.end != domain.end
                    || block.instructions.iter().any(|instruction| {
                        instruction
                            .operands
                            .iter()
                            .any(|operand| operand.virtual_register == candidate)
                    })
                {
                    continue;
                }
                let interval = vec![(0, block.instructions.len() - 1)];
                if let Some((_, intervals)) = intervals_by_block
                    .iter_mut()
                    .find(|(index, _)| *index == block_index)
                {
                    *intervals = interval;
                } else {
                    intervals_by_block.push((block_index, interval));
                }
            }
        }
        if !valid || intervals_by_block.is_empty() {
            continue;
        }

        // Verify that inserted spill stores (before each interval's `start`) and
        // reloads (after each interval's `end`) never clobber live physical
        // register units such as x86-64 condition flags.
        let store_uses_address = matches!(
            constraints.transfer_kind,
            SpillTransferKind::PackedIndirect(_)
        );
        let reload_uses_address = matches!(
            constraints.transfer_kind,
            SpillTransferKind::GprWordIndirectLoad | SpillTransferKind::PackedIndirect(_)
        );
        let mut before_call_clobbers: Vec<RegisterUnitId> = constraints
            .store
            .clobbers
            .iter()
            .chain(&constraints.store.implicit_defs)
            .copied()
            .collect();
        if store_uses_address {
            before_call_clobbers.extend(
                constraints
                    .address
                    .clobbers
                    .iter()
                    .chain(&constraints.address.implicit_defs)
                    .copied(),
            );
        }
        let mut after_call_clobbers: Vec<RegisterUnitId> = constraints
            .load
            .clobbers
            .iter()
            .chain(&constraints.load.implicit_defs)
            .copied()
            .collect();
        if reload_uses_address {
            after_call_clobbers.extend(
                constraints
                    .address
                    .clobbers
                    .iter()
                    .chain(&constraints.address.implicit_defs)
                    .copied(),
            );
        }
        if !before_call_clobbers.is_empty() || !after_call_clobbers.is_empty() {
            let mut before_call_positions = Vec::new();
            before_call_positions.resize_with(func.blocks.len(), BlockUsePositions::default);
            let mut after_call_positions = Vec::new();
            for &(block_idx, ref intervals) in &intervals_by_block {
                for &(start, end) in intervals {
                    before_call_positions[block_idx].unpinned.push(start);
                    after_call_positions.push(StorageDefinition {
                        block_index: block_idx,
                        position: StoragePosition::AfterInstruction(
                            func.blocks[block_idx].instructions[end].id,
                        ),
                        register: candidate,
                    });
                }
            }
            if unit_effects::preserve_live_units(
                function_index,
                func,
                &after_call_positions,
                &before_call_positions,
                &before_call_clobbers,
                &after_call_clobbers,
            )
            .is_err()
            {
                continue;
            }
        }

        let slot_id = LocalStorageSlotId::Spill {
            register: candidate,
        };
        if func
            .local_storage_slots
            .iter()
            .any(|slot| slot.id == slot_id)
        {
            continue;
        }
        let descriptor = constraints.transfer_kind.descriptor();
        let mut next_inst = next_instruction_id(func)?;
        let mut next_reg = next_register_id(func)?;

        let mut transformed = plan.clone();
        let rewrite_ok = transformed.functions.function_parts_mut(
            function_index,
            |local_storage_slots, virtual_registers, boundary_settlements, blocks| -> Option<()> {
                local_storage_slots.push(SelectedLocalStorageSlot {
                    id: slot_id,
                    byte_size: descriptor.byte_size,
                    alignment: descriptor.alignment,
                });
                let mut added_vregs = Vec::new();
                for (block_idx, intervals) in intervals_by_block {
                    let block = &blocks[block_idx];
                    let block_id = block.id;
                    let carries_settlements =
                        boundary_settlements.iter().any(|s| s.block == block_id);
                    let (mut boundaries, mut positions) =
                        settlement_gaps::gap_tables(carries_settlements, block);
                    let mut new_insts =
                        Vec::with_capacity(block.instructions.len() + intervals.len() * 4);
                    let mut interval_pos = 0usize;
                    for (inst_idx, inst) in block.instructions.iter().enumerate() {
                        settlement_gaps::push_position(
                            &mut boundaries,
                            carries_settlements,
                            new_insts.len(),
                        )?;
                        let is_start = intervals
                            .get(interval_pos)
                            .is_some_and(|&(start, _)| start == inst_idx);
                        if is_start {
                            emit_cold_store(
                                &constraints,
                                slot_id,
                                candidate,
                                &mut next_inst,
                                &mut next_reg,
                                &mut added_vregs,
                                &mut new_insts,
                            )?;
                        }
                        settlement_gaps::push_position(
                            &mut positions,
                            carries_settlements,
                            new_insts.len(),
                        )?;
                        new_insts.push(inst.clone());
                        let is_end = intervals
                            .get(interval_pos)
                            .is_some_and(|&(_, end)| end == inst_idx);
                        if is_end {
                            emit_cold_reload(
                                &constraints,
                                slot_id,
                                candidate,
                                &mut next_inst,
                                &mut next_reg,
                                &mut added_vregs,
                                &mut new_insts,
                            )?;
                            interval_pos += 1;
                        }
                    }
                    settlement_gaps::push_position(
                        &mut boundaries,
                        carries_settlements,
                        new_insts.len(),
                    )?;
                    settlement_gaps::push_position(
                        &mut positions,
                        carries_settlements,
                        new_insts.len(),
                    )?;
                    if carries_settlements {
                        settlement_gaps::remap(
                            boundary_settlements,
                            &boundaries,
                            &positions,
                            block_id,
                        )?;
                    }
                    let terminator = block.terminator.clone();
                    blocks.replace_block_contents(block_idx, new_insts, terminator);
                }
                virtual_registers.extend(added_vregs);
                Some(())
            },
        );
        if rewrite_ok.is_none() {
            continue;
        }
        return Some((
            candidate,
            SelectedProgram {
                plan: Arc::new(transformed),
                optimization_unit: source.optimization_unit_identity(),
                work_schedule: source.work_schedule_identity(),
            },
        ));
    }

    None
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::allocation::assignment::runtime_spill::recovery::recover_single_function;
    use crate::allocation::home_assignment::compute::compute_function;
    use crate::allocation::verify_post_allocation_invariants;
    use optimization_core::{OptimizationUnitIdentity, OptimizationWorkBudget};
    use register_environment::{baseline_target_register_environment, selected_abi_preservation};
    use register_homes::AllocatorAvailabilityPolicy;
    use selected_instruction_analyses::{
        UnsealedRecoveryFacts, analyze_allocation_legality, analyze_live_ranges, analyze_liveness,
        materialize_allocator_availability,
    };
    use selected_instructions::{
        SelectedBlock, SelectedBlockOrigin, SelectedCallTarget, SelectedFunctionContracts,
        SelectedInstructionPlan, SelectedSuccessor, SelectedSuccessorRole, SelectedTerminator,
    };
    use semantic_vocabulary::{
        BlockId, CallableContractId, EdgeId, MachineId, ValueId, WorkScheduleIdentity,
    };
    use target::NativeTarget;
    use terminal_psi::{SemanticFingerprint, TerminalPsiIdentity, VocabularyMarker};

    #[test]
    fn wide_cold_call_transfers_allocate_no_address_registers() {
        let environment = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
        let keys = environment.selected_keys();
        for (width, key) in [
            (SpillWidth::Packed256, keys.packed_load_256_frame),
            (SpillWidth::Packed512, keys.packed_load_512_frame),
        ] {
            let class = environment.constraint(key.unwrap()).unwrap().operands[0].class;
            let mut victim = make_vreg(0, class, 0);
            let bytes = width.slot_shape().0;
            victim.scalar_type = ScalarType::Integer(
                IntegerType::new(IntegerSign::Unsigned, (bytes * 8) as u16).unwrap(),
            );
            let constraints =
                verify_spill_constraints(&environment, &victim, width, false).unwrap();
            let slot = LocalStorageSlotId::Spill {
                register: victim.id,
            };
            let mut next_register = 1;
            let mut next_instruction = 1;
            let mut registers = Vec::new();
            let mut instructions = Vec::new();
            emit_cold_store(
                &constraints,
                slot,
                victim.id,
                &mut next_instruction,
                &mut next_register,
                &mut registers,
                &mut instructions,
            )
            .unwrap();
            emit_cold_reload(
                &constraints,
                slot,
                victim.id,
                &mut next_instruction,
                &mut next_register,
                &mut registers,
                &mut instructions,
            )
            .unwrap();
            assert!(registers.is_empty());
            assert_eq!((next_register, next_instruction), (1, 3));
            assert_eq!(instructions.len(), 2);
            for (index, instruction) in instructions.iter().enumerate() {
                assert_eq!(
                    instruction.kind.direct_frame_access(),
                    Some((
                        FrameStorageSlotId::Local(slot),
                        index == 0,
                        0,
                        bytes as usize
                    ))
                );
                assert_eq!(instruction.operands.len(), 1);
                assert_eq!(instruction.operands[0].virtual_register, victim.id);
            }
        }
    }

    mod phases;

    fn unsigned64() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap())
    }

    fn make_vreg(id: u32, class: register_model::RegisterClassId, inst: u32) -> VirtualRegister {
        VirtualRegister {
            id: VirtualRegisterId(id),
            class,
            scalar_type: unsigned64(),
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(inst),
                source_value: ValueId::new(u64::from(id) + 1).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        }
    }

    fn make_inst(
        id: u32,
        env: &ValidatedTargetRegisterEnvironment,
        key: register_model::RegisterConstraintKey,
        kind: SelectedInstructionKind,
        vregs: &[VirtualRegisterId],
    ) -> SelectedInstruction {
        let row = env.constraint(key).unwrap();
        crate::allocation::rewrites::instruction(SelectedInstructionId(id), kind, row, vregs)
    }

    #[derive(Clone, Copy)]
    enum LoopPath {
        Pressure,
        Rejoin,
        Exit,
        Unconditional,
    }

    /// Keep the same values live across a call or a burst of temporaries.
    fn build_loop(
        target: NativeTarget,
        env: &ValidatedTargetRegisterEnvironment,
        live_count: u32,
        path: LoopPath,
    ) -> SelectedProgram {
        let keys = env.selected_keys();
        let mat_key = keys.materialize_i64;
        let add_key = keys.add_i64;
        let jump_key = keys.jump;
        let branch_key = keys.conditional_branch;
        let call_unit_key = keys.call_unit[0];
        let gpr_class = env.constraint(mat_key).unwrap().operands[0].class;

        let make_succ = |edge_id: u64, block_id: u32| SelectedSuccessor {
            role: SelectedSuccessorRole::Semantic,
            psi_edge: Some(EdgeId::new(edge_id).unwrap()),
            block: SelectedBlockId(block_id),
            source_target: BlockId::new(u64::from(block_id) + 1).unwrap(),
            bindings: Vec::new(),
            structural_bindings: Vec::new(),
            structural_case: None,
            work: Vec::new(),
        };

        let mut next_inst = 0u32;
        let mut next_reg = 0u32;
        let mut vregs = Vec::new();

        // Block 0 (entry): derive `live_count` non-rematerializable runtime
        // loop-carried values from an entry parameter via WrappingAddI64.
        let arg0_view = env.constraint(keys.call_unit[1]).unwrap().operands[0]
            .fixed_view
            .unwrap();
        let seed_id = VirtualRegisterId(next_reg);
        next_reg += 1;
        vregs.push(VirtualRegister {
            id: seed_id,
            class: gpr_class,
            scalar_type: unsigned64(),
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1000).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: Some(arg0_view),
        });
        let copy_key = keys.copy_i64;
        let mut entry_insts = Vec::new();
        let mut live_ids = Vec::new();
        let mut prev_id = seed_id;
        for _ in 0..live_count {
            let copy_id = VirtualRegisterId(next_reg);
            next_reg += 1;
            let copy_inst_id = next_inst;
            next_inst += 1;
            vregs.push(make_vreg(copy_id.0, gpr_class, copy_inst_id));
            entry_insts.push(make_inst(
                copy_inst_id,
                env,
                copy_key,
                SelectedInstructionKind::CopyI64,
                &[prev_id, copy_id],
            ));

            let id = next_reg;
            next_reg += 1;
            let inst_id = next_inst;
            next_inst += 1;
            vregs.push(make_vreg(id, gpr_class, inst_id));
            live_ids.push(VirtualRegisterId(id));
            entry_insts.push(make_inst(
                inst_id,
                env,
                add_key,
                SelectedInstructionKind::WrappingAddI64,
                &[copy_id, seed_id, VirtualRegisterId(id)],
            ));
            prev_id = VirtualRegisterId(id);
        }
        let entry_jmp = make_inst(next_inst, env, jump_key, SelectedInstructionKind::Jump, &[]);
        next_inst += 1;

        // Block 1 (header / hot loop body): uses all `live_ids`, then branches
        // either conditionally to cold_block (2) vs merge_block (3), or
        // unconditionally to call_block (2).
        let mut header_insts = Vec::new();
        for i in 0..live_count {
            let copy_id = VirtualRegisterId(next_reg);
            next_reg += 1;
            let copy_inst_id = next_inst;
            next_inst += 1;
            vregs.push(make_vreg(copy_id.0, gpr_class, copy_inst_id));
            header_insts.push(make_inst(
                copy_inst_id,
                env,
                copy_key,
                SelectedInstructionKind::CopyI64,
                &[live_ids[i as usize], copy_id],
            ));

            let tmp_id = VirtualRegisterId(next_reg);
            next_reg += 1;
            let inst_id = next_inst;
            next_inst += 1;
            vregs.push(make_vreg(tmp_id.0, gpr_class, inst_id));
            header_insts.push(make_inst(
                inst_id,
                env,
                add_key,
                SelectedInstructionKind::WrappingAddI64,
                &[copy_id, live_ids[0], tmp_id],
            ));
        }
        let header_term = if !matches!(path, LoopPath::Unconditional) {
            let cmp = make_inst(
                next_inst,
                env,
                keys.compare_i64_zero,
                SelectedInstructionKind::CompareI64Zero,
                &[live_ids[0]],
            );
            next_inst += 1;
            header_insts.push(cmp);
            let br = make_inst(
                next_inst,
                env,
                branch_key,
                SelectedInstructionKind::ConditionalBranchZero,
                &[],
            );
            next_inst += 1;
            SelectedTerminator::ConditionalBranchZero {
                instruction: br,
                when_zero: make_succ(2, 3),
                when_nonzero: make_succ(3, 2),
            }
        } else {
            let jmp = make_inst(next_inst, env, jump_key, SelectedInstructionKind::Jump, &[]);
            next_inst += 1;
            SelectedTerminator::Jump {
                instruction: jmp,
                successor: make_succ(2, 2),
            }
        };

        // Block 2 (cold_block): indirect call that clobbers all caller-saved GPRs,
        // then either returns or jumps to merge_block (3).
        let call_inst = make_inst(
            next_inst,
            env,
            call_unit_key,
            SelectedInstructionKind::CallUnit {
                target: SelectedCallTarget::Callable {
                    contract: CallableContractId::new(1).unwrap(),
                },
            },
            &[],
        );
        next_inst += 1;

        let cold_jump_id = next_inst;
        if !matches!(path, LoopPath::Exit) {
            next_inst += 1;
        }
        // Use every live value after the call, on the exit or at the latch.
        let mut merge_insts = Vec::new();
        for i in 0..live_count {
            let copy_id = VirtualRegisterId(next_reg);
            next_reg += 1;
            let copy_inst_id = next_inst;
            next_inst += 1;
            vregs.push(make_vreg(copy_id.0, gpr_class, copy_inst_id));
            merge_insts.push(make_inst(
                copy_inst_id,
                env,
                copy_key,
                SelectedInstructionKind::CopyI64,
                &[live_ids[i as usize], copy_id],
            ));

            let tmp_id = VirtualRegisterId(next_reg);
            next_reg += 1;
            let inst_id = next_inst;
            next_inst += 1;
            vregs.push(make_vreg(tmp_id.0, gpr_class, inst_id));
            merge_insts.push(make_inst(
                inst_id,
                env,
                add_key,
                SelectedInstructionKind::WrappingAddI64,
                &[
                    copy_id,
                    live_ids[(i as usize + 1) % (live_count as usize)],
                    tmp_id,
                ],
            ));
        }
        let mut cold_instructions = Vec::new();
        if matches!(path, LoopPath::Pressure) {
            // Five simultaneous arithmetic results in addition to the live-through GPRs.
            let mut results = Vec::new();
            for _ in 0..5 {
                let copy = VirtualRegisterId(next_reg);
                let result = VirtualRegisterId(next_reg + 1);
                next_reg += 2;
                vregs.push(make_vreg(copy.0, gpr_class, next_inst));
                cold_instructions.push(make_inst(
                    next_inst,
                    env,
                    copy_key,
                    SelectedInstructionKind::CopyI64,
                    &[live_ids[0], copy],
                ));
                next_inst += 1;
                vregs.push(make_vreg(result.0, gpr_class, next_inst));
                cold_instructions.push(make_inst(
                    next_inst,
                    env,
                    add_key,
                    SelectedInstructionKind::WrappingAddI64,
                    &[copy, live_ids[1], result],
                ));
                next_inst += 1;
                results.push(result);
            }
            for result in results {
                cold_instructions.push(make_inst(
                    next_inst,
                    env,
                    keys.compare_i64_zero,
                    SelectedInstructionKind::CompareI64Zero,
                    &[result],
                ));
                next_inst += 1;
            }
        } else {
            cold_instructions.push(call_inst);
        }
        let cold_terminator = if matches!(path, LoopPath::Exit) {
            // The error handler consumes the same loop values after the call,
            // but returns directly instead of continuing to the latch.
            cold_instructions.append(&mut merge_insts);
            let return_id = next_inst;
            next_inst += 1;
            SelectedTerminator::Return {
                instruction: make_inst(
                    return_id,
                    env,
                    keys.return_unit,
                    SelectedInstructionKind::ReturnUnit,
                    &[],
                ),
                psi_return_edge: EdgeId::new(4).unwrap(),
            }
        } else {
            SelectedTerminator::Jump {
                instruction: make_inst(
                    cold_jump_id,
                    env,
                    jump_key,
                    SelectedInstructionKind::Jump,
                    &[],
                ),
                successor: make_succ(4, 3),
            }
        };
        let latch_cmp = make_inst(
            next_inst,
            env,
            keys.compare_i64_zero,
            SelectedInstructionKind::CompareI64Zero,
            &[live_ids[0]],
        );
        next_inst += 1;
        merge_insts.push(latch_cmp);
        let latch_br = make_inst(
            next_inst,
            env,
            branch_key,
            SelectedInstructionKind::ConditionalBranchZero,
            &[],
        );
        next_inst += 1;

        // Block 4 (exit): return unit.
        let ret = make_inst(
            next_inst,
            env,
            keys.return_unit,
            SelectedInstructionKind::ReturnUnit,
            &[],
        );

        let blocks = vec![
            SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: entry_insts,
                terminator: SelectedTerminator::Jump {
                    instruction: entry_jmp,
                    successor: make_succ(1, 1),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(1),
                origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                instructions: header_insts,
                terminator: header_term,
            },
            SelectedBlock {
                id: SelectedBlockId(2),
                origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                instructions: cold_instructions,
                terminator: cold_terminator,
            },
            SelectedBlock {
                id: SelectedBlockId(3),
                origin: SelectedBlockOrigin::Source(BlockId::new(4).unwrap()),
                instructions: merge_insts,
                terminator: SelectedTerminator::ConditionalBranchZero {
                    instruction: latch_br,
                    when_zero: make_succ(5, 4),
                    when_nonzero: make_succ(6, 1),
                },
            },
            SelectedBlock {
                id: SelectedBlockId(4),
                origin: SelectedBlockOrigin::Source(BlockId::new(5).unwrap()),
                instructions: Vec::new(),
                terminator: SelectedTerminator::Return {
                    instruction: ret,
                    psi_return_edge: EdgeId::new(7).unwrap(),
                },
            },
        ];

        let machine = MachineId::new(1).unwrap();
        let func = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                structural_block_parameters: Vec::new(),
                machine,
                attachment: None,
                provenance: Default::default(),
                structural: None,
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vregs,
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
            }),
            entry_block: SelectedBlockId(0),
            blocks: blocks.into(),
        };

        SelectedProgram {
            plan: Arc::new(SelectedInstructionPlan {
                contracts: Default::default(),
                psi: TerminalPsiIdentity {
                    vocabulary_marker: VocabularyMarker::CURRENT,
                    program_fingerprint: SemanticFingerprint::from_bytes([9; 32]),
                },
                work_schedule: WorkScheduleIdentity::new(1).unwrap(),
                target,
                entry: machine,
                functions: vec![func].into(),
            }),
            optimization_unit: OptimizationUnitIdentity::from_bytes([5; 32]),
            work_schedule: WorkScheduleIdentity::new(1).unwrap(),
        }
    }

    fn is_spill_instruction(inst: &SelectedInstruction) -> bool {
        matches!(
            inst.kind,
            SelectedInstructionKind::Store64 { .. }
                | SelectedInstructionKind::Load64Frame { .. }
                | SelectedInstructionKind::Load64 { .. }
                | SelectedInstructionKind::FrameAddress { .. }
        )
    }

    #[test]
    fn x64_pressure_split_requires_excess_live_values_and_an_untouched_victim() {
        let target = NativeTarget::linux_x64();
        let environment = baseline_target_register_environment(target).unwrap();
        // Five results plus ten live-through values fill all 15 baseline x64 views.
        // Register 2 is read by the burst, while register 6 passes through.
        for (live_count, victim, expected) in
            [(9, 6, false), (10, 6, false), (11, 6, true), (11, 2, false)]
        {
            let program = build_loop(target, &environment, live_count, LoopPath::Pressure);
            let liveness = analyze_liveness(&program).unwrap();
            let ranges = analyze_live_ranges(&program, &liveness).unwrap();
            let function = &ranges.plan().functions[0];
            let dominance = BlockDominance::of_function(0, &program.plan.functions[0]).unwrap();
            let split = try_split_cold_call_register(
                &program,
                0,
                function,
                &[VirtualRegisterId(victim)],
                &SameHomeComponents::from_ranges(function),
                &environment,
                &dominance,
            );
            assert_eq!(
                split.is_some(),
                expected,
                "live_count={live_count} victim={victim}"
            );
        }
    }

    #[test]
    fn cold_calls_and_temporary_pressure_keep_hot_loop_spill_free() {
        for (target, live_count, path) in [
            (NativeTarget::macos_arm64(), 12u32, LoopPath::Rejoin),
            (NativeTarget::linux_x64(), 8u32, LoopPath::Rejoin),
            (NativeTarget::macos_arm64(), 12u32, LoopPath::Exit),
            (NativeTarget::linux_x64(), 8u32, LoopPath::Exit),
            (NativeTarget::linux_x64(), 12u32, LoopPath::Pressure),
        ] {
            let env = baseline_target_register_environment(target).unwrap();
            let program = build_loop(target, &env, live_count, path);
            let liveness = analyze_liveness(&program).unwrap();
            let ranges = analyze_live_ranges(&program, &liveness).unwrap();
            let availability = materialize_allocator_availability(
                env.identity(),
                env.target(),
                env.physical(),
                env.constraints(),
                env.reservations(),
                &env.allocation_constraint_keys(),
                AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1,
            )
            .unwrap();
            let legality = analyze_allocation_legality(
                &ranges,
                &availability,
                env.identity(),
                env.physical(),
                env.constraints(),
                env.reservations(),
                &env.allocation_constraint_keys(),
            )
            .unwrap();

            // Both call clobbers and excess temporary pressure require recovery.
            let mut pressure = Vec::new();
            let initial_err = compute_function(
                0,
                &legality.plan().functions[0],
                &ranges.plan().functions[0],
                Some(&program.plan.functions[0]),
                env.physical(),
                Some(&mut pressure),
            )
            .unwrap_err();
            pressure.reverse();
            pressure.pop();

            let facts = UnsealedRecoveryFacts::from_validated(&liveness, &ranges, &legality);
            let budget =
                OptimizationWorkBudget::new(1 << 20, 1 << 20, 1 << 30, 1 << 20, 1 << 20).unwrap();

            // Rejoining paths force baseline recovery to spill on the
            // hot path. An exit can also be handled by ordinary splitting.
            if matches!(path, LoopPath::Rejoin | LoopPath::Pressure) {
                let baseline = recover_single_function(
                crate::allocation::assignment::runtime_spill::recovery::SingleFunctionRecoveryInput {
                    function_index: 0,
                    initial_program: program.clone(),
                    initial_facts: facts.clone(),
                    initial_failure: initial_err.clone(),
                    pending_pressure: pressure.clone(),
                    environment: &env,
                    availability: &availability,
                    budget,
                },
            )
            .unwrap();
                let baseline_hot_spills: usize = [1usize, 3usize]
                    .into_iter()
                    .map(|block_idx| {
                        baseline.function.blocks[block_idx]
                            .instructions
                            .iter()
                            .filter(|inst| is_spill_instruction(inst))
                            .count()
                    })
                    .sum();
                assert!(
                    baseline_hot_spills > 0,
                    "{target:?}: empty selection should not run cold-call splitting"
                );
            }
            // Positive twin: explicit ColdCallLiveRangeSplitting keeps hot loop blocks spill-free.
            let recovered = crate::allocation::assignment::runtime_spill::recovery::recover_single_function_with_search(
                crate::allocation::assignment::runtime_spill::recovery::SingleFunctionRecoveryInput {
                    function_index: 0,
                    initial_program: program.clone(),
                    initial_facts: facts,
                    initial_failure: initial_err,
                    pending_pressure: pressure,
                    environment: &env,
                    availability: &availability,
                    budget,
                },
                selected_instruction_analyses::RecoverySearch {
                    cold_call_split: true,
                    ..Default::default()
                },
            )
            .unwrap();

            // 1. Hot loop blocks (header=1 and merge/latch=3) MUST have ZERO
            //    spill/reload instructions!
            for hot_block_idx in [0usize, 1, 3, 4] {
                let spill_count = recovered.function.blocks[hot_block_idx]
                    .instructions
                    .iter()
                    .filter(|inst| is_spill_instruction(inst))
                    .count();
                assert_eq!(
                    spill_count, 0,
                    "{target:?}: hot loop block {hot_block_idx} must have 0 spills/reloads after cold-call splitting"
                );
            }

            // The cold block must bracket the call or the entire temporary burst.
            let cold_insts = &recovered.function.blocks[2].instructions;
            if matches!(path, LoopPath::Pressure) {
                let original = &program.plan.functions[0].blocks[2].instructions;
                let saves = cold_insts
                    .iter()
                    .take_while(|inst| matches!(inst.kind, SelectedInstructionKind::Store64 { .. }))
                    .count();
                assert!(saves > 0);
                assert_eq!(cold_insts.len(), original.len() + 2 * saves);
                assert_eq!(&cold_insts[saves..saves + original.len()], &original[..]);
                assert!(
                    cold_insts[saves + original.len()..]
                        .iter()
                        .all(|inst| matches!(
                            inst.kind,
                            SelectedInstructionKind::Load64Frame { .. }
                        ))
                );
            } else {
                let call_pos = cold_insts
                    .iter()
                    .position(|inst| matches!(inst.kind, SelectedInstructionKind::CallUnit { .. }))
                    .expect("cold block retains CallUnit");
                assert!(
                    cold_insts[..call_pos]
                        .iter()
                        .any(|inst| matches!(inst.kind, SelectedInstructionKind::Store64 { .. })),
                    "{target:?}: cold block must save split register before the call"
                );
                assert!(
                    cold_insts[call_pos + 1..].iter().any(|inst| matches!(
                        inst.kind,
                        SelectedInstructionKind::Load64Frame { .. }
                    )),
                    "{target:?}: cold block must reload split register after the call"
                );
            }
            // Every emitted Store64/Load64Frame must match its constraint operand count
            // (including AArch64's optional second address-scratch operand).
            for inst in cold_insts {
                if matches!(
                    inst.kind,
                    SelectedInstructionKind::Store64 { .. }
                        | SelectedInstructionKind::Load64Frame { .. }
                ) {
                    let row = env
                        .constraint(inst.constraint)
                        .expect("spill instruction constraint exists");
                    assert_eq!(
                        inst.operands.len(),
                        row.operands.len(),
                        "{target:?}: {:?} operand count must match constraint",
                        inst.kind
                    );
                }
            }

            // 3. At least one of the `live_count` hot loop-carried registers
            //    must now live in a caller-saved register!
            let callee_saved: Vec<RegisterUnitId> = selected_abi_preservation(&env)
                .unwrap()
                .convention
                .callee_saved
                .clone();
            let any_caller_saved = (0..live_count).any(|i| {
                let id = 2 + i * 2;
                let view_id = recovered
                    .homes
                    .assignments
                    .iter()
                    .find(|a| a.virtual_register == VirtualRegisterId(id))
                    .unwrap()
                    .view;
                let view = &env.physical().model().views[usize::from(view_id.0)];
                !view.units.iter().all(|u| callee_saved.contains(u))
            });
            assert!(
                any_caller_saved,
                "{target:?}: cold-call split must unlock caller-saved registers for hot loop values"
            );

            // 4. Full post-allocation invariants must pass cleanly.
            let mut final_plan = (*program.plan).clone();
            final_plan.functions = selected_instructions::SelectedFunctions::from_single_shared(
                Arc::clone(&recovered.function),
            );
            let range_plan = selected_instructions::LiveRangePlan {
                selected: Arc::new(final_plan.clone()),
                optimization_unit: program.optimization_unit,
                work_schedule: program.work_schedule,
                target,
                functions: vec![Arc::clone(&recovered.ranges)],
            };
            let home_plan = register_homes::RegisterHomePlan {
                selected: Arc::new(final_plan.clone()),
                register_environment: env.identity(),
                allocator_availability: availability.receipt().identity(),
                functions: vec![recovered.homes],
            };
            verify_post_allocation_invariants(&final_plan, &range_plan, &home_plan, &env)
                .expect("cold-call split must preserve all post-allocation invariants");

            // 5. Every cold-split spill/reload instruction must match its
            //    constraint row's operand count and register declarations
            //    (e.g. AArch64 Store64 requires both value and scratch operands).
            for inst in cold_insts.iter().filter(|inst| is_spill_instruction(inst)) {
                let row = env
                    .constraint(inst.constraint)
                    .expect("spill/reload constraint row must exist");
                assert_eq!(
                    inst.operands.len(),
                    row.operands.len(),
                    "{target:?}: {:?} operand count mismatch against constraint row {:?}",
                    inst.kind,
                    inst.constraint
                );
                for (op, expected) in inst.operands.iter().zip(&row.operands) {
                    assert_eq!(op.operand, expected.operand);
                    assert_eq!(op.access, expected.access);
                    assert_eq!(op.class, expected.class);
                    assert_eq!(op.early_clobber, expected.early_clobber);
                    assert!(
                        recovered
                            .function
                            .virtual_registers
                            .iter()
                            .any(|v| v.id == op.virtual_register && v.class == expected.class),
                        "{target:?}: operand vreg {:?} must be declared with matching class",
                        op.virtual_register
                    );
                }
            }
        }
    }
    #[test]
    fn conditional_loop_exit_with_call_is_cold_but_shared_exit_is_not() {
        let target = NativeTarget::linux_x64();
        let environment = baseline_target_register_environment(target).unwrap();
        let mut program = build_loop(target, &environment, 8, LoopPath::Exit);
        let function = &mut Arc::make_mut(&mut program.plan).functions[0];
        let dominance = BlockDominance::of_function(0, function).unwrap();
        assert_eq!(
            conditional_loop_blocks(function, &dominance),
            [false, false, true, false, false]
        );
        let SelectedTerminator::ConditionalBranchZero { when_zero, .. } =
            &mut function.blocks[3].terminator
        else {
            unreachable!()
        };
        when_zero.block = SelectedBlockId(2);
        let dominance = BlockDominance::of_function(0, function).unwrap();
        assert!(!conditional_loop_blocks(function, &dominance)[2]);
    }

    #[test]
    fn unconditional_call_dominating_latch_is_not_cold_split_on_arm64_and_x86_64() {
        for (target, live_count) in [
            (NativeTarget::macos_arm64(), 12u32),
            (NativeTarget::linux_x64(), 8u32),
        ] {
            let env = baseline_target_register_environment(target).unwrap();
            let program = build_loop(target, &env, live_count, LoopPath::Unconditional);
            let dom = BlockDominance::of_function(0, &program.plan.functions[0]).unwrap();
            let cold = conditional_loop_blocks(&program.plan.functions[0], &dom);
            assert!(
                cold.iter().all(|&c| !c),
                "{target:?}: unconditional call block dominating loop latch must NOT be classified as cold"
            );
        }
    }

    #[test]
    fn cold_call_split_falls_back_to_per_use_spill_when_loop_remains_saturated() {
        // When a loop carries more live GPRs than the entire hardware register
        // file (30 > 27 on AArch64), cold-call splitting on the optimistic pass
        // cannot relieve pressure alone and claims `LocalStorageSlotId::Spill`
        // for split registers. `recover_single_function` must fall back cleanly
        // to the conservative `allow_shared = false` pass without re-running
        // `cold_call_split`, recovering via whole-function `PerUse` spilling.
        let target = NativeTarget::macos_arm64();
        let env = baseline_target_register_environment(target).unwrap();
        let program = build_loop(target, &env, 30, LoopPath::Rejoin);
        recover_and_verify(program, env);
    }

    fn recover_and_verify(
        program: SelectedProgram,
        env: ValidatedTargetRegisterEnvironment,
    ) -> Arc<SelectedFunction> {
        let target = program.plan.target;
        let liveness = analyze_liveness(&program).unwrap();
        let ranges = analyze_live_ranges(&program, &liveness).unwrap();
        let availability = materialize_allocator_availability(
            env.identity(),
            env.target(),
            env.physical(),
            env.constraints(),
            env.reservations(),
            &env.allocation_constraint_keys(),
            AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1,
        )
        .unwrap();
        let legality = analyze_allocation_legality(
            &ranges,
            &availability,
            env.identity(),
            env.physical(),
            env.constraints(),
            env.reservations(),
            &env.allocation_constraint_keys(),
        )
        .unwrap();

        let mut pressure = Vec::new();
        let initial_err = compute_function(
            0,
            &legality.plan().functions[0],
            &ranges.plan().functions[0],
            Some(&program.plan.functions[0]),
            env.physical(),
            Some(&mut pressure),
        )
        .expect_err("fixture must exceed register capacity");
        pressure.reverse();
        pressure.pop();

        let facts = UnsealedRecoveryFacts::from_validated(&liveness, &ranges, &legality);
        let recovered = recover_single_function(
            crate::allocation::assignment::runtime_spill::recovery::SingleFunctionRecoveryInput {
                function_index: 0,
                initial_program: program.clone(),
                initial_facts: facts,
                initial_failure: initial_err,
                pending_pressure: pressure,
                environment: &env,
                availability: &availability,
                budget: OptimizationWorkBudget::new(1 << 20, 1 << 20, 1 << 30, 1 << 20, 1 << 20)
                    .unwrap(),
            },
        )
        .expect("pressure must recover");

        let mut final_plan = (*program.plan).clone();
        final_plan.functions = selected_instructions::SelectedFunctions::from_single_shared(
            Arc::clone(&recovered.function),
        );
        let range_plan = selected_instructions::LiveRangePlan {
            selected: Arc::new(final_plan.clone()),
            optimization_unit: program.optimization_unit,
            work_schedule: program.work_schedule,
            target,
            functions: vec![Arc::clone(&recovered.ranges)],
        };
        let home_plan = register_homes::RegisterHomePlan {
            selected: Arc::new(final_plan.clone()),
            register_environment: env.identity(),
            allocator_availability: availability.receipt().identity(),
            functions: vec![recovered.homes],
        };
        verify_post_allocation_invariants(&final_plan, &range_plan, &home_plan, &env)
            .expect("recovery must preserve all post-allocation invariants");
        recovered.function
    }

    #[test]
    fn cold_call_split_refuses_when_spill_clobbers_flags_live_across_cold_call() {
        let target = NativeTarget::linux_x64();
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let mut program = build_loop(target, &env, 4, LoopPath::Rejoin);

        // Locate the cold call block (block 2) and attach a live flag span across
        // its call by stripping condition flags from the call's clobbers and adding
        // a Compare before + MaterializeBooleanEqual after the call.
        let flags_units = env
            .physical()
            .model()
            .view_named("condition_flags")
            .unwrap()
            .units
            .clone();
        let cmp_row = env.constraint(keys.compare_i64_zero).unwrap();
        let mat_bool_row = env.constraint(keys.materialize_boolean).unwrap();
        let gpr_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;

        let plan = Arc::make_mut(&mut program.plan);
        let func = &mut plan.functions[0];
        let next_inst = next_instruction_id(func).unwrap();
        let next_reg = next_register_id(func).unwrap();
        let flag_vreg = VirtualRegisterId(next_reg);
        Arc::make_mut(&mut func.contracts)
            .virtual_registers
            .push(make_vreg(next_reg, gpr_class, next_inst + 1));
        let cmp_inst = make_inst(
            next_inst,
            &env,
            keys.compare_i64_zero,
            SelectedInstructionKind::CompareI64Zero,
            &[VirtualRegisterId(0)],
        );
        let mut call_inst = func.blocks[2].instructions[0].clone();
        call_inst
            .clobbers
            .retain(|unit| !flags_units.contains(unit));
        assert!(
            !call_inst.clobbers.is_empty(),
            "call must still clobber GPRs"
        );
        let mat_bool_inst = crate::allocation::rewrites::instruction(
            SelectedInstructionId(next_inst + 1),
            SelectedInstructionKind::MaterializeBooleanEqual,
            mat_bool_row,
            &[flag_vreg],
        );
        assert!(
            cmp_row
                .implicit_defs
                .iter()
                .any(|u| flags_units.contains(u))
                && mat_bool_row
                    .implicit_uses
                    .iter()
                    .any(|u| flags_units.contains(u)),
            "x86-64 CompareI64Zero -> MaterializeBooleanEqual must carry live flags"
        );
        let term = func.blocks[2].terminator.clone();
        func.blocks
            .replace_block_contents(2, vec![cmp_inst, call_inst, mat_bool_inst], term);

        let liveness = analyze_liveness(&program).unwrap();
        let ranges = analyze_live_ranges(&program, &liveness).unwrap();
        let dominance = BlockDominance::of_function(0, &program.plan.functions[0]).unwrap();
        let same_home = SameHomeComponents::from_ranges(&ranges.plan().functions[0]);

        assert!(
            try_split_cold_call_register(
                &program,
                0,
                &ranges.plan().functions[0],
                &[VirtualRegisterId(0)],
                &same_home,
                &env,
                &dominance,
            )
            .is_none(),
            "x86-64 cold-call split must refuse when Store64/Load64Frame would clobber live condition flags"
        );
    }
}
