// Computes per-function `FunctionAllocationLegality`, with incremental reuse of
// unchanged virtual registers from a prior live-range snapshot.

use register_model::{ValidatedPhysicalRegisterModel, ValidatedRegisterReservationProfile};

use super::{early_clobbers, fixed_views, live_points, view_candidates::CandidateViews};
use crate::{AllocationLegalityError, ValidatedAllocatorAvailability};
use register_homes::{FunctionAllocationLegality, VirtualRegisterAllocationLegality};
use selected_instructions::{ArchitecturalUnitLiveRange, FunctionLiveRanges, LiveRangePoint};

// Finds the earliest live-range point where two snapshots of the same
// architectural unit diverge in either fragments or point actions.
fn first_unit_diff_point(
    left: &ArchitecturalUnitLiveRange,
    right: &ArchitecturalUnitLiveRange,
) -> LiveRangePoint {
    let mut limit = LiveRangePoint(u32::MAX);
    for (a, b) in left.fragments.iter().zip(&right.fragments) {
        if a != b {
            let pt = if a.block == b.block && a.start == b.start {
                a.end.min(b.end)
            } else {
                a.start.min(b.start)
            };
            limit = limit.min(pt);
            break;
        }
    }
    if left.fragments.len() != right.fragments.len() {
        let min_len = left.fragments.len().min(right.fragments.len());
        if let Some(extra) = left
            .fragments
            .get(min_len)
            .or_else(|| right.fragments.get(min_len))
        {
            limit = limit.min(extra.start);
        }
    }
    for (a, b) in left.actions.iter().zip(&right.actions) {
        if a != b {
            limit = limit.min(a.point.min(b.point));
            break;
        }
    }
    if left.actions.len() != right.actions.len() {
        let min_len = left.actions.len().min(right.actions.len());
        if let Some(extra) = left
            .actions
            .get(min_len)
            .or_else(|| right.actions.get(min_len))
        {
            limit = limit.min(extra.point);
        }
    }
    limit
}

// Returns the largest `LiveRangePoint` such that every block domain and
// architectural-unit live range is identical in `previous` and `current` up to
// that point. Any virtual register whose fragments end at or before this limit
// sees the exact same architectural interference as before.
fn unchanged_point_limit(
    previous: &FunctionLiveRanges,
    current: &FunctionLiveRanges,
) -> LiveRangePoint {
    let mut limit = match previous
        .block_domains
        .iter()
        .zip(&current.block_domains)
        .position(|(a, b)| a != b)
    {
        None if previous.block_domains.len() == current.block_domains.len() => {
            LiveRangePoint(u32::MAX)
        }
        Some(0) => return LiveRangePoint(0),
        Some(diff_idx) => current.block_domains[diff_idx - 1].end,
        None => {
            let min_len = previous
                .block_domains
                .len()
                .min(current.block_domains.len());
            if min_len == 0 {
                return LiveRangePoint(0);
            }
            current.block_domains[min_len - 1].end
        }
    };
    let mut i = 0;
    let mut j = 0;
    while i < previous.architectural_units.len() && j < current.architectural_units.len() {
        let left = &previous.architectural_units[i];
        let right = &current.architectural_units[j];
        match left.unit.cmp(&right.unit) {
            std::cmp::Ordering::Equal => {
                if left != right {
                    limit = limit.min(first_unit_diff_point(left, right));
                }
                i += 1;
                j += 1;
            }
            std::cmp::Ordering::Less => {
                if let Some(f) = left.fragments.first() {
                    limit = limit.min(f.start);
                }
                if let Some(a) = left.actions.first() {
                    limit = limit.min(a.point);
                }
                i += 1;
            }
            std::cmp::Ordering::Greater => {
                if let Some(f) = right.fragments.first() {
                    limit = limit.min(f.start);
                }
                if let Some(a) = right.actions.first() {
                    limit = limit.min(a.point);
                }
                j += 1;
            }
        }
    }
    for left in &previous.architectural_units[i..] {
        if let Some(f) = left.fragments.first() {
            limit = limit.min(f.start);
        }
        if let Some(a) = left.actions.first() {
            limit = limit.min(a.point);
        }
    }
    for right in &current.architectural_units[j..] {
        if let Some(f) = right.fragments.first() {
            limit = limit.min(f.start);
        }
        if let Some(a) = right.actions.first() {
            limit = limit.min(a.point);
        }
    }
    limit
}

pub(crate) fn compute_reusing(
    function_index: usize,
    function: &FunctionLiveRanges,
    blocks: &selected_instructions::SelectedBlocks,
    evex_eligible: &[bool],
    availability: &ValidatedAllocatorAvailability,
    physical: &ValidatedPhysicalRegisterModel,
    reservations: &ValidatedRegisterReservationProfile,
    previous: Option<(&FunctionLiveRanges, &FunctionAllocationLegality)>,
) -> Result<FunctionAllocationLegality, AllocationLegalityError> {
    // Reuse is only sound when neither snapshot has early-clobber constraints
    // and the machine/register-count shape matches; otherwise fall back to a
    // full recompute for the function.
    let reuse_state = previous.and_then(|(prev_ranges, prev_legality)| {
        if prev_ranges.machine != function.machine
            || prev_legality.machine != function.machine
            || prev_ranges.virtual_registers.len() != prev_legality.virtual_registers.len()
            || !function.early_clobbers.is_empty()
            || !prev_ranges.early_clobbers.is_empty()
        {
            return None;
        }
        let limit = unchanged_point_limit(prev_ranges, function);
        (limit > LiveRangePoint(0)).then_some((prev_ranges, prev_legality, limit))
    });
    // Allocate boundary cells only on the first unreused register of a class.
    let mut banks: Vec<[Option<Box<CandidateViews>>; 2]> = Vec::new();
    let max_early_reg = function
        .early_clobbers
        .iter()
        .map(|early| early.def_virtual_register.0 as usize)
        .max()
        .unwrap_or(0);
    // Group early-clobber constraints by `def_virtual_register` into a flat CSR
    // table (`early_offsets` / `early_items`) so each virtual register can slice
    // its early clobbers in O(1) without a hash map.
    let (early_offsets, early_items): (
        Vec<usize>,
        Vec<&selected_instructions::EarlyClobberConstraint>,
    ) = if function.early_clobbers.is_empty() {
        (Vec::new(), Vec::new())
    } else {
        let reg_slots = max_early_reg + 1;
        let mut early_counts = vec![0usize; reg_slots];
        for early in &function.early_clobbers {
            early_counts[early.def_virtual_register.0 as usize] += 1;
        }
        let mut offsets = Vec::with_capacity(reg_slots + 1);
        let mut total = 0usize;
        offsets.push(0);
        for &count in &early_counts {
            total += count;
            offsets.push(total);
        }
        let mut items = vec![&function.early_clobbers[0]; total];
        early_counts.copy_from_slice(&offsets[..reg_slots]);
        for early in &function.early_clobbers {
            let reg_slot = early.def_virtual_register.0 as usize;
            let cursor = early_counts[reg_slot];
            items[cursor] = early;
            early_counts[reg_slot] = cursor + 1;
        }
        (offsets, items)
    };
    // The after-point of a direct call can lose every view to ABI clobbers.
    // Retain that exact point for bottom-up IPRA. No view is admitted here.
    let after_direct_call = |block: selected_instructions::SelectedBlockId,
                             point: LiveRangePoint| {
        let index = block.0 as usize;
        let Some(selected) = blocks.get(index).filter(|row| row.id == block) else {
            return false;
        };
        let Some(domain) = function
            .block_domains
            .get(index)
            .filter(|domain| domain.block == block)
        else {
            return false;
        };
        let Some(offset) = point.0.checked_sub(domain.start.0) else {
            return false;
        };
        offset % 2 == 1
            && selected
                .instructions
                .get((offset / 2) as usize)
                .is_some_and(|instruction| instruction.kind.machine_callee().is_some())
    };
    let mut write_points: Vec<LiveRangePoint> = Vec::new();
    let mut boundaries: Vec<LiveRangePoint> = Vec::new();
    let mut register_legality =
        |reg_index: usize,
         register: &selected_instructions::VirtualLiveRange|
         -> Result<VirtualRegisterAllocationLegality, AllocationLegalityError> {
            let class_index = usize::from(register.class.0);
            let prepared = availability.classes.get(class_index).ok_or(
                AllocationLegalityError::UnknownClass {
                    function: function_index,
                    register: register.virtual_register.0,
                    class: register.class.0,
                },
            )?;
            let allow_vl = prepared.requires_vl_check()
                && evex_eligible
                    .get(register.virtual_register.0 as usize)
                    .copied()
                    .unwrap_or(false);
            // Changes to an opcode or its guard need not move an occurrence.
            if let Some((prev_ranges, prev_legality, limit)) = reuse_state
                && !prepared.requires_vl_check()
                && register.fragments.last().is_none_or(|f| f.end <= limit)
                && let Some(prev_reg) = prev_ranges.virtual_registers.get(reg_index)
                && let Some(prev_leg) = prev_legality.virtual_registers.get(reg_index)
                && prev_reg.virtual_register == register.virtual_register
                && prev_reg.class == register.class
                && prev_leg.virtual_register == register.virtual_register
                && prev_leg.class == register.class
                && prev_leg
                    .spans
                    .iter()
                    .all(|span| !span.candidates.is_empty())
                && prev_reg.fragments == register.fragments
                && prev_reg.fixed_constraints == register.fixed_constraints
                && prev_reg.occurrences == register.occurrences
            {
                return Ok(prev_leg.clone());
            }
            let available = availability.unconstrained_views(register.class).ok_or(
                AllocationLegalityError::UnknownClass {
                    function: function_index,
                    register: register.virtual_register.0,
                    class: register.class.0,
                },
            )?;
            let entry_point = register
                .fragments
                .first()
                .map(|fragment| (fragment.block, fragment.start));
            if banks.is_empty() {
                banks.resize_with(availability.classes.len(), || [None, None]);
            }
            let candidates = banks[class_index][usize::from(allow_vl)].get_or_insert_with(|| {
                Box::new(CandidateViews::new(
                    function,
                    prepared.get(allow_vl),
                    physical,
                    reservations,
                ))
            });
            let spans = live_points::compute_with_scratch(
                function_index,
                register,
                available,
                entry_point,
                candidates,
                &after_direct_call,
                &mut write_points,
                &mut boundaries,
            )?;
            let early_reg_slot = register.virtual_register.0 as usize;
            let early_slice = if early_reg_slot + 1 < early_offsets.len() {
                &early_items[early_offsets[early_reg_slot]..early_offsets[early_reg_slot + 1]]
            } else {
                &[][..]
            };
            let early_clobber_points =
                early_clobbers::compute(function_index, early_slice, register, candidates)?;
            let entry_transitions = fixed_views::entry_transitions(register);
            Ok(VirtualRegisterAllocationLegality {
                virtual_register: register.virtual_register,
                class: register.class,
                spans,
                early_clobber_points,
                entry_transitions,
            })
        };
    // A fallible `collect` cannot presize its rows; the register count is known.
    let mut virtual_registers = Vec::with_capacity(function.virtual_registers.len());
    for (reg_index, register) in function.virtual_registers.iter().enumerate() {
        virtual_registers.push(register_legality(reg_index, register)?);
    }
    Ok(FunctionAllocationLegality {
        machine: function.machine,
        virtual_registers,
    })
}

#[cfg(test)]
mod tests {
    use super::compute_reusing;
    use crate::materialize_allocator_availability;
    use register_environment::baseline_target_register_environment;
    use register_homes::AllocatorAvailabilityPolicy;
    use register_model::RegisterOperandAccess;
    use selected_instructions::{
        ArchitecturalUnitLiveRange, BlockPointDomain, FunctionLiveRanges, LiveRangeFragment,
        LiveRangePoint, LivenessPosition, SelectedBlockId, SelectedInstructionId, VirtualLiveRange,
        VirtualOccurrence, VirtualRegisterId,
    };
    use semantic_vocabulary::{BlockId, MachineId};
    use target::NativeTarget;

    #[test]
    fn compute_reusing_recomputes_when_write_occurrence_changes_with_extra_write_units() {
        let env = baseline_target_register_environment(NativeTarget::linux_x64()).unwrap();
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
        let model = env.physical().model();
        let reserved = env.reservations().reserved_units();

        // Pick any allocatable class + view that has an extra write-only unit
        // (e.g., x86-64 32-bit GPR writing the upper half of its 64-bit register
        // or 128-bit XMM writing the upper half of its YMM register).
        let (class_id, target_view_id, extra_write_unit) = model
            .classes
            .iter()
            .find_map(|class| {
                let unconstrained = availability.unconstrained_views(class.id)?;
                class.views.iter().find_map(|&view_id| {
                    if unconstrained.binary_search(&view_id).is_err() {
                        return None;
                    }
                    let view = model.view(view_id)?;
                    if !view.allocatable
                        || view
                            .units
                            .iter()
                            .chain(&view.write_units)
                            .any(|u| reserved.binary_search(u).is_ok())
                    {
                        return None;
                    }
                    let extra = view
                        .write_units
                        .iter()
                        .copied()
                        .find(|u| !view.units.contains(u))?;
                    Some((class.id, view_id, extra))
                })
            })
            .expect("x86-64 register model has a class with extra write units");

        let make_ranges = |access: RegisterOperandAccess| FunctionLiveRanges {
            machine: MachineId::new(1).unwrap(),
            block_domains: vec![BlockPointDomain {
                block: SelectedBlockId(0),
                source_block: BlockId::new(1).unwrap(),
                start: LiveRangePoint(0),
                end: LiveRangePoint(6),
            }],
            virtual_registers: vec![VirtualLiveRange {
                virtual_register: VirtualRegisterId(0),
                class: class_id,
                fragments: vec![LiveRangeFragment {
                    block: SelectedBlockId(0),
                    start: LiveRangePoint(0),
                    end: LiveRangePoint(5),
                }],
                edge_connectors: Vec::new(),
                occurrences: vec![VirtualOccurrence {
                    position: LivenessPosition(1),
                    instruction: SelectedInstructionId(1),
                    operand: 0,
                    point: LiveRangePoint(2),
                    access,
                }],
                fixed_constraints: Vec::new(),
            }],
            architectural_units: vec![ArchitecturalUnitLiveRange {
                unit: extra_write_unit,
                fragments: vec![LiveRangeFragment {
                    block: SelectedBlockId(0),
                    start: LiveRangePoint(2),
                    end: LiveRangePoint(3),
                }],
                edge_connectors: Vec::new(),
                actions: Vec::new(),
            }],
            tied_pairs: Vec::new(),
            edge_transfers: Vec::new(),
            copy_affinities: Vec::new(),
            consecutive_tuples: Vec::new(),
            early_clobbers: Vec::new(),
            interference: Default::default(),
        };

        let prev_ranges = make_ranges(RegisterOperandAccess::Use);
        let prev_legality = compute_reusing(
            0,
            &prev_ranges,
            &selected_instructions::SelectedBlocks::default(),
            &[],
            &availability,
            env.physical(),
            env.reservations(),
            None,
        )
        .unwrap();
        assert!(
            prev_legality.virtual_registers[0]
                .spans
                .iter()
                .find(|s| s.start <= LiveRangePoint(2) && LiveRangePoint(2) < s.end)
                .unwrap()
                .candidates
                .contains(&target_view_id),
            "read-only Use at point 2 must allow view whose extra write unit is active"
        );

        let next_ranges = make_ranges(RegisterOperandAccess::UseDef);
        let fresh = compute_reusing(
            0,
            &next_ranges,
            &selected_instructions::SelectedBlocks::default(),
            &[],
            &availability,
            env.physical(),
            env.reservations(),
            None,
        )
        .unwrap();
        let reused = compute_reusing(
            0,
            &next_ranges,
            &selected_instructions::SelectedBlocks::default(),
            &[],
            &availability,
            env.physical(),
            env.reservations(),
            Some((&prev_ranges, &prev_legality)),
        )
        .unwrap();

        assert_eq!(reused, fresh);
        assert!(
            !reused.virtual_registers[0]
                .spans
                .iter()
                .find(|s| s.start <= LiveRangePoint(2) && LiveRangePoint(2) < s.end)
                .unwrap()
                .candidates
                .contains(&target_view_id),
            "UseDef at point 2 must exclude view whose extra write unit is active"
        );
    }
}
