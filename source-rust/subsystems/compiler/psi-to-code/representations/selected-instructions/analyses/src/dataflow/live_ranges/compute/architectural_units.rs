// Builds per-architectural-register-unit live ranges (actions, point fragments, and edge connectors) from implicit uses, defs, and clobbers in a function's liveness.

use super::{
    ArchitecturalUnitAction, ArchitecturalUnitActionKind, ArchitecturalUnitLiveRange,
    LiveRangeEdgeConnector, LiveRangeFragment, LiveRangePoint, LiveRangeSlice, RegisterUnitId,
};
use super::{LiveRangeError, after_point, before_point, connector};
use register_model::RegisterMask;

// Only units beyond the inline mask require slice scans.
#[inline]
pub(super) fn unit_set_low_mask(units: &[RegisterUnitId]) -> (RegisterMask, bool) {
    let mut low_mask = RegisterMask::EMPTY;
    let mut has_high = false;
    for &unit in units {
        if usize::from(unit.0) < RegisterMask::CAPACITY {
            low_mask.set(usize::from(unit.0));
        } else {
            has_high = true;
        }
    }
    (low_mask, has_high)
}

#[inline]
pub(super) fn unit_in_set(
    unit: RegisterUnitId,
    units: &[RegisterUnitId],
    low_mask: RegisterMask,
    has_high: bool,
) -> bool {
    if usize::from(unit.0) < RegisterMask::CAPACITY {
        low_mask.contains(usize::from(unit.0))
    } else {
        has_high && units.contains(&unit)
    }
}

#[inline]
pub(super) fn record_unit_seen(
    unit: RegisterUnitId,
    prefix: &[RegisterUnitId],
    seen_low_mask: &mut RegisterMask,
) -> bool {
    if usize::from(unit.0) < RegisterMask::CAPACITY {
        let index = usize::from(unit.0);
        let fresh = !seen_low_mask.contains(index);
        seen_low_mask.set(index);
        fresh
    } else {
        !prefix.contains(&unit)
    }
}

pub(super) struct ArchitecturalUnitBuilder {
    pub unit: RegisterUnitId,
    pub actions: Vec<ArchitecturalUnitAction>,
    pub fragments: Vec<LiveRangeFragment>,
    pub edge_connectors: Vec<LiveRangeEdgeConnector>,
}

#[inline]
pub(super) fn ensure_unit(
    unit: RegisterUnitId,
    fast_unit_indices: &mut [u32; RegisterMask::CAPACITY],
    high_unit_indices: &mut Vec<u32>,
    rows: &mut Vec<ArchitecturalUnitBuilder>,
    open_unit_end: &mut Vec<u32>,
) -> usize {
    let unit_index = usize::from(unit.0);
    let slot = if unit_index < RegisterMask::CAPACITY {
        &mut fast_unit_indices[unit_index]
    } else {
        let high_idx = unit_index - RegisterMask::CAPACITY;
        if high_idx >= high_unit_indices.len() {
            high_unit_indices.resize(high_idx + 1, u32::MAX);
        }
        &mut high_unit_indices[high_idx]
    };
    if *slot == u32::MAX {
        let new_slot = rows.len();
        *slot = new_slot as u32;
        rows.push(ArchitecturalUnitBuilder {
            unit,
            actions: Vec::new(),
            fragments: Vec::new(),
            edge_connectors: Vec::new(),
        });
        open_unit_end.push(u32::MAX);
        new_slot
    } else {
        *slot as usize
    }
}

#[allow(clippy::type_complexity)]
pub(super) fn architectural_units(
    function_index: usize,
    selected: &selected_instructions::SelectedFunction,
    liveness: &selected_instructions::FunctionLiveness,
) -> Result<
    (
        Vec<ArchitecturalUnitLiveRange>,
        Box<[ArchitecturalUnitAction]>,
        Box<[LiveRangeFragment]>,
        Box<[LiveRangeEdgeConnector]>,
    ),
    LiveRangeError,
> {
    let mut fast_unit_indices = [u32::MAX; RegisterMask::CAPACITY];
    let mut high_unit_indices = Vec::<u32>::new();
    let mut rows = Vec::<ArchitecturalUnitBuilder>::new();
    let mut open_unit_end = Vec::<u32>::new();
    let mut touched_units = Vec::<(usize, usize)>::new();
    let mut unit_effect_indices = Vec::<usize>::new();

    for (block_index, block) in liveness.blocks.iter().enumerate() {
        for &unit in block.unit_live_in.iter().chain(&block.unit_live_out) {
            ensure_unit(
                unit,
                &mut fast_unit_indices,
                &mut high_unit_indices,
                &mut rows,
                &mut open_unit_end,
            );
        }
        let selected_block = selected.blocks.get(block_index).filter(|sb| {
            sb.id == block.block && sb.instructions.len() + 1 == block.instructions.len()
        });
        if let (Some(first), Some(last)) = (block.instructions.first(), block.instructions.last()) {
            let block_start = before_point(function_index, first.position)?.0;
            let block_end = after_point(function_index, last.position)?
                .0
                .checked_add(1)
                .ok_or(LiveRangeError::PointOverflow {
                    function: function_index,
                })?;
            for &unit in &block.unit_live_out {
                let slot = ensure_unit(
                    unit,
                    &mut fast_unit_indices,
                    &mut high_unit_indices,
                    &mut rows,
                    &mut open_unit_end,
                );
                open_unit_end[slot] = block_end;
            }
            unit_effect_indices.clear();
            // When liveness positions are contiguous from `first.position`, we can compute `before`/`after`
            // directly from `inst_idx` and read `SelectedBlock` instructions without per-instruction lookups.
            let dense_selected = selected_block
                .filter(|sb| last.position.0 == first.position.0 + sb.instructions.len() as u32);
            if let Some(sb) = dense_selected {
                let first_pos = first.position.0;
                let term = selected_instructions::terminator_instruction(&sb.terminator);
                let term_idx = sb.instructions.len();
                let mut visit_rev =
                    |inst_idx: usize, sel_inst: &selected_instructions::SelectedInstruction| {
                        let unit_uses = sel_inst.implicit_uses.as_slice();
                        let unit_defs = sel_inst.implicit_defs.as_slice();
                        let unit_clobbers = sel_inst.clobbers.as_slice();
                        if unit_defs.is_empty() && unit_clobbers.is_empty() && unit_uses.is_empty()
                        {
                            return;
                        }
                        unit_effect_indices.push(inst_idx);
                        let after = (first_pos + inst_idx as u32) * 2 + 1;
                        let (unit_uses_mask, unit_uses_has_high) = if unit_uses.is_empty() {
                            (RegisterMask::EMPTY, false)
                        } else {
                            unit_set_low_mask(unit_uses)
                        };
                        for &killed in unit_defs.iter().chain(unit_clobbers) {
                            if unit_uses.is_empty()
                                || !unit_in_set(
                                    killed,
                                    unit_uses,
                                    unit_uses_mask,
                                    unit_uses_has_high,
                                )
                            {
                                let slot = ensure_unit(
                                    killed,
                                    &mut fast_unit_indices,
                                    &mut high_unit_indices,
                                    &mut rows,
                                    &mut open_unit_end,
                                );
                                if open_unit_end[slot] != u32::MAX {
                                    let frags = &mut rows[slot].fragments;
                                    if frags.last().map(|fragment| fragment.block)
                                        != Some(block.block)
                                    {
                                        touched_units.push((slot, frags.len()));
                                    }
                                    frags.push(LiveRangeFragment {
                                        block: block.block,
                                        start: LiveRangePoint(after),
                                        end: LiveRangePoint(open_unit_end[slot]),
                                    });
                                    open_unit_end[slot] = u32::MAX;
                                }
                            }
                        }
                        for &used in unit_uses {
                            let slot = ensure_unit(
                                used,
                                &mut fast_unit_indices,
                                &mut high_unit_indices,
                                &mut rows,
                                &mut open_unit_end,
                            );
                            if open_unit_end[slot] == u32::MAX {
                                open_unit_end[slot] = after;
                            }
                        }
                    };
                visit_rev(term_idx, term);
                for (inst_idx, sel_inst) in sb.instructions.iter().enumerate().rev() {
                    visit_rev(inst_idx, sel_inst);
                }
                for &unit in &block.unit_live_in {
                    let slot = ensure_unit(
                        unit,
                        &mut fast_unit_indices,
                        &mut high_unit_indices,
                        &mut rows,
                        &mut open_unit_end,
                    );
                    if open_unit_end[slot] != u32::MAX {
                        let frags = &mut rows[slot].fragments;
                        if frags.last().map(|fragment| fragment.block) != Some(block.block) {
                            touched_units.push((slot, frags.len()));
                        }
                        frags.push(LiveRangeFragment {
                            block: block.block,
                            start: LiveRangePoint(block_start),
                            end: LiveRangePoint(open_unit_end[slot]),
                        });
                        open_unit_end[slot] = u32::MAX;
                    }
                }
                for (slot, first_frag) in touched_units.drain(..) {
                    rows[slot].fragments[first_frag..].reverse();
                }
                for &inst_idx in unit_effect_indices.iter().rev() {
                    let sel_inst = if inst_idx < term_idx {
                        &sb.instructions[inst_idx]
                    } else {
                        term
                    };
                    let position =
                        selected_instructions::LivenessPosition(first_pos + inst_idx as u32);
                    let before = LiveRangePoint(position.0 * 2);
                    let after = LiveRangePoint(position.0 * 2 + 1);
                    for (kind, values, point) in [
                        (
                            ArchitecturalUnitActionKind::Use,
                            sel_inst.implicit_uses.as_slice(),
                            before,
                        ),
                        (
                            ArchitecturalUnitActionKind::Def,
                            sel_inst.implicit_defs.as_slice(),
                            after,
                        ),
                        (
                            ArchitecturalUnitActionKind::Clobber,
                            sel_inst.clobbers.as_slice(),
                            after,
                        ),
                    ] {
                        let mut seen_low_mask = RegisterMask::EMPTY;
                        for (unit_index, &unit) in values.iter().enumerate() {
                            if !record_unit_seen(unit, &values[..unit_index], &mut seen_low_mask) {
                                continue;
                            }
                            let slot = ensure_unit(
                                unit,
                                &mut fast_unit_indices,
                                &mut high_unit_indices,
                                &mut rows,
                                &mut open_unit_end,
                            );
                            rows[slot].actions.push(ArchitecturalUnitAction {
                                block: block.block,
                                position,
                                point,
                                instruction: sel_inst.id,
                                kind,
                            });
                        }
                    }
                }
            } else {
                for (inst_idx, instruction) in block.instructions.iter().enumerate().rev() {
                    let (unit_uses, unit_defs, unit_clobbers) = if let Some(sb) = selected_block {
                        let sel_inst = if inst_idx < sb.instructions.len() {
                            &sb.instructions[inst_idx]
                        } else {
                            selected_instructions::terminator_instruction(&sb.terminator)
                        };
                        (
                            sel_inst.implicit_uses.as_slice(),
                            sel_inst.implicit_defs.as_slice(),
                            sel_inst.clobbers.as_slice(),
                        )
                    } else {
                        (&[][..], &[][..], &[][..])
                    };
                    if unit_defs.is_empty() && unit_clobbers.is_empty() && unit_uses.is_empty() {
                        continue;
                    }
                    unit_effect_indices.push(inst_idx);
                    let _before = before_point(function_index, instruction.position)?.0;
                    let after = after_point(function_index, instruction.position)?.0;
                    let (unit_uses_mask, unit_uses_has_high) = if unit_uses.is_empty() {
                        (RegisterMask::EMPTY, false)
                    } else {
                        unit_set_low_mask(unit_uses)
                    };
                    for &killed in unit_defs.iter().chain(unit_clobbers) {
                        if unit_uses.is_empty()
                            || !unit_in_set(killed, unit_uses, unit_uses_mask, unit_uses_has_high)
                        {
                            let slot = ensure_unit(
                                killed,
                                &mut fast_unit_indices,
                                &mut high_unit_indices,
                                &mut rows,
                                &mut open_unit_end,
                            );
                            if open_unit_end[slot] != u32::MAX {
                                let frags = &mut rows[slot].fragments;
                                if frags.last().map(|fragment| fragment.block) != Some(block.block)
                                {
                                    touched_units.push((slot, frags.len()));
                                }
                                frags.push(LiveRangeFragment {
                                    block: block.block,
                                    start: LiveRangePoint(after),
                                    end: LiveRangePoint(open_unit_end[slot]),
                                });
                                open_unit_end[slot] = u32::MAX;
                            }
                        }
                    }
                    for &used in unit_uses {
                        let slot = ensure_unit(
                            used,
                            &mut fast_unit_indices,
                            &mut high_unit_indices,
                            &mut rows,
                            &mut open_unit_end,
                        );
                        if open_unit_end[slot] == u32::MAX {
                            open_unit_end[slot] = after;
                        }
                    }
                }
                for &unit in &block.unit_live_in {
                    let slot = ensure_unit(
                        unit,
                        &mut fast_unit_indices,
                        &mut high_unit_indices,
                        &mut rows,
                        &mut open_unit_end,
                    );
                    if open_unit_end[slot] != u32::MAX {
                        let frags = &mut rows[slot].fragments;
                        if frags.last().map(|fragment| fragment.block) != Some(block.block) {
                            touched_units.push((slot, frags.len()));
                        }
                        frags.push(LiveRangeFragment {
                            block: block.block,
                            start: LiveRangePoint(block_start),
                            end: LiveRangePoint(open_unit_end[slot]),
                        });
                        open_unit_end[slot] = u32::MAX;
                    }
                }
                for (slot, first_frag) in touched_units.drain(..) {
                    rows[slot].fragments[first_frag..].reverse();
                }
                for &inst_idx in unit_effect_indices.iter().rev() {
                    let instruction = &block.instructions[inst_idx];
                    let (unit_uses, unit_defs, unit_clobbers) = if let Some(sb) = selected_block {
                        let sel_inst = if inst_idx < sb.instructions.len() {
                            &sb.instructions[inst_idx]
                        } else {
                            selected_instructions::terminator_instruction(&sb.terminator)
                        };
                        (
                            sel_inst.implicit_uses.as_slice(),
                            sel_inst.implicit_defs.as_slice(),
                            sel_inst.clobbers.as_slice(),
                        )
                    } else {
                        (&[][..], &[][..], &[][..])
                    };
                    let before = before_point(function_index, instruction.position)?;
                    let after = after_point(function_index, instruction.position)?;
                    for (kind, values, point) in [
                        (ArchitecturalUnitActionKind::Use, unit_uses, before),
                        (ArchitecturalUnitActionKind::Def, unit_defs, after),
                        (ArchitecturalUnitActionKind::Clobber, unit_clobbers, after),
                    ] {
                        let mut seen_low_mask = RegisterMask::EMPTY;
                        for (unit_index, &unit) in values.iter().enumerate() {
                            if !record_unit_seen(unit, &values[..unit_index], &mut seen_low_mask) {
                                continue;
                            }
                            let slot = ensure_unit(
                                unit,
                                &mut fast_unit_indices,
                                &mut high_unit_indices,
                                &mut rows,
                                &mut open_unit_end,
                            );
                            rows[slot].actions.push(ArchitecturalUnitAction {
                                block: block.block,
                                position: instruction.position,
                                point,
                                instruction: instruction.instruction,
                                kind,
                            });
                        }
                    }
                }
            }
        }
        for edge in &block.successors {
            let mut seen_low_mask = RegisterMask::EMPTY;
            for (unit_index, &unit) in edge.unit_live.iter().enumerate() {
                if !record_unit_seen(unit, &edge.unit_live[..unit_index], &mut seen_low_mask) {
                    continue;
                }
                let slot = ensure_unit(
                    unit,
                    &mut fast_unit_indices,
                    &mut high_unit_indices,
                    &mut rows,
                    &mut open_unit_end,
                );
                rows[slot]
                    .edge_connectors
                    .push(connector(block.block, edge));
            }
        }
    }
    if rows.len() > 1 {
        rows.sort_unstable_by_key(|row| row.unit);
    }
    let total_actions: usize = rows.iter().map(|row| row.actions.len()).sum();
    let total_fragments: usize = rows.iter().map(|row| row.fragments.len()).sum();
    let total_edges: usize = rows.iter().map(|row| row.edge_connectors.len()).sum();
    let mut arch_actions = Vec::with_capacity(total_actions);
    let mut arch_fragments = Vec::with_capacity(total_fragments);
    let mut arch_edge_connectors = Vec::with_capacity(total_edges);
    let mut out = Vec::with_capacity(rows.len());
    for row in rows {
        let act_start = arch_actions.len();
        arch_actions.extend(row.actions);
        let frag_start = arch_fragments.len();
        arch_fragments.extend(row.fragments);
        let edge_start = arch_edge_connectors.len();
        arch_edge_connectors.extend(row.edge_connectors);
        out.push(ArchitecturalUnitLiveRange {
            unit: row.unit,
            actions: LiveRangeSlice::from_parts(act_start, arch_actions.len() - act_start),
            fragments: LiveRangeSlice::from_parts(frag_start, arch_fragments.len() - frag_start),
            edge_connectors: LiveRangeSlice::from_parts(
                edge_start,
                arch_edge_connectors.len() - edge_start,
            ),
        });
    }
    Ok((
        out,
        arch_actions.into_boxed_slice(),
        arch_fragments.into_boxed_slice(),
        arch_edge_connectors.into_boxed_slice(),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn live_range_slots_and_membership_spill_only_beyond_the_inline_domain() {
        let mut units =
            [63, 64, 65, 127, 128, 129, 163, 164, 169, 255, 256, 257].map(RegisterUnitId);
        for _ in 0..units.len() {
            units.rotate_left(1);
            let mut slots = [u32::MAX; RegisterMask::CAPACITY];
            let mut overflow = Vec::new();
            let mut rows = Vec::new();
            let mut ends = Vec::new();
            let mut seen = RegisterMask::EMPTY;
            for (position, &unit) in units.iter().enumerate() {
                let prefix = &units[..=position];
                let (mask, high) = unit_set_low_mask(prefix);
                assert_eq!(high, prefix.iter().any(|unit| unit.0 >= 256));
                for &candidate in &units {
                    assert_eq!(
                        unit_in_set(candidate, prefix, mask, high),
                        prefix.contains(&candidate)
                    );
                }
                assert!(record_unit_seen(unit, &units[..position], &mut seen));
                assert!(!record_unit_seen(unit, prefix, &mut seen));
                assert_eq!(seen, mask);
                for _ in 0..2 {
                    assert_eq!(
                        ensure_unit(unit, &mut slots, &mut overflow, &mut rows, &mut ends),
                        position
                    );
                }
                assert_eq!(overflow.capacity() == 0, !high);
            }
        }
    }
}
