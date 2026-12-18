// Builds per-architectural-register-unit live ranges (actions, point fragments, and edge connectors) from implicit uses, defs, and clobbers in a function's liveness.

use super::{
    ArchitecturalUnitAction, ArchitecturalUnitActionKind, ArchitecturalUnitLiveRange,
    LiveRangeFragment, LiveRangePoint, RegisterUnitId,
};
use super::{LiveRangeError, after_point, before_point, connector};

// Physical unit IDs below 128 fit in a single `u128` bitmask; higher IDs fall back to linear slice scans.
#[inline]
pub(super) fn unit_set_low_mask(units: &[RegisterUnitId]) -> (u128, bool) {
    let mut low_mask = 0u128;
    let mut has_high = false;
    for &unit in units {
        if usize::from(unit.0) < 128 {
            low_mask |= 1u128 << unit.0;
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
    low_mask: u128,
    has_high: bool,
) -> bool {
    if usize::from(unit.0) < 128 {
        (low_mask & (1u128 << unit.0)) != 0
    } else {
        has_high && units.contains(&unit)
    }
}

#[inline]
pub(super) fn record_unit_seen(
    unit: RegisterUnitId,
    prefix: &[RegisterUnitId],
    seen_low_mask: &mut u128,
) -> bool {
    if usize::from(unit.0) < 128 {
        let bit = 1u128 << unit.0;
        if (*seen_low_mask & bit) != 0 {
            return false;
        }
        *seen_low_mask |= bit;
        true
    } else {
        !prefix.contains(&unit)
    }
}

pub(super) fn architectural_units(
    function_index: usize,
    selected: &selected_instructions::SelectedFunction,
    liveness: &selected_instructions::FunctionLiveness,
) -> Result<Vec<ArchitecturalUnitLiveRange>, LiveRangeError> {
    let mut fast_unit_indices = [u32::MAX; 128];
    let mut high_unit_indices = Vec::<u32>::new();
    let mut rows = Vec::<ArchitecturalUnitLiveRange>::new();
    let mut open_unit_end = Vec::<u32>::new();
    let mut touched_units = Vec::<(usize, usize)>::new();
    let mut unit_effect_indices = Vec::<usize>::new();

    #[inline]
    fn ensure_unit(
        unit: RegisterUnitId,
        fast_unit_indices: &mut [u32; 128],
        high_unit_indices: &mut Vec<u32>,
        rows: &mut Vec<ArchitecturalUnitLiveRange>,
        open_unit_end: &mut Vec<u32>,
    ) -> usize {
        let idx = usize::from(unit.0);
        let slot = if idx < 128 {
            &mut fast_unit_indices[idx]
        } else {
            let high_idx = idx - 128;
            if high_idx >= high_unit_indices.len() {
                high_unit_indices.resize(high_idx + 1, u32::MAX);
            }
            &mut high_unit_indices[high_idx]
        };
        if *slot == u32::MAX {
            let new_slot = rows.len();
            *slot = new_slot as u32;
            rows.push(ArchitecturalUnitLiveRange {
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
                            (0u128, false)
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
                                    if frags.last().map(|f| f.block) != Some(block.block) {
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
                        if frags.last().map(|f| f.block) != Some(block.block) {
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
                    let pos = selected_instructions::LivenessPosition(first_pos + inst_idx as u32);
                    let before = LiveRangePoint(pos.0 * 2);
                    let after = LiveRangePoint(pos.0 * 2 + 1);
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
                        let mut seen_low_mask = 0u128;
                        for (idx, &unit) in values.iter().enumerate() {
                            if !record_unit_seen(unit, &values[..idx], &mut seen_low_mask) {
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
                                position: pos,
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
                        (0u128, false)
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
                                if frags.last().map(|f| f.block) != Some(block.block) {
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
                        if frags.last().map(|f| f.block) != Some(block.block) {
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
                        let mut seen_low_mask = 0u128;
                        for (idx, &unit) in values.iter().enumerate() {
                            if !record_unit_seen(unit, &values[..idx], &mut seen_low_mask) {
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
            let mut seen_low_mask = 0u128;
            for (idx, &unit) in edge.unit_live.iter().enumerate() {
                if !record_unit_seen(unit, &edge.unit_live[..idx], &mut seen_low_mask) {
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
    Ok(rows)
}
