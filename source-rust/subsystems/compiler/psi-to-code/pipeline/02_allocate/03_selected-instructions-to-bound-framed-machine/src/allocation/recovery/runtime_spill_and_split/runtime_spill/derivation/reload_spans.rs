// Computes per-block shared-reload eligibility, unit-write crossing extensions, and span-close instruction indices.

use super::super::{RuntimeSpillSpanPolicy, surviving_home_exists};
use super::SparseBlockLists;
use super::constraints::SpillAccessConstraints;
use super::uses::VictimUses;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::RegisterUnitId;
use selected_instructions::SelectedFunction;

pub(super) struct ReloadSpanPlan {
    pub shared_reload: Vec<bool>, // Indexed by block; true when unpinned uses can share a reload until a span close.
    pub span_closes: SparseBlockLists<usize>, // Instruction indices that terminate an open shared reload span.
    pub crossed_unit_write: bool, // True when `UnitWriteCrossing` extended at least one span across a class-unit write.
}

pub(super) fn plan_reload_spans(
    function: &SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    span_policy: RuntimeSpillSpanPolicy,
    constraints: &SpillAccessConstraints<'_>,
    scanned: &VictimUses<'_>,
) -> ReloadSpanPlan {
    let victim = scanned.victim;
    let flexible_uses = &scanned.flexible_uses;
    let use_blocks = &scanned.use_blocks;
    let structural_uses = &scanned.structural_uses;
    let use_positions = &scanned.use_positions;
    let redefinitions = &scanned.redefinitions;
    let address = constraints.address;
    let load = constraints.load;
    let store = constraints.store;
    let bits_conversion = &constraints.bits_conversion;
    let allow_shared = span_policy != RuntimeSpillSpanPolicy::PerUse;
    let any_flexible = allow_shared && flexible_uses.iter().any(|&flexible| flexible);
    if !any_flexible && redefinitions.is_empty() && structural_uses.is_empty() {
        return ReloadSpanPlan {
            shared_reload: vec![false; function.blocks.len()],
            span_closes: SparseBlockLists::empty(),
            crossed_unit_write: false,
        };
    }
    let mut implicit_use_units: Vec<RegisterUnitId> = Vec::new();
    let mut pinned_units: Vec<RegisterUnitId> = Vec::new();
    let mut base_excluded_mask = 0u128;
    let mut can_use_unit_mask = false;
    if any_flexible {
        // When every physical register unit ID fits in 0..128 (all x86-64 and
        // AArch64 targets), track excluded and class units in a single `u128`
        // bitmask instead of sorting and binary-searching unit `Vec`s.
        let model = environment.physical().model();
        can_use_unit_mask = model.views.iter().all(|v| {
            v.units
                .iter()
                .chain(&v.write_units)
                .all(|u| (u.0 as usize) < 128)
        });
        let mut units_mask = 0u128;
        let mut views_mask = 0u128;
        let mut seen_units = Vec::new();
        let mut seen_views = Vec::new();
        let mut mark_unit = |unit: RegisterUnitId| {
            let idx = usize::from(unit.0);
            if idx < 128 {
                units_mask |= 1u128 << idx;
            } else {
                if idx >= seen_units.len() {
                    seen_units.resize(idx + 1, false);
                }
                seen_units[idx] = true;
            }
        };
        let mut mark_view = |view: register_model::RegisterViewId| {
            let idx = usize::from(view.0);
            if idx < 128 {
                views_mask |= 1u128 << idx;
            } else {
                if idx >= seen_views.len() {
                    seen_views.resize(idx + 1, false);
                }
                seen_views[idx] = true;
            }
        };
        for register in &function.virtual_registers {
            if let Some(view) = register.entry_fixed_view {
                mark_view(view);
            } else if register.id.0 as usize >= 256 {
                for tail in &function.virtual_registers[register.id.0 as usize..] {
                    if let Some(view) = tail.entry_fixed_view {
                        mark_view(view);
                    }
                }
                break;
            }
        }
        let mut block_units_mask = 0u128;
        let mut block_views_mask = 0u128;
        for block_index in 0..function.blocks.len() {
            if let Some((implicit_mask, _, _, fixed_mask, has_high_units, has_high_views)) =
                function.blocks.block_unit_masks(block_index)
                && !has_high_units
                && !has_high_views
            {
                block_units_mask |= implicit_mask;
                block_views_mask |= fixed_mask;
            } else if let Some((units, views)) = function
                .blocks
                .block_implicit_units_and_fixed_views(block_index)
            {
                for &unit in units {
                    mark_unit(unit);
                }
                for &view in views {
                    mark_view(view);
                }
            }
        }
        for &unit in address
            .implicit_uses
            .iter()
            .chain(&load.implicit_uses)
            .chain(&store.implicit_uses)
        {
            mark_unit(unit);
        }
        if let Some(conversion) = &bits_conversion {
            for &unit in conversion
                .to_bits
                .implicit_uses
                .iter()
                .chain(&conversion.from_bits.implicit_uses)
            {
                mark_unit(unit);
            }
        }
        units_mask |= block_units_mask;
        views_mask |= block_views_mask;
        can_use_unit_mask &= seen_units.is_empty();
        if can_use_unit_mask {
            let mut pinned_mask = 0u128;
            let mut vm = views_mask;
            while vm != 0 {
                let bit = vm.trailing_zeros() as usize;
                vm &= vm - 1;
                if let Some(view) = model.views.get(bit) {
                    for &u in view.units.iter().chain(&view.write_units) {
                        pinned_mask |= 1u128 << u.0;
                    }
                }
            }
            for (idx, &seen) in seen_views.iter().enumerate() {
                if seen && let Some(view) = model.views.get(idx) {
                    for &u in view.units.iter().chain(&view.write_units) {
                        pinned_mask |= 1u128 << u.0;
                    }
                }
            }
            let mut reserved_mask = 0u128;
            for &u in environment.reservations().reserved_units() {
                if (u.0 as usize) < 128 {
                    reserved_mask |= 1u128 << u.0;
                }
            }
            base_excluded_mask = units_mask | pinned_mask | reserved_mask;
        } else {
            let mut um = units_mask;
            while um != 0 {
                let bit = um.trailing_zeros() as u16;
                um &= um - 1;
                implicit_use_units.push(RegisterUnitId(bit));
            }
            for (idx, &seen) in seen_units.iter().enumerate() {
                if seen && let Ok(id) = u16::try_from(idx) {
                    implicit_use_units.push(RegisterUnitId(id));
                }
            }
            let mut pinned_mask = 0u128;
            let mut vm = views_mask;
            while vm != 0 {
                let bit = vm.trailing_zeros() as usize;
                vm &= vm - 1;
                if let Some(view) = model.views.get(bit) {
                    for &u in view.units.iter().chain(&view.write_units) {
                        if (u.0 as usize) < 128 {
                            pinned_mask |= 1u128 << u.0;
                        } else {
                            pinned_units.push(u);
                        }
                    }
                }
            }
            while pinned_mask != 0 {
                let bit = pinned_mask.trailing_zeros() as u16;
                pinned_mask &= pinned_mask - 1;
                pinned_units.push(RegisterUnitId(bit));
            }
            for (idx, &seen) in seen_views.iter().enumerate() {
                if seen && let Some(view) = model.views.get(idx) {
                    for &u in view.units.iter().chain(&view.write_units) {
                        pinned_units.push(u);
                    }
                }
            }
            pinned_units.sort_unstable();
            pinned_units.dedup();
        }
    }
    let mut class_units_mask = 0u128;
    let mut class_units_high: Vec<RegisterUnitId> = Vec::new();
    let mut class_units_fit_mask = true;
    let mut surviving_base_view_masks: Vec<u128> = Vec::new();
    {
        let physical = environment.physical().model();
        if let Some(row) = physical.classes.iter().find(|row| row.id == victim.class) {
            for view_id in &row.views {
                if let Some(view) = physical.views.get(usize::from(view_id.0))
                    && view.id == *view_id
                    && view.allocatable
                {
                    let mut view_mask = 0u128;
                    for &unit in view.units.iter().chain(&view.write_units) {
                        if (unit.0 as usize) < 128 {
                            view_mask |= 1u128 << unit.0;
                        } else {
                            class_units_fit_mask = false;
                            class_units_high.push(unit);
                        }
                    }
                    class_units_mask |= view_mask;
                    if any_flexible && can_use_unit_mask && (view_mask & base_excluded_mask) == 0 {
                        surviving_base_view_masks.push(view_mask);
                    }
                }
            }
        }
    }
    if !class_units_fit_mask && class_units_high.len() > 1 {
        class_units_high.sort_unstable();
        class_units_high.dedup();
    }
    let base_surviving_home = any_flexible
        && if can_use_unit_mask {
            !surviving_base_view_masks.is_empty()
        } else {
            surviving_home_exists(
                environment,
                victim.class,
                &implicit_use_units,
                &pinned_units,
                &[],
            )
        };
    let shared_reload: Vec<bool> = flexible_uses
        .iter()
        .map(|&flexible| flexible && base_surviving_home)
        .collect();
    let writes_class_unit = |instruction: &selected_instructions::SelectedInstruction| -> bool {
        instruction
            .clobbers
            .iter()
            .chain(&instruction.implicit_defs)
            .any(|unit| {
                let idx = usize::from(unit.0);
                if idx < 128 {
                    (class_units_mask & (1u128 << idx)) != 0
                } else {
                    !class_units_fit_mask && class_units_high.binary_search(unit).is_ok()
                }
            })
    };
    let mut crossed_unit_writes: SparseBlockLists<usize> = SparseBlockLists::empty();
    if span_policy == RuntimeSpillSpanPolicy::UnitWriteCrossing && base_surviving_home {
        let mut written: Vec<RegisterUnitId> = Vec::new();
        let mut trial: Vec<RegisterUnitId> = Vec::new();
        for &block_index in use_blocks {
            if !shared_reload[block_index] {
                continue;
            }
            let block = &function.blocks[block_index];
            let has_structural = structural_uses
                .iter()
                .any(|pending| pending.block == block_index);
            let unpinned = &use_positions[block_index].unpinned;
            let block_redefs = redefinitions.block_slice(block_index);
            let first_unpinned = unpinned.first().copied();
            let last_unpinned = unpinned.last().copied();
            let mut open = false;
            let mut written_mask = 0u128;
            written.clear();
            let mut unpinned_cursor = 0usize;
            let mut redef_cursor = 0usize;
            let crossed_block_start = crossed_unit_writes.begin_block();
            if let Some(start_idx) = first_unpinned {
                for (offset, instruction) in block.instructions[start_idx..].iter().enumerate() {
                    let index = start_idx + offset;
                    if !has_structural && last_unpinned.is_none_or(|last| index >= last) {
                        break;
                    }
                    if advance_contains(unpinned, &mut unpinned_cursor, index) {
                        open = true;
                    }
                    if advance_contains(block_redefs, &mut redef_cursor, index) {
                        open = false;
                        written_mask = 0;
                        written.clear();
                        continue;
                    }
                    if !open || !writes_class_unit(instruction) {
                        continue;
                    }
                    if can_use_unit_mask
                        && instruction
                            .clobbers
                            .iter()
                            .chain(&instruction.implicit_defs)
                            .all(|u| (u.0 as usize) < 128)
                    {
                        let mut trial_mask = written_mask;
                        for &u in instruction
                            .clobbers
                            .iter()
                            .chain(&instruction.implicit_defs)
                        {
                            trial_mask |= 1u128 << u.0;
                        }
                        if surviving_base_view_masks
                            .iter()
                            .any(|&view_mask| (view_mask & trial_mask) == 0)
                        {
                            written_mask = trial_mask;
                            crossed_unit_writes.push_item(index);
                        } else {
                            open = false;
                            written_mask = 0;
                        }
                    } else {
                        trial.clear();
                        trial.extend_from_slice(&written);
                        trial.extend(instruction.clobbers.iter().copied());
                        trial.extend(instruction.implicit_defs.iter().copied());
                        trial.sort_unstable();
                        trial.dedup();
                        if surviving_home_exists(
                            environment,
                            victim.class,
                            &implicit_use_units,
                            &pinned_units,
                            &trial,
                        ) {
                            std::mem::swap(&mut written, &mut trial);
                            crossed_unit_writes.push_item(index);
                        } else {
                            open = false;
                            written.clear();
                        }
                    }
                }
            }
            crossed_unit_writes.finish_block(block_index, crossed_block_start);
        }
    }
    let crossed_unit_write = !crossed_unit_writes.is_empty();
    let mut span_closes: SparseBlockLists<usize> = SparseBlockLists::empty();
    for &block_index in use_blocks {
        let block_redefs = redefinitions.block_slice(block_index);
        if !shared_reload[block_index]
            && block_redefs.is_empty()
            && !structural_uses
                .iter()
                .any(|pending| pending.block == block_index)
        {
            continue;
        }
        let block = &function.blocks[block_index];
        let crossed = crossed_unit_writes.block_slice(block_index);
        let closes_block_start = span_closes.begin_block();
        if let Some(writers) = function.blocks.block_unit_writer_indices(block_index) {
            let had_redefs = !block_redefs.is_empty();
            span_closes.extend_from_slice(block_redefs);
            let mut crossed_cursor = 0usize;
            for &index in writers {
                if !advance_contains(crossed, &mut crossed_cursor, index)
                    && block
                        .instructions
                        .get(index)
                        .is_some_and(&writes_class_unit)
                {
                    span_closes.push_item(index);
                }
            }
            if had_redefs {
                span_closes.finish_block_sorted_dedup(block_index, closes_block_start);
            } else {
                span_closes.finish_block(block_index, closes_block_start);
            }
        } else {
            let mut redef_cursor = 0usize;
            let mut crossed_cursor = 0usize;
            for (index, instruction) in block.instructions.iter().enumerate() {
                let is_redef = advance_contains(block_redefs, &mut redef_cursor, index);
                let is_crossed = advance_contains(crossed, &mut crossed_cursor, index);
                if is_redef || (!is_crossed && writes_class_unit(instruction)) {
                    span_closes.push_item(index);
                }
            }
            span_closes.finish_block(block_index, closes_block_start);
        }
    }
    ReloadSpanPlan {
        shared_reload,
        span_closes,
        crossed_unit_write,
    }
}

#[inline]
fn advance_contains(sorted: &[usize], cursor: &mut usize, target: usize) -> bool {
    while *cursor < sorted.len() && sorted[*cursor] < target {
        *cursor += 1;
    }
    sorted.get(*cursor).copied() == Some(target)
}

#[cfg(test)]
mod cursor_tests {
    use super::advance_contains;

    #[test]
    fn monotone_cursor_matches_sorted_membership_across_gaps_and_duplicates() {
        let sorted = [2usize, 4, 4, 7, 10];
        let mut cursor = 0usize;
        let expected = [
            false, false, true, false, true, false, false, true, false, false, true, false,
        ];
        for (index, &want) in expected.iter().enumerate() {
            assert_eq!(advance_contains(&sorted, &mut cursor, index), want);
        }
        let mut empty_cursor = 0usize;
        assert!(!advance_contains(&[], &mut empty_cursor, 0));
    }
}
