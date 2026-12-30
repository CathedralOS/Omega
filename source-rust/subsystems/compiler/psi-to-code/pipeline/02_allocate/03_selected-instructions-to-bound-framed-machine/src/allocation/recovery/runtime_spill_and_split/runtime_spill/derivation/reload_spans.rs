// Computes per-block shared-reload eligibility, unit-write crossing extensions, and span-close instruction indices.

use super::super::{RuntimeSpillSpanPolicy, surviving_home_exists};
use super::SparseBlockLists;
use super::constraints::SpillAccessConstraints;
use super::uses::VictimUses;
use crate::register_mask::RegisterMask;
use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::RegisterUnitId;
use selected_instructions::{FunctionLiveRanges, SelectedFunction};

pub(super) struct ReloadSpanPlan {
    pub shared_reload: Vec<bool>, // Indexed by block; true when unpinned uses can share a reload until a span close.
    pub span_closes: SparseBlockLists<usize>, // Instruction indices that terminate an open shared reload span.
    pub crossed_unit_write: bool, // True when `UnitWriteCrossing` extended at least one span across a class-unit write.
}

pub(crate) struct ReloadSpanSnapshot {
    units_mask: RegisterMask,
    views_mask: RegisterMask,
    seen_units: register_model::RegisterUnitList,
    seen_views: arena::CsrTable<u16>,
    reserved_mask: RegisterMask,
    model_units_fit_mask: bool,
}

impl ReloadSpanSnapshot {
    fn build(
        function: &SelectedFunction,
        environment: &ValidatedTargetRegisterEnvironment,
    ) -> Self {
        let model = environment.physical().model();
        let model_units_fit_mask = model.views.iter().all(|view| {
            view.units
                .iter()
                .chain(&view.write_units)
                .all(|unit| (unit.0 as usize) < RegisterMask::CAPACITY)
        });
        let mut units_mask = RegisterMask::EMPTY;
        let mut views_mask = RegisterMask::EMPTY;
        let mut high_units: Vec<RegisterUnitId> = Vec::new();
        let mut high_views: Vec<u16> = Vec::new();
        let mut mark_unit = |unit: RegisterUnitId| {
            let idx = usize::from(unit.0);
            if idx < RegisterMask::CAPACITY {
                units_mask.set(idx);
            } else {
                high_units.push(unit);
            }
        };
        let mut mark_view = |view: register_model::RegisterViewId| {
            let idx = usize::from(view.0);
            if idx < RegisterMask::CAPACITY {
                views_mask.set(idx);
            } else {
                high_views.push(view.0);
            }
        };
        for register in &function.virtual_registers {
            if let Some(view) = register.entry_fixed_view {
                mark_view(view);
            }
        }
        let mut block_units_mask = RegisterMask::EMPTY;
        let mut block_views_mask = RegisterMask::EMPTY;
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
        units_mask |= block_units_mask;
        views_mask |= block_views_mask;
        let seen_units = if high_units.is_empty() {
            register_model::RegisterUnitList::new()
        } else {
            register_model::RegisterUnitList::from_sorted_dedup(high_units)
        };
        let seen_views = if high_views.is_empty() {
            arena::CsrBuilder::new(0)
                .start_fill::<u16>()
                .expect("empty view CSR")
                .finish()
                .expect("empty view CSR")
        } else {
            high_views.sort_unstable();
            high_views.dedup();
            let mut builder = arena::CsrBuilder::new(1);
            for _ in &high_views {
                builder.count(0).expect("high view count fits in u32");
            }
            let mut fill = builder.start_fill::<u16>().expect("high view CSR offsets");
            for &view in &high_views {
                fill.push(0, view).expect("high view CSR scatter");
            }
            fill.finish().expect("high view CSR fill")
        };
        let mut reserved_mask = RegisterMask::EMPTY;
        for &unit in environment.reservations().reserved_units() {
            if (unit.0 as usize) < RegisterMask::CAPACITY {
                reserved_mask.set(usize::from(unit.0));
            }
        }
        Self {
            units_mask,
            views_mask,
            seen_units,
            seen_views,
            reserved_mask,
            model_units_fit_mask,
        }
    }
}

pub(super) fn plan_reload_spans(
    function: &SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    span_policy: RuntimeSpillSpanPolicy,
    constraints: &SpillAccessConstraints<'_>,
    scanned: &VictimUses<'_>,
    ranges: Option<&FunctionLiveRanges>,
    snapshot_slot: Option<&mut Option<ReloadSpanSnapshot>>,
) -> ReloadSpanPlan {
    let victim = scanned.victim;
    let use_blocks = &scanned.use_blocks;
    let structural_uses = &scanned.structural_uses;
    let use_positions = &scanned.use_positions;
    let redefinitions = &scanned.redefinitions;
    let address = constraints.address;
    let load = constraints.load;
    let store = constraints.store;
    let bits_conversion = &constraints.bits_conversion;
    let allow_shared = span_policy != RuntimeSpillSpanPolicy::PerUse;
    let any_flexible = allow_shared && use_positions.iter().any(|pos| pos.flexible);
    if !any_flexible && redefinitions.is_empty() && structural_uses.is_empty() {
        return ReloadSpanPlan {
            shared_reload: vec![false; function.blocks.len()],
            span_closes: SparseBlockLists::empty(),
            crossed_unit_write: false,
        };
    }
    let mut implicit_use_units: Vec<RegisterUnitId> = Vec::new();
    let mut pinned_units: Vec<RegisterUnitId> = Vec::new();
    let mut base_excluded_mask = RegisterMask::EMPTY;
    let mut can_use_unit_mask = false;
    if any_flexible {
        // When every physical register unit ID fits in 0..256 (all x86-64 and
        // AArch64 targets), track excluded and class units in a single inline
        // bitmask instead of sorting and binary-searching unit `Vec`s.
        let model = environment.physical().model();
        let mut local_snapshot = None;
        let snapshot = snapshot_slot
            .unwrap_or(&mut local_snapshot)
            .get_or_insert_with(|| ReloadSpanSnapshot::build(function, environment));
        let mut units_mask = snapshot.units_mask;
        let views_mask = snapshot.views_mask;
        let mut extra_high_units = false;
        let mut high_units_buf: Vec<RegisterUnitId> = Vec::new();
        let mut mark_unit = |unit: RegisterUnitId| {
            let idx = usize::from(unit.0);
            if idx < RegisterMask::CAPACITY {
                units_mask.set(idx);
            } else {
                extra_high_units = true;
                high_units_buf.push(unit);
            }
        };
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
        can_use_unit_mask =
            snapshot.model_units_fit_mask && snapshot.seen_units.is_empty() && !extra_high_units;
        if can_use_unit_mask {
            let mut pinned_mask = RegisterMask::EMPTY;
            for bit in views_mask.iter_ones().map(usize::from) {
                if let Some(view) = model.views.get(bit) {
                    for &unit in view.units.iter().chain(&view.write_units) {
                        pinned_mask.set(usize::from(unit.0));
                    }
                }
            }
            for &view_id in snapshot.seen_views.items() {
                if let Some(view) = model.views.get(usize::from(view_id)) {
                    for &unit in view.units.iter().chain(&view.write_units) {
                        pinned_mask.set(usize::from(unit.0));
                    }
                }
            }
            base_excluded_mask = units_mask | pinned_mask | snapshot.reserved_mask;
        } else {
            for bit in units_mask.iter_ones() {
                implicit_use_units.push(RegisterUnitId(bit));
            }
            implicit_use_units.extend(snapshot.seen_units);
            if !high_units_buf.is_empty() {
                implicit_use_units.extend_from_slice(&high_units_buf);
                implicit_use_units.sort_unstable();
                implicit_use_units.dedup();
            }
            let mut pinned_mask = RegisterMask::EMPTY;
            for bit in views_mask.iter_ones().map(usize::from) {
                if let Some(view) = model.views.get(bit) {
                    for &unit in view.units.iter().chain(&view.write_units) {
                        if (unit.0 as usize) < RegisterMask::CAPACITY {
                            pinned_mask.set(usize::from(unit.0));
                        } else {
                            pinned_units.push(unit);
                        }
                    }
                }
            }
            for bit in pinned_mask.iter_ones() {
                pinned_units.push(RegisterUnitId(bit));
            }
            for &view_id in snapshot.seen_views.items() {
                if let Some(view) = model.views.get(usize::from(view_id)) {
                    for &unit in view.units.iter().chain(&view.write_units) {
                        pinned_units.push(unit);
                    }
                }
            }
            pinned_units.sort_unstable();
            pinned_units.dedup();
        }
    }
    let mut class_units_mask = RegisterMask::EMPTY;
    let mut class_units_high: Vec<RegisterUnitId> = Vec::new();
    let mut class_units_fit_mask = true;
    let mut surviving_base_view_masks: Vec<RegisterMask> = Vec::new();
    let mut allocatable_non_reserved_views = 0usize;
    {
        let physical = environment.physical().model();
        let reserved = environment.reservations().reserved_units();
        if let Some(row) = physical.classes.iter().find(|row| row.id == victim.class) {
            for view_id in &row.views {
                if let Some(view) = physical.views.get(usize::from(view_id.0))
                    && view.id == *view_id
                    && view.allocatable
                {
                    let mut view_mask = RegisterMask::EMPTY;
                    let mut uses_reserved = false;
                    for &unit in view.units.iter().chain(&view.write_units) {
                        if reserved.binary_search(&unit).is_ok() {
                            uses_reserved = true;
                        }
                        if (unit.0 as usize) < RegisterMask::CAPACITY {
                            view_mask.set(usize::from(unit.0));
                        } else {
                            class_units_fit_mask = false;
                            class_units_high.push(unit);
                        }
                    }
                    if !uses_reserved {
                        allocatable_non_reserved_views += 1;
                    }
                    class_units_mask |= view_mask;
                    if any_flexible
                        && can_use_unit_mask
                        && !view_mask.intersects(base_excluded_mask)
                    {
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
    let shared_reload: Vec<bool> = use_positions
        .iter()
        .map(|pos| pos.flexible && base_surviving_home)
        .collect();
    let writes_class_unit = |instruction: &selected_instructions::SelectedInstruction| -> bool {
        instruction
            .clobbers
            .iter()
            .chain(&instruction.implicit_defs)
            .any(|unit| {
                let idx = usize::from(unit.0);
                if idx < RegisterMask::CAPACITY {
                    class_units_mask.contains(idx)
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
            let mut written_mask = RegisterMask::EMPTY;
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
                        written_mask = RegisterMask::EMPTY;
                        written.clear();
                        continue;
                    }
                    if !open || !writes_class_unit(instruction) {
                        continue;
                    }
                    if can_use_unit_mask {
                        let mut trial_mask = written_mask;
                        for &unit in instruction
                            .clobbers
                            .iter()
                            .chain(&instruction.implicit_defs)
                        {
                            if (unit.0 as usize) < RegisterMask::CAPACITY {
                                trial_mask.set(usize::from(unit.0));
                            }
                        }
                        if surviving_base_view_masks
                            .iter()
                            .any(|&view_mask| !view_mask.intersects(trial_mask))
                        {
                            written_mask = trial_mask;
                            crossed_unit_writes.push_item(index);
                        } else {
                            open = false;
                            written_mask = RegisterMask::EMPTY;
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
    let pressure_closes = if let Some(ranges) = ranges
        && base_surviving_home
    {
        compute_pressure_span_closes(
            function,
            environment,
            ranges,
            scanned,
            &shared_reload,
            ClassUnitPressure {
                allocatable_non_reserved_views,
                mask: class_units_mask,
                high: &class_units_high,
                fits_mask: class_units_fit_mask,
            },
        )
    } else {
        SparseBlockLists::empty()
    };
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
        let block_pressure_closes = pressure_closes.block_slice(block_index);
        let closes_block_start = span_closes.begin_block();
        if let Some(writers) = function.blocks.block_unit_writer_indices(block_index) {
            let needs_sort = !block_redefs.is_empty() || !block_pressure_closes.is_empty();
            span_closes.extend_from_slice(block_redefs);
            span_closes.extend_from_slice(block_pressure_closes);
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
            if needs_sort {
                span_closes.finish_block_sorted_dedup(block_index, closes_block_start);
            } else {
                span_closes.finish_block(block_index, closes_block_start);
            }
        } else {
            let mut redef_cursor = 0usize;
            let mut crossed_cursor = 0usize;
            let mut pressure_cursor = 0usize;
            for (index, instruction) in block.instructions.iter().enumerate() {
                let is_redef = advance_contains(block_redefs, &mut redef_cursor, index);
                let is_crossed = advance_contains(crossed, &mut crossed_cursor, index);
                let is_pressure_close =
                    advance_contains(block_pressure_closes, &mut pressure_cursor, index);
                if is_redef || is_pressure_close || (!is_crossed && writes_class_unit(instruction))
                {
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

struct ClassUnitPressure<'a> {
    allocatable_non_reserved_views: usize,
    mask: RegisterMask,
    high: &'a [RegisterUnitId],
    fits_mask: bool,
}

/// Close shared reload spans across intra-block peak-pressure windows where
/// keeping a cached reload register live would crowd out other live values in
/// `victim.class` (or any aliasing register class).
///
/// Leaving one register of headroom (`capacity - 1`) preserves space for
/// two-address copies and fixed constraints; when no register is free across a
/// gap, closing the span splits the victim's reload into separate short bursts
/// rather than forcing whole-function `PerUse` fallback.
fn compute_pressure_span_closes(
    function: &SelectedFunction,
    environment: &ValidatedTargetRegisterEnvironment,
    ranges: &FunctionLiveRanges,
    scanned: &VictimUses<'_>,
    shared_reload: &[bool],
    class_units: ClassUnitPressure<'_>,
) -> SparseBlockLists<usize> {
    let ClassUnitPressure {
        allocatable_non_reserved_views,
        mask: class_units_mask,
        high: class_units_high,
        fits_mask: class_units_fit_mask,
    } = class_units;
    let block_count = function.blocks.len();
    if block_count == 0 || ranges.block_domains.len() != block_count {
        return SparseBlockLists::empty();
    }
    let pressure_threshold = allocatable_non_reserved_views.saturating_sub(1);
    let mut eligible_blocks: Vec<(usize, usize, usize)> = Vec::new();
    let mut block_to_slot = vec![u32::MAX; block_count];
    for &block_index in &scanned.use_blocks {
        if !shared_reload[block_index] {
            continue;
        }
        let unpinned = &scanned.use_positions[block_index].unpinned;
        let has_structural = scanned
            .structural_uses
            .iter()
            .any(|pending| pending.block == block_index);
        if unpinned.len() < 2 && !(has_structural && !unpinned.is_empty()) {
            continue;
        }
        let block = &function.blocks[block_index];
        let domain = &ranges.block_domains[block_index];
        let expected_len = (block.instructions.len() as u32)
            .checked_add(1)
            .and_then(|count| count.checked_mul(2));
        if domain.block != block.id
            || expected_len.and_then(|len| domain.start.0.checked_add(len)) != Some(domain.end.0)
        {
            continue;
        }
        let Some(first_unpinned) = unpinned.first().copied() else {
            continue;
        };
        let end_exclusive = if has_structural {
            block.instructions.len()
        } else {
            unpinned
                .last()
                .copied()
                .map_or(0, |last| last.min(block.instructions.len()))
        };
        if first_unpinned >= end_exclusive {
            continue;
        }
        let slot = eligible_blocks.len() as u32;
        block_to_slot[block_index] = slot;
        eligible_blocks.push((block_index, first_unpinned, end_exclusive));
    }
    if eligible_blocks.is_empty() {
        return SparseBlockLists::empty();
    }

    let physical = environment.physical().model();
    let class_table_len = physical
        .classes
        .iter()
        .map(|row| usize::from(row.id.0) + 1)
        .max()
        .unwrap_or(0);
    let mut class_aliases_victim = vec![false; class_table_len];
    for row in &physical.classes {
        let class_index = usize::from(row.id.0);
        if row.id == scanned.victim.class {
            class_aliases_victim[class_index] = true;
            continue;
        }
        let aliases = row.views.iter().any(|&view_id| {
            physical
                .views
                .get(usize::from(view_id.0))
                .is_some_and(|view| {
                    view.id == view_id
                        && view.allocatable
                        && view.units.iter().chain(&view.write_units).any(|unit| {
                            let unit_index = usize::from(unit.0);
                            if unit_index < RegisterMask::CAPACITY {
                                class_units_mask.contains(unit_index)
                            } else {
                                !class_units_fit_mask
                                    && class_units_high.binary_search(unit).is_ok()
                            }
                        })
                })
        });
        class_aliases_victim[class_index] = aliases;
    }

    let mut deltas: Vec<Vec<i32>> = eligible_blocks
        .iter()
        .map(|&(block_index, _, _)| {
            let domain = &ranges.block_domains[block_index];
            vec![0i32; (domain.end.0 - domain.start.0) as usize + 1]
        })
        .collect();
    for range in &ranges.virtual_registers {
        if range.virtual_register == scanned.victim.id {
            continue;
        }
        if !class_aliases_victim
            .get(usize::from(range.class.0))
            .copied()
            .unwrap_or(false)
        {
            continue;
        }
        for fragment in ranges.fragments(range) {
            let Some(block_index) = function.block_index(fragment.block) else {
                continue;
            };
            let slot = block_to_slot[block_index];
            if slot == u32::MAX {
                continue;
            }
            let domain = &ranges.block_domains[block_index];
            if fragment.start < domain.start
                || fragment.end > domain.end
                || fragment.start >= fragment.end
            {
                continue;
            }
            let block_deltas = &mut deltas[slot as usize];
            block_deltas[(fragment.start.0 - domain.start.0) as usize] += 1;
            block_deltas[(fragment.end.0 - domain.start.0) as usize] -= 1;
        }
    }

    let mut pressure_closes = SparseBlockLists::empty();
    for (slot_index, &(block_index, first_unpinned, end_exclusive)) in
        eligible_blocks.iter().enumerate()
    {
        let block_deltas = &deltas[slot_index];
        let instruction_count = function.blocks[block_index].instructions.len();
        let closes_start = pressure_closes.begin_block();
        let mut live = 0i32;
        let mut last_pushed: Option<usize> = None;
        for instruction_index in 0..instruction_count {
            live += block_deltas[instruction_index * 2];
            let live_before = live.max(0) as usize;
            live += block_deltas[instruction_index * 2 + 1];
            let live_after = live.max(0) as usize;
            if instruction_index < first_unpinned || instruction_index >= end_exclusive {
                continue;
            }
            if live_before >= pressure_threshold {
                // Close after the previous instruction too so an early-clobber
                // definition at `instruction_index` never conflicts with an
                // open reload from an earlier burst.
                if instruction_index > first_unpinned {
                    let prev_index = instruction_index - 1;
                    if last_pushed != Some(prev_index) {
                        pressure_closes.push_item(prev_index);
                        last_pushed = Some(prev_index);
                    }
                }
                if last_pushed != Some(instruction_index) {
                    pressure_closes.push_item(instruction_index);
                    last_pushed = Some(instruction_index);
                }
            } else if live_after >= pressure_threshold && last_pushed != Some(instruction_index) {
                pressure_closes.push_item(instruction_index);
                last_pushed = Some(instruction_index);
            }
        }
        pressure_closes.finish_block(block_index, closes_start);
    }
    pressure_closes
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

    #[test]
    fn sparse_high_virtual_register_ids_do_not_panic_or_skip_entry_fixed_views() {
        use super::super::super::{
            RuntimeSpillSpanPolicy, SpillWidth, VictimLineage, slot::BlockUsePositions,
        };
        use super::super::SparseBlockLists;
        use super::super::constraints::verify_spill_constraints;
        use super::super::uses::VictimUses;
        use super::plan_reload_spans;
        use register_environment::baseline_target_register_environment;
        use selected_instructions::{
            SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedBlocks, SelectedFunction,
            SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
            SelectedInstructionKind, SelectedTerminator, VirtualRegister, VirtualRegisterId,
            VirtualRegisterOrigin,
        };
        use semantic_vocabulary::{
            BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ScalarType, ValueId,
        };
        use std::sync::Arc;
        use target::NativeTarget;

        let target = NativeTarget::linux_x64();
        let env = baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let gpr_class = env.constraint(keys.materialize_i64).unwrap().operands[0].class;
        let i64_ty = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());

        // Pin every allocatable GPR view except one, putting a sparse high ID (`300`)
        // before the last `entry_fixed_view` register so the old slice-indexing shortcut
        // would panic (`300 > len`) or skip the trailing pinned register.
        let model = env.physical().model();
        let reserved = env.reservations().reserved_units();
        let gpr_views: Vec<_> = model
            .classes
            .iter()
            .find(|c| c.id == gpr_class)
            .unwrap()
            .views
            .iter()
            .copied()
            .filter(|&vid| {
                model.views.get(usize::from(vid.0)).is_some_and(|view| {
                    view.id == vid
                        && view.allocatable
                        && view
                            .units
                            .iter()
                            .chain(&view.write_units)
                            .all(|unit| !reserved.contains(unit))
                })
            })
            .collect();
        assert!(gpr_views.len() >= 2);

        let victim = VirtualRegister {
            id: VirtualRegisterId(0),
            scalar_type: i64_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        let mut vregs = vec![victim.clone()];
        // Put a sparse unpinned vreg with ID 300 BEFORE the last pinned entry view.
        for (idx, &view_id) in gpr_views[..gpr_views.len() - 1].iter().enumerate() {
            vregs.push(VirtualRegister {
                id: VirtualRegisterId((idx + 1) as u32),
                scalar_type: i64_ty,
                class: gpr_class,
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new((idx + 2) as u64).unwrap(),
                    parameter_index: idx + 1,
                },
                definition_site: None,
                entry_fixed_view: Some(view_id),
            });
        }
        vregs.push(VirtualRegister {
            id: VirtualRegisterId(300),
            scalar_type: i64_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(0),
                source_value: ValueId::new(301).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        });
        let last_view = *gpr_views.last().unwrap();
        vregs.push(VirtualRegister {
            id: VirtualRegisterId(301),
            scalar_type: i64_ty,
            class: gpr_class,
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(302).unwrap(),
                parameter_index: 301,
            },
            definition_site: None,
            entry_fixed_view: Some(last_view),
        });

        let ret_row = env.constraint(keys.return_unit).unwrap();
        let return_instruction = SelectedInstruction {
            id: SelectedInstructionId(1),
            kind: SelectedInstructionKind::ReturnUnit,
            constraint: ret_row.key,
            operands: Default::default(),
            implicit_uses: (ret_row.implicit_uses.as_slice()).into(),
            implicit_defs: (ret_row.implicit_defs.as_slice()).into(),
            clobbers: (ret_row.clobbers.as_slice()).into(),
            provenance: Default::default(),
        };
        let mut clobber_instruction = crate::allocation::rewrites::instruction(
            SelectedInstructionId(0),
            SelectedInstructionKind::CopyI64,
            env.constraint(keys.copy_i64).unwrap(),
            &[VirtualRegisterId(0), VirtualRegisterId(300)],
        );
        // Include a unit >= 256 alongside clobbering the sole unpinned view's unit so the
        // UnitWriteCrossing check must stay on the populated bitmask path rather than
        // falling back to empty Vecs.
        let last_view_unit = model.views[usize::from(last_view.0)].units[0];
        clobber_instruction.clobbers =
            (vec![last_view_unit, register_model::RegisterUnitId(300)]).into();

        let make_fn = |virtual_registers: Vec<VirtualRegister>| SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers,
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions: vec![clobber_instruction.clone(), clobber_instruction.clone()],
                terminator: SelectedTerminator::Return {
                    instruction: return_instruction.clone(),
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]),
        };
        let function = make_fn(vregs.clone());
        let constraints = verify_spill_constraints(&env, &victim, SpillWidth::Word, false).unwrap();
        let scanned = VictimUses {
            victim: &victim,
            lineage: VictimLineage::Scalar(ValueId::new(1).unwrap()),
            width: SpillWidth::Word,
            scalar_float_scratch_def: false,
            block_index: 0,
            has_pre_origin_use_in_def_block: false,
            definitions: Vec::new(),
            self_pass_edges: Vec::new(),
            structural_uses: Vec::new(),
            resident_bindings: Vec::new(),
            uses: 2,
            use_blocks: vec![0],
            use_positions: vec![BlockUsePositions {
                unpinned: vec![0, 1],
                flexible: true,
                ..Default::default()
            }],
            retained_uses: Vec::new(),
            dedicated_tie_uses: SparseBlockLists::empty(),
            redefinitions: SparseBlockLists::empty(),
            register_instruction_spans: Vec::new(),
        };

        // Every allocatable GPR view is pinned (including `last_view` after ID 300), so no
        // surviving home exists and `shared_reload[0]` must be false without panicking.
        let plan_all_pinned = plan_reload_spans(
            &function,
            &env,
            RuntimeSpillSpanPolicy::UnitWriteCrossing,
            &constraints,
            &scanned,
            None,
            None,
        );
        assert!(!plan_all_pinned.shared_reload[0]);

        // Unpin `last_view`: now `last_view` is the sole surviving home, so `shared_reload[0]`
        // becomes true, and clobbering `last_view_unit` + high unit `300` must NOT cross
        // (must close the span instead of falling back to empty `pinned_units`).
        vregs.pop();
        let one_free = make_fn(vregs);
        let plan_one_free = plan_reload_spans(
            &one_free,
            &env,
            RuntimeSpillSpanPolicy::UnitWriteCrossing,
            &constraints,
            &scanned,
            None,
            None,
        );
        assert!(plan_one_free.shared_reload[0]);
        assert!(!plan_one_free.crossed_unit_write);
    }
}

#[cfg(test)]
mod pressure_span_tests {
    use super::super::super::{
        BlockDominance, RuntimeSpillSpanPolicy, SpillWidth, VictimLineage, slot::BlockUsePositions,
    };
    use super::super::{SparseBlockLists, constraints::verify_spill_constraints, uses::VictimUses};
    use super::plan_reload_spans;
    use crate::allocation::assignment::runtime_spill::recovery::{
        SingleFunctionRecoveryInput, recover_single_function,
    };
    use crate::allocation::home_assignment::compute::compute_function;
    use crate::allocation::verify_post_allocation_invariants;
    use optimization_core::{OptimizationUnitIdentity, OptimizationWorkBudget};
    use register_environment::{
        ValidatedTargetRegisterEnvironment, baseline_target_register_environment,
    };
    use register_homes::AllocatorAvailabilityPolicy;
    use selected_instruction_analyses::{
        SelectedProgramView, UnsealedRecoveryFacts, analyze_allocation_legality,
        analyze_live_ranges, analyze_liveness, materialize_allocator_availability,
    };
    use selected_instructions::{
        LocalStorageSlotId, SelectedBlock, SelectedBlockId, SelectedBlockOrigin, SelectedBlocks,
        SelectedFunction, SelectedFunctionContracts, SelectedInstruction, SelectedInstructionId,
        SelectedInstructionKind, SelectedInstructionPlan, SelectedProgram, SelectedSuccessor,
        SelectedSuccessorRole, SelectedTerminator, VirtualRegister, VirtualRegisterId,
        VirtualRegisterOrigin,
    };
    use semantic_vocabulary::{
        BlockId, EdgeId, IntegerSign, IntegerType, MachineId, ScalarType, ValueId,
        WorkScheduleIdentity,
    };
    use std::sync::Arc;
    use target::NativeTarget;
    use terminal_psi::{SemanticFingerprint, TerminalPsiIdentity, VocabularyMarker};

    fn unsigned64() -> ScalarType {
        ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap())
    }

    fn make_vreg(
        id: u32,
        class: register_model::RegisterClassId,
        instruction: u32,
    ) -> VirtualRegister {
        VirtualRegister {
            id: VirtualRegisterId(id),
            class,
            scalar_type: unsigned64(),
            origin: VirtualRegisterOrigin::InstructionResult {
                instruction: SelectedInstructionId(instruction),
                source_value: ValueId::new(u64::from(id) + 1).unwrap(),
            },
            definition_site: None,
            entry_fixed_view: None,
        }
    }

    fn make_inst(
        id: u32,
        environment: &ValidatedTargetRegisterEnvironment,
        key: register_model::RegisterConstraintKey,
        kind: SelectedInstructionKind,
        virtual_registers: &[VirtualRegisterId],
    ) -> SelectedInstruction {
        let row = environment.constraint(key).unwrap();
        crate::allocation::rewrites::instruction(
            SelectedInstructionId(id),
            kind,
            row,
            virtual_registers,
        )
    }

    fn gpr_capacity(
        environment: &ValidatedTargetRegisterEnvironment,
        gpr_class: register_model::RegisterClassId,
    ) -> usize {
        let model = environment.physical().model();
        let reserved = environment.reservations().reserved_units();
        model
            .class(gpr_class)
            .unwrap()
            .views
            .iter()
            .filter_map(|id| model.view(*id))
            .filter(|view| {
                view.allocatable
                    && view
                        .units
                        .iter()
                        .chain(&view.write_units)
                        .all(|unit| reserved.binary_search(unit).is_err())
            })
            .count()
    }

    fn wrap_program(target: NativeTarget, function: SelectedFunction) -> SelectedProgram {
        let entry = function.contracts.machine;
        SelectedProgram {
            plan: Arc::new(SelectedInstructionPlan {
                contracts: Default::default(),
                psi: TerminalPsiIdentity {
                    vocabulary_marker: VocabularyMarker::CURRENT,
                    program_fingerprint: SemanticFingerprint::from_bytes([8; 32]),
                },
                work_schedule: WorkScheduleIdentity::new(1).unwrap(),
                target,
                entry,
                functions: vec![function].into(),
            }),
            optimization_unit: OptimizationUnitIdentity::from_bytes([9; 32]),
            work_schedule: WorkScheduleIdentity::new(1).unwrap(),
        }
    }

    fn recover_and_verify(
        program: SelectedProgram,
        environment: &ValidatedTargetRegisterEnvironment,
    ) -> SelectedFunction {
        let liveness = analyze_liveness(&program).unwrap();
        let ranges = analyze_live_ranges(&program, &liveness).unwrap();
        let availability = materialize_allocator_availability(
            environment.identity(),
            environment.target(),
            environment.physical(),
            environment.constraints(),
            environment.reservations(),
            &environment.allocation_constraint_keys(),
            AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1,
        )
        .unwrap();
        let legality = analyze_allocation_legality(
            &ranges,
            &availability,
            environment.identity(),
            environment.physical(),
            environment.constraints(),
            environment.reservations(),
            &environment.allocation_constraint_keys(),
        )
        .unwrap();
        let mut pressure = Vec::new();
        let initial_err = compute_function(
            0,
            &legality.plan().functions[0],
            &ranges.plan().functions[0],
            Some(&program.plan.functions[0]),
            environment.physical(),
            Some(&mut pressure),
        )
        .unwrap_err();
        pressure.reverse();
        pressure.pop();
        let budget =
            OptimizationWorkBudget::new(1 << 20, 1 << 20, 1 << 30, 1 << 20, 1 << 20).unwrap();
        let recovered = recover_single_function(SingleFunctionRecoveryInput {
            function_index: 0,
            initial_program: program.clone(),
            initial_facts: UnsealedRecoveryFacts::from_validated(&liveness, &ranges, &legality),
            initial_failure: initial_err,
            pending_pressure: pressure,
            environment,
            availability: &availability,
            budget,
        })
        .unwrap();
        let mut final_plan = (*program.plan).clone();
        final_plan.functions = selected_instructions::SelectedFunctions::from_single_shared(
            Arc::clone(&recovered.function),
        );
        let range_plan = selected_instructions::LiveRangePlan {
            selected: Arc::new(final_plan.clone()),
            optimization_unit: program.optimization_unit,
            work_schedule: program.work_schedule,
            target: environment.target(),
            functions: vec![Arc::clone(&recovered.ranges)],
        };
        let home_plan = register_homes::RegisterHomePlan {
            selected: Arc::new(final_plan.clone()),
            register_environment: environment.identity(),
            allocator_availability: availability.receipt().identity(),
            functions: vec![recovered.homes],
        };
        verify_post_allocation_invariants(&final_plan, &range_plan, &home_plan, environment)
            .unwrap();
        (*recovered.function).clone()
    }

    /// A spilled value used multiple times in a low-pressure burst before a
    /// high-pressure peak window and multiple times in a low-pressure burst
    /// after the peak window must be loaded once per low-pressure burst
    /// (instead of once per individual use) on both x86-64 and AArch64.
    #[test]
    fn low_pressure_bursts_around_peak_window_share_one_reload_per_burst() {
        for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
            let environment = baseline_target_register_environment(target).unwrap();
            let keys = environment.selected_keys();
            let gpr_class = environment
                .constraint(keys.materialize_i64)
                .unwrap()
                .operands[0]
                .class;
            let capacity = gpr_capacity(&environment, gpr_class);
            // `capacity` peak values plus `seed` and `victim` exceed capacity by 1
            // (so spilling `victim` alone makes the peak window colorable when its
            // reload span is closed around the peak window).
            let peak_count = (capacity - 1) as u32;
            let arg0_view = environment.constraint(keys.call_unit[1]).unwrap().operands[0]
                .fixed_view
                .unwrap();

            let mut next_instruction = 0u32;
            let mut next_register = 0u32;
            let mut virtual_registers = Vec::new();
            let mut push_inst = |key, kind, ops: &[VirtualRegisterId]| {
                let inst = make_inst(next_instruction, &environment, key, kind, ops);
                next_instruction += 1;
                inst
            };

            let seed = VirtualRegisterId(next_register);
            next_register += 1;
            virtual_registers.push(VirtualRegister {
                id: seed,
                class: gpr_class,
                scalar_type: unsigned64(),
                origin: VirtualRegisterOrigin::EntryParameter {
                    source_value: ValueId::new(1000).unwrap(),
                    parameter_index: 0,
                },
                definition_site: None,
                entry_fixed_view: Some(arg0_view),
            });

            // Block 0 (entry): compute non-rematerializable `victim = seed + seed`.
            let victim_copy = VirtualRegisterId(next_register);
            next_register += 1;
            let copy_instruction = push_inst(
                keys.copy_i64,
                SelectedInstructionKind::CopyI64,
                &[seed, victim_copy],
            );
            virtual_registers.push(make_vreg(victim_copy.0, gpr_class, copy_instruction.id.0));

            let victim = VirtualRegisterId(next_register);
            next_register += 1;
            let def_instruction = push_inst(
                keys.add_i64,
                SelectedInstructionKind::WrappingAddI64,
                &[victim_copy, seed, victim],
            );
            virtual_registers.push(make_vreg(victim.0, gpr_class, def_instruction.id.0));

            let entry_jump = push_inst(keys.jump, SelectedInstructionKind::Jump, &[]);

            // Block 1 (hot loop body):
            // 1. Low-pressure burst 1: 3 consecutive uses of `victim` (indices 0, 1, 2).
            let mut body_insts = Vec::new();
            for _ in 0..3 {
                body_insts.push(push_inst(
                    keys.compare_i64_zero,
                    SelectedInstructionKind::CompareI64Zero,
                    &[victim],
                ));
            }
            // 2. High-pressure peak window: `peak_count` simultaneously live values
            //    (each heavily used inside the peak window so `victim` is the natural
            //    spill candidate).
            let mut peak_regs = Vec::with_capacity(peak_count as usize);
            let mut chain_prev = seed;
            for _ in 0..peak_count {
                let copy_register = VirtualRegisterId(next_register);
                next_register += 1;
                let copy_op = push_inst(
                    keys.copy_i64,
                    SelectedInstructionKind::CopyI64,
                    &[chain_prev, copy_register],
                );
                virtual_registers.push(make_vreg(copy_register.0, gpr_class, copy_op.id.0));
                body_insts.push(copy_op);

                let peak_register = VirtualRegisterId(next_register);
                next_register += 1;
                let add_op = push_inst(
                    keys.add_i64,
                    SelectedInstructionKind::WrappingAddI64,
                    &[copy_register, seed, peak_register],
                );
                virtual_registers.push(make_vreg(peak_register.0, gpr_class, add_op.id.0));
                body_insts.push(add_op);
                peak_regs.push(peak_register);
                chain_prev = peak_register;
            }
            for _ in 0..8 {
                for &peak_register in &peak_regs {
                    body_insts.push(push_inst(
                        keys.compare_i64_zero,
                        SelectedInstructionKind::CompareI64Zero,
                        &[peak_register],
                    ));
                }
            }
            // 3. Low-pressure burst 2: 3 consecutive uses of `victim` after the peak window.
            let burst2_start = body_insts.len();
            for _ in 0..3 {
                body_insts.push(push_inst(
                    keys.compare_i64_zero,
                    SelectedInstructionKind::CompareI64Zero,
                    &[victim],
                ));
            }
            let body_branch = push_inst(
                keys.conditional_branch,
                SelectedInstructionKind::ConditionalBranchZero,
                &[],
            );
            let return_instruction =
                push_inst(keys.return_unit, SelectedInstructionKind::ReturnUnit, &[]);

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

            let function = SelectedFunction {
                contracts: Arc::new(SelectedFunctionContracts {
                    payloads: Default::default(),
                    machine: MachineId::new(1).unwrap(),
                    attachment: None,
                    provenance: Default::default(),
                    structural: None,
                    structural_block_parameters: Vec::new(),
                    local_storage_slots: Vec::new(),
                    outgoing_arguments: Vec::new(),
                    calls: Vec::new(),
                    normalized_foreign_calls: Vec::new(),
                    memory_accesses: Vec::new(),
                    boundary_settlements: Vec::new(),
                    virtual_registers,
                }),
                entry_block: SelectedBlockId(0),
                blocks: SelectedBlocks::from(vec![
                    SelectedBlock {
                        id: SelectedBlockId(0),
                        origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                        instructions: vec![copy_instruction, def_instruction],
                        terminator: SelectedTerminator::Jump {
                            instruction: entry_jump,
                            successor: make_succ(1, 1),
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(1),
                        origin: SelectedBlockOrigin::Source(BlockId::new(2).unwrap()),
                        instructions: body_insts,
                        terminator: SelectedTerminator::ConditionalBranchZero {
                            instruction: body_branch,
                            when_zero: make_succ(2, 2),
                            when_nonzero: make_succ(3, 1),
                        },
                    },
                    SelectedBlock {
                        id: SelectedBlockId(2),
                        origin: SelectedBlockOrigin::Source(BlockId::new(3).unwrap()),
                        instructions: Vec::new(),
                        terminator: SelectedTerminator::Return {
                            instruction: return_instruction,
                            psi_return_edge: EdgeId::new(4).unwrap(),
                        },
                    },
                ]),
            };

            let program = wrap_program(target, function);
            let liveness = analyze_liveness(&program).unwrap();
            let ranges = analyze_live_ranges(&program, &liveness).unwrap();
            let func = &program.plan.functions[0];
            let victim_vreg = func.virtual_register(victim).unwrap();
            let constraints =
                verify_spill_constraints(&environment, victim_vreg, SpillWidth::Word, false)
                    .unwrap();
            let scanned = VictimUses {
                victim: victim_vreg,
                lineage: VictimLineage::Scalar(ValueId::new(u64::from(victim.0) + 1).unwrap()),
                width: SpillWidth::Word,
                scalar_float_scratch_def: false,
                block_index: 0,
                has_pre_origin_use_in_def_block: false,
                definitions: Vec::new(),
                self_pass_edges: Vec::new(),
                structural_uses: Vec::new(),
                resident_bindings: Vec::new(),
                uses: 6,
                use_blocks: vec![1],
                use_positions: vec![
                    BlockUsePositions::default(),
                    BlockUsePositions {
                        unpinned: vec![0, 1, 2, burst2_start, burst2_start + 1, burst2_start + 2],
                        flexible: true,
                        ..Default::default()
                    },
                    BlockUsePositions::default(),
                ],
                retained_uses: Vec::new(),
                dedicated_tie_uses: SparseBlockLists::empty(),
                redefinitions: SparseBlockLists::empty(),
                register_instruction_spans: Vec::new(),
            };

            // Without live-range pressure data, no span closes exist in the call-free loop body.
            let plan_without_pressure = plan_reload_spans(
                func,
                &environment,
                RuntimeSpillSpanPolicy::UnitWriteBounded,
                &constraints,
                &scanned,
                None,
                None,
            );
            assert!(plan_without_pressure.shared_reload[1]);
            assert!(plan_without_pressure.span_closes.block_slice(1).is_empty());

            // With live-range pressure data, the span stays open across burst 1 (0..=2)
            // and burst 2 (burst2_start..), closing only inside the peak-pressure window.
            let plan_with_pressure = plan_reload_spans(
                func,
                &environment,
                RuntimeSpillSpanPolicy::UnitWriteBounded,
                &constraints,
                &scanned,
                Some(&ranges.plan().functions[0]),
                None,
            );
            assert!(plan_with_pressure.shared_reload[1]);
            let closes = plan_with_pressure.span_closes.block_slice(1);
            assert!(
                !closes.is_empty(),
                "{target:?}: expected pressure span closes inside the peak window"
            );
            assert!(
                closes
                    .iter()
                    .all(|&index| index >= 3 && index < burst2_start),
                "{target:?}: expected all closes strictly inside the peak window (3..{burst2_start}), got {closes:?}"
            );

            // Direct spill with live-range pressure data must emit exactly 2 reloads
            // in the loop body (1 for burst 1 + 1 for burst 2), rather than 1 reload
            // spanning the peak window or 6 per-use reloads.
            let dominance = BlockDominance::of_function(0, func).unwrap();
            let budget =
                OptimizationWorkBudget::new(1 << 20, 1 << 20, 1 << 30, 1 << 20, 1 << 20).unwrap();
            let (spilled_with_pressure, _) =
                crate::allocation::rewrites::runtime_spill::rewrite::spill_at_pressure(
                    &program,
                    0,
                    victim,
                    &environment,
                    &dominance,
                    crate::allocation::rewrites::runtime_spill::RuntimeSpillOptions {
                        pressure_block: Some(SelectedBlockId(1)),
                        ranges: Some(&ranges.plan().functions[0]),
                        ..crate::allocation::rewrites::runtime_spill::RuntimeSpillOptions::new(
                            RuntimeSpillSpanPolicy::UnitWriteBounded,
                            budget,
                        )
                    },
                )
                .unwrap();
            let count_victim_reloads = |body: &SelectedFunction| {
                body.blocks[1]
                    .instructions
                    .iter()
                    .filter(|inst| {
                        matches!(
                            inst.kind,
                            SelectedInstructionKind::Load64Frame {
                                slot: packed,
                                ..
                            } if matches!(packed.expand(), selected_instructions::FrameStorageSlotId::Local(LocalStorageSlotId::Spill {register}) if register == victim)
                        )
                    })
                    .count()
            };
            assert_eq!(
                count_victim_reloads(&spilled_with_pressure.selected_plan().functions[0]),
                2,
                "{target:?}: pressure-aware spill must emit 1 reload per low-pressure burst (2 total, not 6 per-use reloads)"
            );

            // End-to-end recovery must succeed, pass post-allocation invariants,
            // and keep `victim`'s loop reloads localized to at most 1 per burst
            // (1..=2 reloads, never 6 per-use reloads).
            let recovered = recover_and_verify(program, &environment);
            let victim_reloads_in_loop = count_victim_reloads(&recovered);
            assert!(
                (1..=2).contains(&victim_reloads_in_loop),
                "{target:?}: expected 1..=2 burst reloads (not 6 per-use reloads), got {victim_reloads_in_loop}"
            );
        }
    }

    /// Negative twin: when no register is free across a burst of uses,
    /// pressure-aware span closing must close the span at every saturated
    /// instruction (fail closed) and full recovery must still pass all
    /// post-allocation invariants without clobbering any live register.
    #[test]
    fn saturated_burst_closes_span_and_recovers_without_clobbering() {
        let target = NativeTarget::linux_x64();
        let environment = baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let gpr_class = environment
            .constraint(keys.materialize_i64)
            .unwrap()
            .operands[0]
            .class;
        let capacity = gpr_capacity(&environment, gpr_class);
        let live_crowd = (capacity + 1) as u32;
        let arg0_view = environment.constraint(keys.call_unit[1]).unwrap().operands[0]
            .fixed_view
            .unwrap();

        let mut next_instruction = 0u32;
        let mut next_register = 0u32;
        let mut virtual_registers = Vec::new();
        let mut instructions = Vec::new();
        let mut push_inst = |key, kind, ops: &[VirtualRegisterId]| {
            let inst = make_inst(next_instruction, &environment, key, kind, ops);
            next_instruction += 1;
            inst
        };

        let seed = VirtualRegisterId(next_register);
        next_register += 1;
        virtual_registers.push(VirtualRegister {
            id: seed,
            class: gpr_class,
            scalar_type: unsigned64(),
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(2000).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: Some(arg0_view),
        });

        let victim_copy = VirtualRegisterId(next_register);
        next_register += 1;
        let copy_op = push_inst(
            keys.copy_i64,
            SelectedInstructionKind::CopyI64,
            &[seed, victim_copy],
        );
        virtual_registers.push(make_vreg(victim_copy.0, gpr_class, copy_op.id.0));
        instructions.push(copy_op);

        let victim = VirtualRegisterId(next_register);
        next_register += 1;
        let victim_def = push_inst(
            keys.add_i64,
            SelectedInstructionKind::WrappingAddI64,
            &[victim_copy, seed, victim],
        );
        virtual_registers.push(make_vreg(victim.0, gpr_class, victim_def.id.0));
        instructions.push(victim_def);

        // Occupy every allocatable GPR across the entire upcoming burst of `victim` uses.
        let mut crowd_regs = Vec::with_capacity(live_crowd as usize);
        let mut chain_prev = seed;
        for _ in 0..live_crowd {
            let copy_register = VirtualRegisterId(next_register);
            next_register += 1;
            let copy_i = push_inst(
                keys.copy_i64,
                SelectedInstructionKind::CopyI64,
                &[chain_prev, copy_register],
            );
            virtual_registers.push(make_vreg(copy_register.0, gpr_class, copy_i.id.0));
            instructions.push(copy_i);

            let crowd_register = VirtualRegisterId(next_register);
            next_register += 1;
            let add_i = push_inst(
                keys.add_i64,
                SelectedInstructionKind::WrappingAddI64,
                &[copy_register, seed, crowd_register],
            );
            virtual_registers.push(make_vreg(crowd_register.0, gpr_class, add_i.id.0));
            instructions.push(add_i);
            crowd_regs.push(crowd_register);
            chain_prev = crowd_register;
        }

        // 3 consecutive uses of `victim` while all `crowd_regs` remain live.
        let burst_start = instructions.len();
        for _ in 0..3 {
            instructions.push(push_inst(
                keys.compare_i64_zero,
                SelectedInstructionKind::CompareI64Zero,
                &[victim],
            ));
        }
        // Consume all `crowd_regs` after the burst so they stay live across it.
        for &crowd_register in &crowd_regs {
            instructions.push(push_inst(
                keys.compare_i64_zero,
                SelectedInstructionKind::CompareI64Zero,
                &[crowd_register],
            ));
        }
        let return_instruction =
            push_inst(keys.return_unit, SelectedInstructionKind::ReturnUnit, &[]);

        let function = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers,
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions,
                terminator: SelectedTerminator::Return {
                    instruction: return_instruction,
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]),
        };

        let program = wrap_program(target, function);
        let liveness = analyze_liveness(&program).unwrap();
        let ranges = analyze_live_ranges(&program, &liveness).unwrap();
        let func = &program.plan.functions[0];
        let victim_vreg = func.virtual_register(victim).unwrap();
        let constraints =
            verify_spill_constraints(&environment, victim_vreg, SpillWidth::Word, false).unwrap();
        let scanned = VictimUses {
            victim: victim_vreg,
            lineage: VictimLineage::Scalar(ValueId::new(u64::from(victim.0) + 1).unwrap()),
            width: SpillWidth::Word,
            scalar_float_scratch_def: false,
            block_index: 0,
            has_pre_origin_use_in_def_block: false,
            definitions: Vec::new(),
            self_pass_edges: Vec::new(),
            structural_uses: Vec::new(),
            resident_bindings: Vec::new(),
            uses: 3,
            use_blocks: vec![0],
            use_positions: vec![BlockUsePositions {
                unpinned: vec![burst_start, burst_start + 1, burst_start + 2],
                flexible: true,
                ..Default::default()
            }],
            retained_uses: Vec::new(),
            dedicated_tie_uses: SparseBlockLists::empty(),
            redefinitions: SparseBlockLists::empty(),
            register_instruction_spans: Vec::new(),
        };

        let plan = plan_reload_spans(
            func,
            &environment,
            RuntimeSpillSpanPolicy::UnitWriteBounded,
            &constraints,
            &scanned,
            Some(&ranges.plan().functions[0]),
            None,
        );
        let closes = plan.span_closes.block_slice(0);
        // Every gap inside the saturated burst must be closed (fail closed).
        assert!(closes.contains(&burst_start));
        assert!(closes.contains(&(burst_start + 1)));

        // Full recovery must succeed and satisfy all post-allocation invariants.
        let _ = BlockDominance::of_function(0, func).unwrap();
        let _recovered = recover_and_verify(program, &environment);
    }

    /// Negative twin: a redefinition of the spilled value in the middle of a
    /// low-pressure burst must close the shared reload span so subsequent uses
    /// reload the updated value rather than reusing the stale cached register.
    #[test]
    fn redefinition_inside_low_pressure_burst_closes_shared_reload_span() {
        let target = NativeTarget::linux_x64();
        let environment = baseline_target_register_environment(target).unwrap();
        let keys = environment.selected_keys();
        let gpr_class = environment
            .constraint(keys.materialize_i64)
            .unwrap()
            .operands[0]
            .class;

        let victim = VirtualRegister {
            id: VirtualRegisterId(0),
            class: gpr_class,
            scalar_type: unsigned64(),
            origin: VirtualRegisterOrigin::EntryParameter {
                source_value: ValueId::new(1).unwrap(),
                parameter_index: 0,
            },
            definition_site: None,
            entry_fixed_view: None,
        };
        let instructions = vec![
            make_inst(
                0,
                &environment,
                keys.compare_i64_zero,
                SelectedInstructionKind::CompareI64Zero,
                &[victim.id],
            ),
            make_inst(
                1,
                &environment,
                keys.compare_i64_zero,
                SelectedInstructionKind::CompareI64Zero,
                &[victim.id],
            ),
            make_inst(
                2,
                &environment,
                keys.materialize_i64,
                SelectedInstructionKind::MaterializeI64 {
                    value: selected_instructions::SelectedInt64Immediate::unsigned(42),
                },
                &[victim.id],
            ),
            make_inst(
                3,
                &environment,
                keys.compare_i64_zero,
                SelectedInstructionKind::CompareI64Zero,
                &[victim.id],
            ),
            make_inst(
                4,
                &environment,
                keys.compare_i64_zero,
                SelectedInstructionKind::CompareI64Zero,
                &[victim.id],
            ),
        ];
        let return_instruction = make_inst(
            5,
            &environment,
            keys.return_unit,
            SelectedInstructionKind::ReturnUnit,
            &[],
        );

        let function = SelectedFunction {
            contracts: Arc::new(SelectedFunctionContracts {
                payloads: Default::default(),
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                structural: None,
                structural_block_parameters: Vec::new(),
                local_storage_slots: Vec::new(),
                outgoing_arguments: Vec::new(),
                calls: Vec::new(),
                normalized_foreign_calls: Vec::new(),
                memory_accesses: Vec::new(),
                boundary_settlements: Vec::new(),
                virtual_registers: vec![victim.clone()],
            }),
            entry_block: SelectedBlockId(0),
            blocks: SelectedBlocks::from(vec![SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                instructions,
                terminator: SelectedTerminator::Return {
                    instruction: return_instruction,
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            }]),
        };

        let program = wrap_program(target, function);
        let liveness = analyze_liveness(&program).unwrap();
        let ranges = analyze_live_ranges(&program, &liveness).unwrap();
        let func = &program.plan.functions[0];
        let constraints =
            verify_spill_constraints(&environment, &victim, SpillWidth::Word, false).unwrap();
        let mut redefinitions = SparseBlockLists::empty();
        let start = redefinitions.begin_block();
        redefinitions.push_item(2);
        redefinitions.finish_block(0, start);
        let scanned = VictimUses {
            victim: &victim,
            lineage: VictimLineage::Scalar(ValueId::new(1).unwrap()),
            width: SpillWidth::Word,
            scalar_float_scratch_def: false,
            block_index: 0,
            has_pre_origin_use_in_def_block: false,
            definitions: Vec::new(),
            self_pass_edges: Vec::new(),
            structural_uses: Vec::new(),
            resident_bindings: Vec::new(),
            uses: 4,
            use_blocks: vec![0],
            use_positions: vec![BlockUsePositions {
                unpinned: vec![0, 1, 3, 4],
                flexible: true,
                ..Default::default()
            }],
            retained_uses: Vec::new(),
            dedicated_tie_uses: SparseBlockLists::empty(),
            redefinitions,
            register_instruction_spans: Vec::new(),
        };

        let plan = plan_reload_spans(
            func,
            &environment,
            RuntimeSpillSpanPolicy::UnitWriteBounded,
            &constraints,
            &scanned,
            Some(&ranges.plan().functions[0]),
            None,
        );
        assert!(plan.shared_reload[0]);
        assert_eq!(plan.span_closes.block_slice(0), &[2]);
    }
}
