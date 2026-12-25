// Per-function cache of legal physical register view sets partitioned by
// register class, architectural-unit boundary cell, and block.

use std::sync::Arc;

use register_model::{
    RegisterMask, RegisterView, RegisterViewId, ValidatedPhysicalRegisterModel,
    ValidatedRegisterReservationProfile,
};
use selected_instructions::SelectedBlockId;

use crate::{AllocationLegalityError, allocator_availability::ViewSet};
use selected_instructions::{
    ArchitecturalUnitLiveRange, FunctionLiveRanges, LiveRangePoint, VirtualLiveRange,
};

// Cached unconstrained candidate state for one `(class, boundary_cell)`.
// Separating `AllBaseViews` and `SingleBlock` avoids allocating a `Vec` when a
// cell has no active architectural units or is only queried in one block.
#[derive(Clone, Default)]
enum CellCandidates {
    #[default]
    Unknown,
    AllBaseViews, // No architectural unit for this class is active at this cell in any block.
    SingleBlock(SelectedBlockId, Arc<[RegisterViewId]>), // First block queried for this cell; promoted to `PerBlock` on a second block.
    PerBlock(Vec<(SelectedBlockId, Arc<[RegisterViewId]>)>), // Distinct candidate sets when multiple blocks share a boundary cell.
}

/// Owned, lifetime-free backing buffers for `CandidateViews` recycled across
/// classes and functions inside `LegalityScratch`.
#[derive(Default)]
pub(super) struct CandidateViewsScratch {
    arch_unit_indices: Vec<usize>,
    boundaries: Vec<LiveRangePoint>,
    cell_masks: Vec<RegisterMask>,
    read_boundaries: Vec<LiveRangePoint>,
    read_views: Vec<Arc<[RegisterViewId]>>,
    mask_views: Vec<(RegisterMask, Arc<[RegisterViewId]>)>,
    write_mask_views: Vec<(RegisterMask, Arc<[RegisterViewId]>)>,
    cells: Vec<CellCandidates>,
    write_cells: Vec<CellCandidates>,
    singleton_views: Vec<Option<Arc<[RegisterViewId]>>>,
}

pub(super) struct CandidateViews<'a> {
    function: &'a FunctionLiveRanges,
    physical: &'a ValidatedPhysicalRegisterModel,
    reservations: &'a ValidatedRegisterReservationProfile,
    base: &'a ViewSet,
    arch_unit_indices: Vec<usize>,
    boundaries: Vec<LiveRangePoint>,
    cell_masks: Vec<RegisterMask>,
    read_boundaries: Vec<LiveRangePoint>,
    read_views: Vec<Arc<[RegisterViewId]>>,
    mask_views: Vec<(RegisterMask, Arc<[RegisterViewId]>)>,
    write_mask_views: Vec<(RegisterMask, Arc<[RegisterViewId]>)>,
    cells: Vec<CellCandidates>,
    write_cells: Vec<CellCandidates>,
    singleton_views: Vec<Option<Arc<[RegisterViewId]>>>,
}

impl<'a> CandidateViews<'a> {
    pub(super) fn into_scratch(self) -> CandidateViewsScratch {
        CandidateViewsScratch {
            arch_unit_indices: self.arch_unit_indices,
            boundaries: self.boundaries,
            cell_masks: self.cell_masks,
            read_boundaries: self.read_boundaries,
            read_views: self.read_views,
            mask_views: self.mask_views,
            write_mask_views: self.write_mask_views,
            cells: self.cells,
            write_cells: self.write_cells,
            singleton_views: self.singleton_views,
        }
    }

    #[cfg(test)]
    pub(super) fn new(
        function: &'a FunctionLiveRanges,
        base: &'a ViewSet,
        physical: &'a ValidatedPhysicalRegisterModel,
        reservations: &'a ValidatedRegisterReservationProfile,
    ) -> Self {
        Self::new_reusing(
            function,
            base,
            physical,
            reservations,
            CandidateViewsScratch::default(),
        )
    }

    pub(super) fn new_reusing(
        function: &'a FunctionLiveRanges,
        base: &'a ViewSet,
        physical: &'a ValidatedPhysicalRegisterModel,
        reservations: &'a ValidatedRegisterReservationProfile,
        mut recycled: CandidateViewsScratch,
    ) -> Self {
        recycled.arch_unit_indices.clear();
        let mut arch_unit_indices = recycled.arch_unit_indices;
        recycled.boundaries.clear();
        let mut boundaries = recycled.boundaries;
        for (unit_index, unit) in function.architectural_units.iter().enumerate() {
            if !base.contains_unit(unit.unit) {
                continue;
            }
            arch_unit_indices.push(unit_index);
            for fragment in function.arch_fragments(unit) {
                boundaries.extend([fragment.start, fragment.end]);
            }
            for action in function.arch_actions(unit) {
                boundaries.push(action.point);
                if let Some(end) = action.point.0.checked_add(1) {
                    boundaries.push(LiveRangePoint(end));
                }
            }
        }
        if !boundaries.is_sorted() {
            boundaries.sort_unstable();
        }
        boundaries.dedup();
        let cell_count = boundaries.len() + 1;
        let mut cell_masks = recycled.cell_masks;
        let use_cell_masks = if base.masks.is_some() {
            fill_disjoint_cell_masks(function, &arch_unit_indices, &boundaries, &mut cell_masks)
        } else {
            cell_masks.clear();
            false
        };
        let mut mask_views = recycled.mask_views;
        mask_views.clear();
        let mut write_mask_views = recycled.write_mask_views;
        write_mask_views.clear();
        let mut read_boundaries = recycled.read_boundaries;
        read_boundaries.clear();
        let mut read_views = recycled.read_views;
        read_views.clear();
        if use_cell_masks {
            fill_merged_read_runs(
                base,
                &boundaries,
                &cell_masks,
                &mut mask_views,
                &mut read_boundaries,
                &mut read_views,
            );
        }
        let mut cells = recycled.cells;
        cells.clear();
        if !use_cell_masks {
            cells.resize(cell_count, CellCandidates::Unknown);
        }
        let mut write_cells = recycled.write_cells;
        write_cells.clear();
        if !use_cell_masks && base.extra_writes {
            write_cells.resize(cell_count, CellCandidates::Unknown);
        }
        let mut singleton_views = recycled.singleton_views;
        singleton_views.clear();
        Self {
            function,
            physical,
            reservations,
            base,
            arch_unit_indices,
            boundaries,
            cell_masks,
            read_boundaries,
            read_views,
            mask_views,
            write_mask_views,
            cells,
            write_cells,
            singleton_views,
        }
    }

    pub(super) fn has_extra_write_units(&self) -> bool {
        self.base.extra_writes
    }

    pub(super) fn physical(&self) -> &'a ValidatedPhysicalRegisterModel {
        self.physical
    }

    pub(super) fn boundaries(&self) -> &[LiveRangePoint] {
        &self.boundaries
    }

    pub(super) fn read_runs(&self) -> Option<(&[LiveRangePoint], &[Arc<[RegisterViewId]>])> {
        (!self.read_views.is_empty()).then_some((&self.read_boundaries, &self.read_views))
    }

    /// Borrow-split helper for `live_points`: returns the pre-merged read run at
    /// `run_index` when `!is_write`, or computes write candidates via `cell_masks`
    /// without holding an immutable borrow over `self`.
    pub(super) fn read_run_or_write_at(
        &mut self,
        function_index: usize,
        register: &VirtualLiveRange,
        block: SelectedBlockId,
        point: LiveRangePoint,
        run_index: usize,
        is_write: bool,
    ) -> Result<&Arc<[RegisterViewId]>, AllocationLegalityError> {
        if !is_write {
            return Ok(&self.read_views[run_index]);
        }
        let cell = self
            .boundaries
            .partition_point(|boundary| *boundary <= point);
        self.candidates_at_cell(function_index, register, block, point, cell, None, true)
    }

    pub(super) fn candidates_at(
        &mut self,
        function_index: usize,
        register: &VirtualLiveRange,
        block: SelectedBlockId,
        point: LiveRangePoint,
        fixed: Option<RegisterViewId>,
        is_write: bool,
    ) -> Result<&Arc<[RegisterViewId]>, AllocationLegalityError> {
        let cell = self
            .boundaries
            .partition_point(|boundary| *boundary <= point);
        self.candidates_at_cell(
            function_index,
            register,
            block,
            point,
            cell,
            fixed,
            is_write,
        )
    }

    pub(super) fn candidates_at_cell(
        &mut self,
        function_index: usize,
        register: &VirtualLiveRange,
        block: SelectedBlockId,
        point: LiveRangePoint,
        cell: usize,
        fixed: Option<RegisterViewId>,
        is_write: bool,
    ) -> Result<&Arc<[RegisterViewId]>, AllocationLegalityError> {
        if let Some(fixed) = fixed {
            // No ABI or fixed-register constraint can grant EVEX.VL.
            if target_x86_64::X86VectorBank::requires_vl(self.physical, fixed) {
                return Err(AllocationLegalityError::IllegalFixedView {
                    function: function_index,
                    register: register.virtual_register.0,
                    view: fixed.0,
                });
            }
            let view_id = fixed_candidate(
                function_index,
                register,
                block,
                point,
                fixed,
                self.function,
                self.physical,
                self.reservations,
                is_write,
            )?;
            let class = &self.physical.model().classes[usize::from(register.class.0)];
            if self.singleton_views.is_empty() {
                self.singleton_views.resize(class.views.len(), None);
            }
            let index = class
                .views
                .binary_search(&view_id)
                .expect("validated class membership");
            let slot = &mut self.singleton_views[index];
            return Ok(slot.get_or_insert_with(|| Arc::from([view_id])));
        }
        let check_write_units = is_write && self.base.extra_writes;
        if let Some(&active_mask) = self.cell_masks.get(cell) {
            return Ok(self.views_for_mask(active_mask, check_write_units));
        }
        let cells_slot = if check_write_units {
            &self.write_cells[cell]
        } else {
            &self.cells[cell]
        };
        if matches!(cells_slot, CellCandidates::Unknown) {
            let any_active_at_point = self.arch_unit_indices.iter().any(|&unit_index| {
                unit_active_at_point(
                    self.function,
                    &self.function.architectural_units[unit_index],
                    point,
                )
            });
            let next_state = if !any_active_at_point {
                CellCandidates::AllBaseViews
            } else {
                let computed = self.compute_cell_candidates(block, point, check_write_units);
                CellCandidates::SingleBlock(block, computed)
            };
            if check_write_units {
                self.write_cells[cell] = next_state;
            } else {
                self.cells[cell] = next_state;
            }
        }
        let needs_per_block_insert = {
            let slot = if check_write_units {
                &self.write_cells[cell]
            } else {
                &self.cells[cell]
            };
            match slot {
                CellCandidates::AllBaseViews => false,
                CellCandidates::SingleBlock(stored_block, _) => *stored_block != block,
                CellCandidates::PerBlock(bucket) => {
                    !bucket.iter().any(|(entry_block, _)| *entry_block == block)
                }
                CellCandidates::Unknown => unreachable!(),
            }
        };
        if needs_per_block_insert {
            let computed = self.compute_cell_candidates(block, point, check_write_units);
            let slot = if check_write_units {
                &mut self.write_cells[cell]
            } else {
                &mut self.cells[cell]
            };
            match slot {
                CellCandidates::SingleBlock(_, _) => {
                    let prev = std::mem::take(slot);
                    let CellCandidates::SingleBlock(prev_block, prev_arc) = prev else {
                        unreachable!()
                    };
                    *slot =
                        CellCandidates::PerBlock(vec![(prev_block, prev_arc), (block, computed)]);
                }
                CellCandidates::PerBlock(bucket) => {
                    bucket.push((block, computed));
                }
                CellCandidates::AllBaseViews | CellCandidates::Unknown => unreachable!(),
            }
        }
        let slot = if check_write_units {
            &self.write_cells[cell]
        } else {
            &self.cells[cell]
        };
        match slot {
            CellCandidates::AllBaseViews => Ok(&self.base.views),
            CellCandidates::SingleBlock(_, stored_views) => Ok(stored_views),
            CellCandidates::PerBlock(bucket) => Ok(&bucket
                .iter()
                .find(|(entry_block, _)| *entry_block == block)
                .expect("inserted cell candidate")
                .1),
            CellCandidates::Unknown => unreachable!(),
        }
    }

    fn views_for_mask(
        &mut self,
        active_mask: RegisterMask,
        check_write_units: bool,
    ) -> &Arc<[RegisterViewId]> {
        if active_mask == RegisterMask::EMPTY {
            return &self.base.views;
        }
        let table = if check_write_units {
            &mut self.write_mask_views
        } else {
            &mut self.mask_views
        };
        if let Some(entry_position) = table.iter().rposition(|(mask, _)| *mask == active_mask) {
            return &table[entry_position].1;
        }
        let masks = self
            .base
            .masks
            .as_ref()
            .expect("cell_masks requires RegisterMask table");
        let filtered: Arc<[RegisterViewId]> = self
            .base
            .views
            .iter()
            .zip(masks.iter())
            .filter_map(|(&view_id, &(read_mask, write_mask))| {
                let mask = if check_write_units {
                    write_mask
                } else {
                    read_mask
                };
                (!mask.intersects(active_mask)).then_some(view_id)
            })
            .collect();
        table.push((active_mask, filtered));
        &table[table.len() - 1].1
    }

    fn compute_cell_candidates(
        &mut self,
        block: SelectedBlockId,
        point: LiveRangePoint,
        check_write_units: bool,
    ) -> Arc<[RegisterViewId]> {
        if self.base.masks.is_some() {
            let mut active_mask = RegisterMask::EMPTY;
            for &unit_index in &self.arch_unit_indices {
                let unit = &self.function.architectural_units[unit_index];
                if unit_active_in_block_at_point(self.function, unit, block, point) {
                    active_mask.set(usize::from(unit.unit.0));
                }
            }
            Arc::clone(self.views_for_mask(active_mask, check_write_units))
        } else {
            unconstrained(
                &self.base.views,
                block,
                point,
                self.function,
                self.physical,
                self.reservations,
                check_write_units,
            )
            .into()
        }
    }
}

fn fill_merged_read_runs(
    base: &ViewSet,
    boundaries: &[LiveRangePoint],
    cell_masks: &[RegisterMask],
    mask_views: &mut Vec<(RegisterMask, Arc<[RegisterViewId]>)>,
    read_boundaries: &mut Vec<LiveRangePoint>,
    read_views: &mut Vec<Arc<[RegisterViewId]>>,
) {
    read_boundaries.clear();
    read_views.clear();
    if boundaries.is_empty() || cell_masks.len() <= 1 {
        let views = match cell_masks.first().copied() {
            Some(mask) if mask != RegisterMask::EMPTY => resolve_mask_views(base, mask, mask_views),
            Some(_) | None => Arc::clone(&base.views),
        };
        read_views.push(views);
        return;
    }
    let masks = base
        .masks
        .as_ref()
        .expect("cell_masks requires RegisterMask table");
    let mut prev_mask = RegisterMask::EMPTY;
    let mut prev_views = Arc::clone(&base.views);
    let mut last_mask = RegisterMask::EMPTY;
    let mut last_views = Arc::clone(&base.views);
    for (cell_idx, &mask) in cell_masks.iter().enumerate() {
        let views = if mask == RegisterMask::EMPTY {
            Arc::clone(&base.views)
        } else if mask == last_mask {
            Arc::clone(&last_views)
        } else {
            let resolved = if let Some(entry_position) = mask_views
                .iter()
                .position(|(entry_mask, _)| *entry_mask == mask)
            {
                Arc::clone(&mask_views[entry_position].1)
            } else {
                let filtered: Arc<[RegisterViewId]> = base
                    .views
                    .iter()
                    .zip(masks.iter())
                    .filter_map(|(&view_id, &(read_mask, _))| {
                        (!read_mask.intersects(mask)).then_some(view_id)
                    })
                    .collect();
                mask_views.push((mask, Arc::clone(&filtered)));
                filtered
            };
            last_mask = mask;
            last_views = Arc::clone(&resolved);
            resolved
        };
        // Never merge an empty candidate cell across boundaries so `live_points`
        // preserves exact single-point `after_direct_call` checks.
        let can_merge = cell_idx > 0
            && !views.is_empty()
            && !prev_views.is_empty()
            && (mask == prev_mask
                || Arc::ptr_eq(&prev_views, &views)
                || prev_views.as_ref() == views.as_ref());
        if !can_merge {
            if cell_idx > 0 {
                read_boundaries.push(boundaries[cell_idx - 1]);
            }
            read_views.push(Arc::clone(&views));
            prev_mask = mask;
            prev_views = views;
        }
    }
}

fn resolve_mask_views(
    base: &ViewSet,
    mask: RegisterMask,
    mask_views: &mut Vec<(RegisterMask, Arc<[RegisterViewId]>)>,
) -> Arc<[RegisterViewId]> {
    if let Some(entry_position) = mask_views
        .iter()
        .position(|(entry_mask, _)| *entry_mask == mask)
    {
        return Arc::clone(&mask_views[entry_position].1);
    }
    let masks = base
        .masks
        .as_ref()
        .expect("cell_masks requires RegisterMask table");
    let filtered: Arc<[RegisterViewId]> = base
        .views
        .iter()
        .zip(masks.iter())
        .filter_map(|(&view_id, &(read_mask, _))| (!read_mask.intersects(mask)).then_some(view_id))
        .collect();
    mask_views.push((mask, Arc::clone(&filtered)));
    filtered
}

fn fill_disjoint_cell_masks(
    function: &FunctionLiveRanges,
    arch_unit_indices: &[usize],
    boundaries: &[LiveRangePoint],
    cell_masks: &mut Vec<RegisterMask>,
) -> bool {
    cell_masks.clear();
    let domains = &function.block_domains;
    if domains.is_empty() {
        return false;
    }
    let mut prev_end = LiveRangePoint(0);
    for (domain_index, domain) in domains.iter().enumerate() {
        if domain.start >= domain.end || (domain_index > 0 && domain.start < prev_end) {
            return false;
        }
        prev_end = domain.end;
    }
    let cell_count = boundaries.len() + 1;
    cell_masks.resize(cell_count, RegisterMask::EMPTY);
    if arch_unit_indices.is_empty() {
        return true;
    }
    for &unit_index in arch_unit_indices {
        let unit = &function.architectural_units[unit_index];
        let unit_bit = usize::from(unit.unit.0);
        if unit_bit >= RegisterMask::CAPACITY {
            cell_masks.clear();
            return false;
        }
        let mut mask = RegisterMask::EMPTY;
        mask.set(unit_bit);
        let mut dom_cursor = 0usize;
        let mut bound_cursor = 0usize;
        for fragment in function.arch_fragments(unit) {
            if fragment.start >= fragment.end {
                continue;
            }
            while dom_cursor < domains.len() && domains[dom_cursor].end <= fragment.start {
                dom_cursor += 1;
            }
            if dom_cursor >= domains.len() {
                cell_masks.clear();
                return false;
            }
            let dom = &domains[dom_cursor];
            if dom.block != fragment.block || fragment.start < dom.start || fragment.end > dom.end {
                cell_masks.clear();
                return false;
            }
            while bound_cursor < boundaries.len() && boundaries[bound_cursor] < fragment.start {
                bound_cursor += 1;
            }
            if bound_cursor >= boundaries.len() || boundaries[bound_cursor] != fragment.start {
                cell_masks.clear();
                return false;
            }
            let low = bound_cursor + 1;
            let mut end_cursor = bound_cursor;
            while end_cursor < boundaries.len() && boundaries[end_cursor] < fragment.end {
                end_cursor += 1;
            }
            if end_cursor >= boundaries.len() || boundaries[end_cursor] != fragment.end {
                cell_masks.clear();
                return false;
            }
            let high = end_cursor + 1;
            for slot in &mut cell_masks[low..high] {
                *slot |= mask;
            }
            bound_cursor = end_cursor;
        }
        let mut act_dom_cursor = 0usize;
        let mut act_bound_cursor = 0usize;
        for action in function.arch_actions(unit) {
            let Some(end_point) = action.point.0.checked_add(1).map(LiveRangePoint) else {
                cell_masks.clear();
                return false;
            };
            while act_dom_cursor < domains.len() && domains[act_dom_cursor].end <= action.point {
                act_dom_cursor += 1;
            }
            if act_dom_cursor >= domains.len() {
                cell_masks.clear();
                return false;
            }
            let dom = &domains[act_dom_cursor];
            if dom.block != action.block || action.point < dom.start || end_point > dom.end {
                cell_masks.clear();
                return false;
            }
            while act_bound_cursor < boundaries.len() && boundaries[act_bound_cursor] < action.point
            {
                act_bound_cursor += 1;
            }
            if act_bound_cursor >= boundaries.len() || boundaries[act_bound_cursor] != action.point
            {
                cell_masks.clear();
                return false;
            }
            cell_masks[act_bound_cursor + 1] |= mask;
        }
    }
    true
}

fn unit_active_at_point(
    function: &FunctionLiveRanges,
    row: &ArchitecturalUnitLiveRange,
    point: LiveRangePoint,
) -> bool {
    let fragments = function.arch_fragments(row);
    let frag_pos = fragments.partition_point(|fragment| fragment.start <= point);
    if frag_pos > 0 && point < fragments[frag_pos - 1].end {
        return true;
    }
    function
        .arch_actions(row)
        .binary_search_by_key(&point, |action| action.point)
        .is_ok()
}

fn unit_active_in_block_at_point(
    function: &FunctionLiveRanges,
    row: &ArchitecturalUnitLiveRange,
    block: SelectedBlockId,
    point: LiveRangePoint,
) -> bool {
    let fragments = function.arch_fragments(row);
    let frag_pos = fragments.partition_point(|fragment| fragment.start <= point);
    if frag_pos > 0 {
        let fragment = &fragments[frag_pos - 1];
        if fragment.block == block && point < fragment.end {
            return true;
        }
    }
    let actions = function.arch_actions(row);
    let act_pos = actions.partition_point(|action| action.point < point);
    actions[act_pos..]
        .iter()
        .take_while(|action| action.point == point)
        .any(|action| action.block == block)
}

fn unconstrained(
    available: &[RegisterViewId],
    block: SelectedBlockId,
    point: LiveRangePoint,
    function: &FunctionLiveRanges,
    physical: &ValidatedPhysicalRegisterModel,
    reservations: &ValidatedRegisterReservationProfile,
    check_write_units: bool,
) -> Vec<RegisterViewId> {
    available
        .iter()
        .copied()
        .filter(|view_id| {
            physical
                .model()
                .views
                .get(usize::from(view_id.0))
                .is_some_and(|view| {
                    view.id == *view_id
                        && view.allocatable
                        && !conflicts(
                            view,
                            block,
                            point,
                            function,
                            reservations,
                            check_write_units,
                        )
                })
        })
        .collect()
}

fn fixed_candidate(
    function_index: usize,
    register: &VirtualLiveRange,
    block: SelectedBlockId,
    point: LiveRangePoint,
    fixed: RegisterViewId,
    function: &FunctionLiveRanges,
    physical: &ValidatedPhysicalRegisterModel,
    reservations: &ValidatedRegisterReservationProfile,
    check_write_units: bool,
) -> Result<RegisterViewId, AllocationLegalityError> {
    let Some(view) = physical.model().views.get(usize::from(fixed.0)) else {
        return Err(AllocationLegalityError::UnknownFixedView {
            function: function_index,
            register: register.virtual_register.0,
            view: fixed.0,
        });
    };
    if view.id != fixed || view.class != register.class {
        return Err(AllocationLegalityError::UnknownFixedView {
            function: function_index,
            register: register.virtual_register.0,
            view: fixed.0,
        });
    }
    if conflicts(
        view,
        block,
        point,
        function,
        reservations,
        check_write_units,
    ) {
        return Err(AllocationLegalityError::IllegalFixedView {
            function: function_index,
            register: register.virtual_register.0,
            view: fixed.0,
        });
    }
    Ok(view.id)
}

fn conflicts(
    view: &RegisterView,
    block: SelectedBlockId,
    point: LiveRangePoint,
    function: &FunctionLiveRanges,
    reservations: &ValidatedRegisterReservationProfile,
    check_write_units: bool,
) -> bool {
    if view
        .units
        .iter()
        .chain(&view.write_units)
        .any(|unit| reservations.reserved_units().binary_search(unit).is_ok())
    {
        return true;
    }
    let unit_conflicts = |unit: &register_model::RegisterUnitId| {
        let Ok(unit_idx) = function
            .architectural_units
            .binary_search_by_key(unit, |row| row.unit)
        else {
            return false;
        };
        unit_active_in_block_at_point(
            function,
            &function.architectural_units[unit_idx],
            block,
            point,
        )
    };
    view.units.iter().any(unit_conflicts)
        || (check_write_units && view.write_units.iter().any(unit_conflicts))
}

#[cfg(test)]
mod tests {
    use super::*;
    use register_environment::baseline_target_register_environment;
    use register_homes::AllocatorAvailabilityPolicy;
    use selected_instructions::LiveRangeFragment;
    use semantic_vocabulary::MachineId;
    use target::NativeTarget;

    #[test]
    fn production_class_masks_match_full_scan_for_reads_and_writes() {
        for target in [NativeTarget::linux_x64(), NativeTarget::linux_arm64()] {
            let environment = baseline_target_register_environment(target).unwrap();
            let physical = environment.physical();
            let model = physical.model();
            assert!(model.units.len() <= RegisterMask::CAPACITY);
            assert!(model.views.len() <= RegisterMask::CAPACITY);
            let reservations = environment.reservations();
            let availability = crate::materialize_allocator_availability(
                environment.identity(),
                environment.target(),
                physical,
                environment.constraints(),
                reservations,
                &environment.allocation_constraint_keys(),
                AllocatorAvailabilityPolicy::AllEnvironmentAllocatableViewsV1,
            )
            .unwrap();
            let block = SelectedBlockId(0);
            let function = FunctionLiveRanges {
                machine: MachineId::new(1).unwrap(),
                block_domains: Vec::new(),
                virtual_registers: Vec::new(),
                architectural_units: model
                    .units
                    .iter()
                    .enumerate()
                    .map(|(idx, unit)| ArchitecturalUnitLiveRange {
                        unit: unit.id,
                        actions: selected_instructions::LiveRangeSlice::EMPTY,
                        fragments: selected_instructions::LiveRangeSlice::from_parts(idx, 1),
                        edge_connectors: selected_instructions::LiveRangeSlice::EMPTY,
                    })
                    .collect(),
                arch_actions: Box::new([]),
                arch_fragments: model
                    .units
                    .iter()
                    .map(|unit| LiveRangeFragment {
                        block,
                        start: LiveRangePoint(0),
                        end: LiveRangePoint(1 + u32::from(unit.id.0)),
                    })
                    .collect(),
                arch_edge_connectors: Box::new([]),
                virtual_occurrences: Box::new([]),
                virtual_fixed_constraints: Box::new([]),
                virtual_fragments: Box::new([]),
                virtual_edge_connectors: Box::new([]),
                tied_pairs: Vec::new(),
                edge_transfers: Vec::new(),
                copy_affinities: Vec::new(),
                consecutive_tuples: Vec::new(),
                early_clobbers: Vec::new(),
                interference: Default::default(),
            };
            let mut subset: Vec<_> = availability
                .plan()
                .classes
                .iter()
                .flat_map(|row| row.unconstrained_views.iter().step_by(2).copied())
                .collect();
            subset.sort_unstable();
            let restricted = crate::materialize_allocator_availability(
                environment.identity(),
                environment.target(),
                physical,
                environment.constraints(),
                reservations,
                &environment.allocation_constraint_keys(),
                AllocatorAvailabilityPolicy::ExplicitUnconstrainedViewAllowlistV1 { views: subset },
            )
            .unwrap();
            for policy in [&availability, &restricted] {
                for allow_vl in [false, true] {
                    for class in &model.classes {
                        let index = usize::from(class.id.0);
                        let base = policy.classes[index].get(allow_vl);
                        let mut candidates =
                            CandidateViews::new(&function, base, physical, reservations);
                        if target == NativeTarget::linux_x64()
                            && class.id == model.view_named("zmm0").unwrap().class
                        {
                            assert_eq!(candidates.arch_unit_indices.len(), 96);
                            assert!(!base.views.is_empty());
                        }
                        let available: Vec<_> = policy
                            .unconstrained_views(class.id)
                            .unwrap()
                            .iter()
                            .copied()
                            .filter(|&view| {
                                allow_vl
                                    || !target_x86_64::X86VectorBank::requires_vl(physical, view)
                            })
                            .collect();
                        assert_eq!(base.views.as_ref(), available);
                        let all = availability.classes[index].get(allow_vl);
                        let unrestricted =
                            CandidateViews::new(&function, all, physical, reservations);
                        assert_eq!(candidates.boundaries(), unrestricted.boundaries());
                        assert_eq!(base.extra_writes, all.extra_writes);
                        assert!(base.masks.is_some());
                        for point in (0..=model.units.len() as u32 + 1).map(LiveRangePoint) {
                            for write in [false, true] {
                                let actual =
                                    candidates.compute_cell_candidates(block, point, write);
                                let expected = unconstrained(
                                    &available,
                                    block,
                                    point,
                                    &function,
                                    physical,
                                    reservations,
                                    write,
                                );
                                assert_eq!(
                                    actual.as_ref(),
                                    expected,
                                    "{target:?} {:?} {point:?} write={write} allow_vl={allow_vl}",
                                    class.id
                                );
                            }
                        }
                    }
                }
            }
        }
    }
}
