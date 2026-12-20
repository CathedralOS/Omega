// Per-function cache of legal physical register view sets partitioned by
// register class, architectural-unit boundary cell, and block.

use std::sync::Arc;

use register_model::{
    RegisterClass, RegisterClassId, RegisterMask, RegisterView, RegisterViewId,
    ValidatedPhysicalRegisterModel, ValidatedRegisterReservationProfile,
};
use selected_instructions::SelectedBlockId;

use crate::{AllocationLegalityError, ValidatedAllocatorAvailability};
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

pub(super) struct CandidateViews<'a> {
    function: &'a FunctionLiveRanges,
    physical: &'a ValidatedPhysicalRegisterModel,
    reservations: &'a ValidatedRegisterReservationProfile,
    base_views_by_class: Vec<Arc<[RegisterViewId]>>, // Unconstrained, unreserved allocatable views per class id.
    base_view_mask_spans: Vec<Option<(usize, usize)>>, // `Some` slice into `base_view_masks` when class touches at most RegisterMask::CAPACITY active units; `None` falls back to `unconstrained()`.
    base_view_masks: Vec<(RegisterViewId, RegisterMask, RegisterMask)>, // `(view_id, read_unit_mask, write_unit_mask)` over `class_arch_units` bit positions.
    has_extra_write_units_by_class: Vec<bool>, // True if any view in the class has `write_units` not already in `units`.
    arch_unit_spans: Vec<(usize, usize)>,      // Per-class slices into `arch_units`.
    arch_units: Vec<usize>, // Indices into `function.architectural_units` relevant to each class.
    cell_spans: Vec<(usize, usize)>, // Per-class slices into `cells` (length = `boundaries.len() + 1`).
    cells: Vec<CellCandidates>,      // Read/use candidate cache per `(class, cell)`.
    write_cell_spans: Vec<(usize, usize)>, // Per-class slices into `write_cells` (non-empty only when `has_extra_write_units_by_class` is true).
    write_cells: Vec<CellCandidates>, // Write/def candidate cache per `(class, cell)` when write units differ from read units.
    boundary_spans: Vec<(usize, usize)>, // Per-class slices into `boundaries`.
    boundaries: Vec<LiveRangePoint>, // Sorted, deduplicated architectural-unit change points per class.
    singleton_views: Vec<Option<Arc<[RegisterViewId]>>>, // Lazily allocated 1-element `Arc` per `RegisterViewId` for fixed-view sites.
}

impl<'a> CandidateViews<'a> {
    pub fn new(
        function: &'a FunctionLiveRanges,
        availability: &'a ValidatedAllocatorAvailability,
        physical: &'a ValidatedPhysicalRegisterModel,
        reservations: &'a ValidatedRegisterReservationProfile,
        allow_vl: bool,
    ) -> Self {
        let model = physical.model();
        let reserved = reservations.reserved_units();
        let max_class_id = model
            .classes
            .iter()
            .map(|c| usize::from(c.id.0))
            .max()
            .unwrap_or(0);
        let class_slots = max_class_id + 1;
        let empty_arc: Arc<[RegisterViewId]> = Arc::from([]);
        let mut base_views_by_class = vec![empty_arc; class_slots];
        let mut base_view_mask_spans = vec![None; class_slots];
        let mut base_view_masks = Vec::new();
        let mut has_extra_write_units_by_class = vec![false; class_slots];
        let mut arch_unit_spans = vec![(0usize, 0usize); class_slots];
        let mut arch_units = Vec::new();
        let mut cell_spans = vec![(0usize, 0usize); class_slots];
        let mut cells = Vec::new();
        let mut write_cell_spans = vec![(0usize, 0usize); class_slots];
        let mut write_cells = Vec::new();
        let mut boundary_spans = vec![(0usize, 0usize); class_slots];
        let mut boundaries = Vec::new();
        let singleton_views = vec![None; model.views.len()];
        let mut class_units = Vec::new();
        for class in &model.classes {
            let class_idx = usize::from(class.id.0);
            let available = availability
                .unconstrained_views(class.id)
                .unwrap_or(&[][..]);
            class_units.clear();
            let mut base_views = Vec::with_capacity(class.views.len());
            let mut has_extra_write_units = false;
            for &view_id in &class.views {
                if let Some(view) = model.views.get(usize::from(view_id.0))
                    && view.id == view_id
                    && view.allocatable
                    && (allow_vl || !target_x86_64::X86VectorBank::requires_vl(physical, view_id))
                {
                    let mut has_reserved = false;
                    for &unit in &view.write_units {
                        if !view.units.contains(&unit) {
                            has_extra_write_units = true;
                        }
                    }
                    for &unit in view.units.iter().chain(&view.write_units) {
                        if reserved.binary_search(&unit).is_err() {
                            class_units.push(unit);
                        } else {
                            has_reserved = true;
                        }
                    }
                    if !has_reserved && available.binary_search(&view_id).is_ok() {
                        base_views.push(view_id);
                    }
                }
            }
            if class_units.len() > 1 {
                class_units.sort_unstable();
                class_units.dedup();
            }
            let arch_start = arch_units.len();
            let boundary_start = boundaries.len();
            for (unit_idx, unit) in function.architectural_units.iter().enumerate() {
                if class_units.binary_search(&unit.unit).is_err() {
                    continue;
                }
                arch_units.push(unit_idx);
                for fragment in &unit.fragments {
                    boundaries.extend([fragment.start, fragment.end]);
                }
                for action in &unit.actions {
                    boundaries.push(action.point);
                    if let Some(end) = action.point.0.checked_add(1) {
                        boundaries.push(LiveRangePoint(end));
                    }
                }
            }
            let arch_end = arch_units.len();
            let boundary_tail = &mut boundaries[boundary_start..];
            if boundary_tail.len() > 1 {
                if !boundary_tail.is_sorted() {
                    boundary_tail.sort_unstable();
                }
                let mut write_slot = 1usize;
                for read_slot in 1..boundary_tail.len() {
                    if boundary_tail[read_slot] != boundary_tail[write_slot - 1] {
                        boundary_tail[write_slot] = boundary_tail[read_slot];
                        write_slot += 1;
                    }
                }
                boundaries.truncate(boundary_start + write_slot);
            }
            let boundary_end = boundaries.len();
            let class_arch_units = &arch_units[arch_start..arch_end];
            // Bit positions are class-local ordinals, independent of physical unit IDs.
            if class_arch_units.len() <= RegisterMask::CAPACITY {
                let mask_start = base_view_masks.len();
                for &view_id in &base_views {
                    let view = &model.views[usize::from(view_id.0)];
                    let mut read_mask = RegisterMask::EMPTY;
                    let mut write_mask = RegisterMask::EMPTY;
                    for (bit, &unit_idx) in class_arch_units.iter().enumerate() {
                        let arch_unit = function.architectural_units[unit_idx].unit;
                        if view.units.contains(&arch_unit) {
                            read_mask.set(bit);
                            write_mask.set(bit);
                        } else if view.write_units.contains(&arch_unit) {
                            write_mask.set(bit);
                        }
                    }
                    base_view_masks.push((view_id, read_mask, write_mask));
                }
                base_view_mask_spans[class_idx] = Some((mask_start, base_view_masks.len()));
            }
            let cell_count = (boundary_end - boundary_start) + 1;
            let cell_start = cells.len();
            cells.resize(cell_start + cell_count, CellCandidates::Unknown);
            cell_spans[class_idx] = (cell_start, cells.len());
            if has_extra_write_units {
                let write_start = write_cells.len();
                write_cells.resize(write_start + cell_count, CellCandidates::Unknown);
                write_cell_spans[class_idx] = (write_start, write_cells.len());
            }
            base_views_by_class[class_idx] = Arc::from(base_views);
            has_extra_write_units_by_class[class_idx] = has_extra_write_units;
            arch_unit_spans[class_idx] = (arch_start, arch_end);
            boundary_spans[class_idx] = (boundary_start, boundary_end);
        }
        Self {
            function,
            physical,
            reservations,
            base_views_by_class,
            base_view_mask_spans,
            base_view_masks,
            has_extra_write_units_by_class,
            arch_unit_spans,
            arch_units,
            cell_spans,
            cells,
            write_cell_spans,
            write_cells,
            boundary_spans,
            boundaries,
            singleton_views,
        }
    }

    #[inline]
    pub(super) fn has_extra_write_units(&self, class: RegisterClassId) -> bool {
        self.has_extra_write_units_by_class
            .get(usize::from(class.0))
            .copied()
            .unwrap_or(false)
    }

    #[inline]
    pub(super) fn physical(&self) -> &'a ValidatedPhysicalRegisterModel {
        self.physical
    }

    #[inline]
    pub(super) fn boundaries_for(&self, class: RegisterClassId) -> &[LiveRangePoint] {
        self.boundary_spans
            .get(usize::from(class.0))
            .map_or(&[], |&(start, end)| &self.boundaries[start..end])
    }

    pub(super) fn candidates_at(
        &mut self,
        function_index: usize,
        register: &VirtualLiveRange,
        class: &RegisterClass,
        block: SelectedBlockId,
        point: LiveRangePoint,
        fixed: Option<RegisterViewId>,
        is_write: bool,
    ) -> Result<&Arc<[RegisterViewId]>, AllocationLegalityError> {
        let (boundary_start, boundary_end) = self.boundary_spans[usize::from(class.id.0)];
        let cell = self.boundaries[boundary_start..boundary_end]
            .partition_point(|boundary| *boundary <= point);
        self.candidates_at_cell(
            function_index,
            register,
            class,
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
        class: &RegisterClass,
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
            let slot = &mut self.singleton_views[usize::from(view_id.0)];
            return Ok(slot.get_or_insert_with(|| Arc::from([view_id])));
        }
        let class_idx = usize::from(class.id.0);
        // Only consult `write_cells` when this class actually has views whose
        // `write_units` extend beyond `units`; otherwise read and write legal
        // sets are identical and share `cells`.
        let check_write_units = is_write && self.has_extra_write_units_by_class[class_idx];
        let flat_cell_index = if check_write_units {
            self.write_cell_spans[class_idx].0 + cell
        } else {
            self.cell_spans[class_idx].0 + cell
        };
        let cells_slot = if check_write_units {
            &self.write_cells[flat_cell_index]
        } else {
            &self.cells[flat_cell_index]
        };
        if matches!(cells_slot, CellCandidates::Unknown) {
            let (arch_start, arch_end) = self.arch_unit_spans[class_idx];
            let arch_units = &self.arch_units[arch_start..arch_end];
            let any_active_at_point = arch_units.iter().any(|&unit_idx| {
                unit_active_at_point(&self.function.architectural_units[unit_idx], point)
            });
            let next_state = if !any_active_at_point {
                CellCandidates::AllBaseViews
            } else {
                let computed =
                    self.compute_cell_candidates(class_idx, class, block, point, check_write_units);
                CellCandidates::SingleBlock(block, computed)
            };
            if check_write_units {
                self.write_cells[flat_cell_index] = next_state;
            } else {
                self.cells[flat_cell_index] = next_state;
            }
        }
        let needs_per_block_insert = {
            let slot = if check_write_units {
                &self.write_cells[flat_cell_index]
            } else {
                &self.cells[flat_cell_index]
            };
            match slot {
                CellCandidates::AllBaseViews => false,
                CellCandidates::SingleBlock(stored_block, _) => *stored_block != block,
                CellCandidates::PerBlock(bucket) => !bucket.iter().any(|(b, _)| *b == block),
                CellCandidates::Unknown => unreachable!(),
            }
        };
        if needs_per_block_insert {
            let computed =
                self.compute_cell_candidates(class_idx, class, block, point, check_write_units);
            let slot = if check_write_units {
                &mut self.write_cells[flat_cell_index]
            } else {
                &mut self.cells[flat_cell_index]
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
            &self.write_cells[flat_cell_index]
        } else {
            &self.cells[flat_cell_index]
        };
        match slot {
            CellCandidates::AllBaseViews => Ok(&self.base_views_by_class[class_idx]),
            CellCandidates::SingleBlock(_, stored_views) => Ok(stored_views),
            CellCandidates::PerBlock(bucket) => Ok(&bucket
                .iter()
                .find(|(b, _)| *b == block)
                .expect("inserted cell candidate")
                .1),
            CellCandidates::Unknown => unreachable!(),
        }
    }

    fn compute_cell_candidates(
        &self,
        class_idx: usize,
        class: &RegisterClass,
        block: SelectedBlockId,
        point: LiveRangePoint,
        check_write_units: bool,
    ) -> Arc<[RegisterViewId]> {
        if let Some((mask_start, mask_end)) = self.base_view_mask_spans[class_idx] {
            let (arch_start, arch_end) = self.arch_unit_spans[class_idx];
            let mut active_mask = RegisterMask::EMPTY;
            for (bit, &unit_idx) in self.arch_units[arch_start..arch_end].iter().enumerate() {
                if unit_active_in_block_at_point(
                    &self.function.architectural_units[unit_idx],
                    block,
                    point,
                ) {
                    active_mask.set(bit);
                }
            }
            if active_mask == RegisterMask::EMPTY {
                Arc::clone(&self.base_views_by_class[class_idx])
            } else {
                self.base_view_masks[mask_start..mask_end]
                    .iter()
                    .filter_map(|&(view_id, read_mask, write_mask)| {
                        let mask = if check_write_units {
                            write_mask
                        } else {
                            read_mask
                        };
                        (!mask.intersects(active_mask)).then_some(view_id)
                    })
                    .collect::<Vec<_>>()
                    .into()
            }
        } else {
            unconstrained(
                class,
                &self.base_views_by_class[class_idx],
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

fn unit_active_at_point(row: &ArchitecturalUnitLiveRange, point: LiveRangePoint) -> bool {
    let frag_pos = row
        .fragments
        .partition_point(|fragment| fragment.start <= point);
    if frag_pos > 0 && point < row.fragments[frag_pos - 1].end {
        return true;
    }
    row.actions
        .binary_search_by_key(&point, |action| action.point)
        .is_ok()
}

fn unit_active_in_block_at_point(
    row: &ArchitecturalUnitLiveRange,
    block: SelectedBlockId,
    point: LiveRangePoint,
) -> bool {
    let frag_pos = row
        .fragments
        .partition_point(|fragment| fragment.start <= point);
    if frag_pos > 0 {
        let fragment = &row.fragments[frag_pos - 1];
        if fragment.block == block && point < fragment.end {
            return true;
        }
    }
    let act_pos = row.actions.partition_point(|action| action.point < point);
    row.actions[act_pos..]
        .iter()
        .take_while(|action| action.point == point)
        .any(|action| action.block == block)
}

fn unconstrained(
    class: &RegisterClass,
    available: &[RegisterViewId],
    block: SelectedBlockId,
    point: LiveRangePoint,
    function: &FunctionLiveRanges,
    physical: &ValidatedPhysicalRegisterModel,
    reservations: &ValidatedRegisterReservationProfile,
    check_write_units: bool,
) -> Vec<RegisterViewId> {
    class
        .views
        .iter()
        .copied()
        .filter(|view_id| available.binary_search(view_id).is_ok())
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
        unit_active_in_block_at_point(&function.architectural_units[unit_idx], block, point)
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
                    .map(|unit| ArchitecturalUnitLiveRange {
                        unit: unit.id,
                        fragments: vec![LiveRangeFragment {
                            block,
                            start: LiveRangePoint(0),
                            end: LiveRangePoint(1 + u32::from(unit.id.0)),
                        }],
                        edge_connectors: Vec::new(),
                        actions: Vec::new(),
                    })
                    .collect(),
                tied_pairs: Vec::new(),
                edge_transfers: Vec::new(),
                copy_affinities: Vec::new(),
                consecutive_tuples: Vec::new(),
                early_clobbers: Vec::new(),
                interference: Default::default(),
            };
            let candidates =
                CandidateViews::new(&function, &availability, physical, reservations, true);
            if target == NativeTarget::linux_x64() {
                let class = model.view_named("zmm0").unwrap().class;
                let (start, end) = candidates.arch_unit_spans[usize::from(class.0)];
                assert_eq!(end - start, 96);
                assert!(!candidates.base_views_by_class[usize::from(class.0)].is_empty());
            }
            for class in &model.classes {
                let index = usize::from(class.id.0);
                assert!(candidates.base_view_mask_spans[index].is_some());
                for &point in candidates.boundaries_for(class.id) {
                    for write in [false, true] {
                        let actual =
                            candidates.compute_cell_candidates(index, class, block, point, write);
                        let expected = unconstrained(
                            class,
                            &candidates.base_views_by_class[index],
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
                            "{target:?} {:?} {point:?} write={write}",
                            class.id
                        );
                    }
                }
            }
        }
    }
}
