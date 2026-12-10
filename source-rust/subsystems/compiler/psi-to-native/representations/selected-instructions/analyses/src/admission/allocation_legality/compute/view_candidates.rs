use std::sync::Arc;

use register_model::{
    RegisterClass, RegisterClassId, RegisterView, RegisterViewId, ValidatedPhysicalRegisterModel,
    ValidatedRegisterReservationProfile,
};
use selected_instructions::SelectedBlockId;

use crate::{AllocationLegalityError, ValidatedAllocatorAvailability};
use selected_instructions::{
    ArchitecturalUnitLiveRange, FunctionLiveRanges, LiveRangePoint, VirtualLiveRange,
};

#[derive(Clone, Default)]
enum CellCandidates {
    #[default]
    Unknown,
    AllBaseViews,
    SingleBlock(SelectedBlockId, Arc<[RegisterViewId]>),
    PerBlock(Vec<(SelectedBlockId, Arc<[RegisterViewId]>)>),
}

pub(super) struct CandidateViews<'a> {
    function: &'a FunctionLiveRanges,
    physical: &'a ValidatedPhysicalRegisterModel,
    reservations: &'a ValidatedRegisterReservationProfile,
    base_views_by_class: Vec<Arc<[RegisterViewId]>>,
    base_view_masks_by_class: Vec<Option<Vec<(RegisterViewId, u64, u64)>>>,
    has_extra_write_units_by_class: Vec<bool>,
    arch_units_by_class: Vec<Vec<usize>>,
    cells_by_class: Vec<Vec<CellCandidates>>,
    write_cells_by_class: Vec<Vec<CellCandidates>>,
    boundaries_by_class: Vec<Vec<LiveRangePoint>>,
    singleton_views: Vec<Option<Arc<[RegisterViewId]>>>,
}

impl<'a> CandidateViews<'a> {
    pub fn new(
        function: &'a FunctionLiveRanges,
        availability: &'a ValidatedAllocatorAvailability,
        physical: &'a ValidatedPhysicalRegisterModel,
        reservations: &'a ValidatedRegisterReservationProfile,
    ) -> Self {
        let model = physical.model();
        let reserved = reservations.reserved_units();
        let max_class_id = model
            .classes
            .iter()
            .map(|c| usize::from(c.id.0))
            .max()
            .unwrap_or(0);
        let empty_arc: Arc<[RegisterViewId]> = Arc::from([]);
        let mut base_views_by_class = vec![empty_arc; max_class_id + 1];
        let mut base_view_masks_by_class = vec![None; max_class_id + 1];
        let mut has_extra_write_units_by_class = vec![false; max_class_id + 1];
        let mut arch_units_by_class = vec![Vec::new(); max_class_id + 1];
        let mut cells_by_class = vec![Vec::new(); max_class_id + 1];
        let mut write_cells_by_class = vec![Vec::new(); max_class_id + 1];
        let mut boundaries_by_class = vec![Vec::new(); max_class_id + 1];
        let singleton_views = vec![None; model.views.len()];
        for class in &model.classes {
            let class_idx = usize::from(class.id.0);
            let available = availability
                .unconstrained_views(class.id)
                .unwrap_or(&[][..]);
            let mut class_units = Vec::new();
            let mut base_views = Vec::with_capacity(class.views.len());
            let mut has_extra_write_units = false;
            for &view_id in &class.views {
                if let Some(view) = model.views.get(usize::from(view_id.0))
                    && view.id == view_id
                    && view.allocatable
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
            let mut arch_units = Vec::new();
            let mut boundaries = Vec::new();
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
            if boundaries.len() > 1 {
                boundaries.sort_unstable();
                boundaries.dedup();
            }
            if arch_units.len() <= 64 {
                let mut masks = Vec::with_capacity(base_views.len());
                for &view_id in &base_views {
                    let view = &model.views[usize::from(view_id.0)];
                    let mut read_mask = 0u64;
                    let mut write_mask = 0u64;
                    for (bit, &unit_idx) in arch_units.iter().enumerate() {
                        let arch_unit = function.architectural_units[unit_idx].unit;
                        if view.units.contains(&arch_unit) {
                            read_mask |= 1u64 << bit;
                            write_mask |= 1u64 << bit;
                        } else if view.write_units.contains(&arch_unit) {
                            write_mask |= 1u64 << bit;
                        }
                    }
                    masks.push((view_id, read_mask, write_mask));
                }
                base_view_masks_by_class[class_idx] = Some(masks);
            }
            base_views_by_class[class_idx] = Arc::from(base_views);
            has_extra_write_units_by_class[class_idx] = has_extra_write_units;
            arch_units_by_class[class_idx] = arch_units;
            cells_by_class[class_idx] = vec![CellCandidates::Unknown; boundaries.len() + 1];
            if has_extra_write_units {
                write_cells_by_class[class_idx] =
                    vec![CellCandidates::Unknown; boundaries.len() + 1];
            }
            boundaries_by_class[class_idx] = boundaries;
        }
        Self {
            function,
            physical,
            reservations,
            base_views_by_class,
            base_view_masks_by_class,
            has_extra_write_units_by_class,
            arch_units_by_class,
            cells_by_class,
            write_cells_by_class,
            boundaries_by_class,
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
        self.boundaries_by_class
            .get(usize::from(class.0))
            .map(Vec::as_slice)
            .unwrap_or(&[])
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn candidates_at(
        &mut self,
        function_index: usize,
        register: &VirtualLiveRange,
        class: &RegisterClass,
        available: &[RegisterViewId],
        block: SelectedBlockId,
        point: LiveRangePoint,
        fixed: Option<RegisterViewId>,
        is_write: bool,
    ) -> Result<&Arc<[RegisterViewId]>, AllocationLegalityError> {
        let class_idx = usize::from(class.id.0);
        let cell =
            self.boundaries_by_class[class_idx].partition_point(|boundary| *boundary <= point);
        self.candidates_at_cell(
            function_index,
            register,
            class,
            available,
            block,
            point,
            cell,
            fixed,
            is_write,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn candidates_at_cell(
        &mut self,
        function_index: usize,
        register: &VirtualLiveRange,
        class: &RegisterClass,
        available: &[RegisterViewId],
        block: SelectedBlockId,
        point: LiveRangePoint,
        cell: usize,
        fixed: Option<RegisterViewId>,
        is_write: bool,
    ) -> Result<&Arc<[RegisterViewId]>, AllocationLegalityError> {
        if let Some(fixed) = fixed {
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
        let check_write_units = is_write && self.has_extra_write_units_by_class[class_idx];
        let cells_slot = if check_write_units {
            &self.write_cells_by_class[class_idx][cell]
        } else {
            &self.cells_by_class[class_idx][cell]
        };
        if matches!(cells_slot, CellCandidates::Unknown) {
            let arch_units = &self.arch_units_by_class[class_idx];
            let any_active_at_point = arch_units.iter().any(|&unit_idx| {
                unit_active_at_point(&self.function.architectural_units[unit_idx], point)
            });
            let next_state = if !any_active_at_point {
                CellCandidates::AllBaseViews
            } else {
                let computed = self.compute_cell_candidates(
                    class_idx,
                    class,
                    available,
                    block,
                    point,
                    check_write_units,
                );
                CellCandidates::SingleBlock(block, computed)
            };
            if check_write_units {
                self.write_cells_by_class[class_idx][cell] = next_state;
            } else {
                self.cells_by_class[class_idx][cell] = next_state;
            }
        }
        let needs_per_block_insert = {
            let slot = if check_write_units {
                &self.write_cells_by_class[class_idx][cell]
            } else {
                &self.cells_by_class[class_idx][cell]
            };
            match slot {
                CellCandidates::AllBaseViews => false,
                CellCandidates::SingleBlock(cached_block, _) => *cached_block != block,
                CellCandidates::PerBlock(bucket) => !bucket.iter().any(|(b, _)| *b == block),
                CellCandidates::Unknown => unreachable!(),
            }
        };
        if needs_per_block_insert {
            let computed = self.compute_cell_candidates(
                class_idx,
                class,
                available,
                block,
                point,
                check_write_units,
            );
            let slot = if check_write_units {
                &mut self.write_cells_by_class[class_idx][cell]
            } else {
                &mut self.cells_by_class[class_idx][cell]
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
            &self.write_cells_by_class[class_idx][cell]
        } else {
            &self.cells_by_class[class_idx][cell]
        };
        match slot {
            CellCandidates::AllBaseViews => Ok(&self.base_views_by_class[class_idx]),
            CellCandidates::SingleBlock(_, cached) => Ok(cached),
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
        available: &[RegisterViewId],
        block: SelectedBlockId,
        point: LiveRangePoint,
        check_write_units: bool,
    ) -> Arc<[RegisterViewId]> {
        if let Some(masks) = &self.base_view_masks_by_class[class_idx] {
            let mut active_mask = 0u64;
            for (bit, &unit_idx) in self.arch_units_by_class[class_idx].iter().enumerate() {
                if unit_active_in_block_at_point(
                    &self.function.architectural_units[unit_idx],
                    block,
                    point,
                ) {
                    active_mask |= 1u64 << bit;
                }
            }
            if active_mask == 0 {
                Arc::clone(&self.base_views_by_class[class_idx])
            } else {
                masks
                    .iter()
                    .filter_map(|&(view_id, read_mask, write_mask)| {
                        let mask = if check_write_units {
                            write_mask
                        } else {
                            read_mask
                        };
                        ((mask & active_mask) == 0).then_some(view_id)
                    })
                    .collect::<Vec<_>>()
                    .into()
            }
        } else {
            unconstrained(
                class,
                available,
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

#[allow(clippy::too_many_arguments)]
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

#[allow(clippy::too_many_arguments)]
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
