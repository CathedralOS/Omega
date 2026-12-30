// View eligibility belongs to one validated allocator policy. Unit masks use
// physical IDs, so every function can borrow the same rows, including after
// rewrites that change the set of live architectural units.
use std::sync::Arc;

use register_homes::AllocatorAvailabilityPlan;
use register_model::{
    RegisterClass, RegisterMask, RegisterUnitId, RegisterViewId, ValidatedPhysicalRegisterModel,
    ValidatedRegisterReservationProfile,
};
use target_x86_64::X86VectorBank;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ClassViews {
    baseline: ViewSet,
    with_vl: Option<ViewSet>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ViewSet {
    pub(crate) views: Arc<[RegisterViewId]>,
    pub(crate) extra_writes: bool,
    overflow_units: Vec<RegisterUnitId>,
    pub(crate) masks: Option<Arc<[(RegisterMask, RegisterMask)]>>,
    unit_mask: RegisterMask,
}

impl ClassViews {
    pub(super) fn prepare(
        plan: &AllocatorAvailabilityPlan,
        class_rows: &[Option<usize>],
        physical: &ValidatedPhysicalRegisterModel,
        reservations: &ValidatedRegisterReservationProfile,
    ) -> Arc<[Self]> {
        physical
            .model()
            .classes
            .iter()
            .map(|class| {
                let available = class_rows
                    .get(usize::from(class.id.0))
                    .copied()
                    .flatten()
                    .map_or(&[][..], |index| {
                        plan.classes[index].unconstrained_views.as_slice()
                    });
                let build =
                    |allow_vl| ViewSet::new(class, available, physical, reservations, allow_vl);
                Self {
                    baseline: build(false),
                    with_vl: class
                        .views
                        .iter()
                        .any(|&view| X86VectorBank::requires_vl(physical, view))
                        .then(|| build(true)),
                }
            })
            .collect()
    }

    pub(crate) fn requires_vl_check(&self) -> bool {
        self.with_vl.is_some()
    }

    pub(crate) fn get(&self, allow_vl: bool) -> &ViewSet {
        if allow_vl && let Some(extended) = &self.with_vl {
            extended
        } else {
            &self.baseline
        }
    }

    /// Union of all non-reserved allocatable unit IDs for this class (both
    /// baseline and EVEX-VL sets), or `None` if any unit exceeds `RegisterMask::CAPACITY`.
    pub(crate) fn all_units_mask(&self) -> Option<RegisterMask> {
        if !self.baseline.overflow_units.is_empty() {
            return None;
        }
        let mut mask = self.baseline.unit_mask;
        if let Some(extended) = &self.with_vl {
            if !extended.overflow_units.is_empty() {
                return None;
            }
            mask |= extended.unit_mask;
        }
        Some(mask)
    }
}

impl ViewSet {
    fn new(
        class: &RegisterClass,
        available: &[RegisterViewId],
        physical: &ValidatedPhysicalRegisterModel,
        reservations: &ValidatedRegisterReservationProfile,
        allow_vl: bool,
    ) -> Self {
        let model = physical.model();
        let admitted = |view| allow_vl || !X86VectorBank::requires_vl(physical, view);
        let views: Arc<[_]> = available
            .iter()
            .copied()
            .filter(|&view| admitted(view))
            .collect();
        let mut extra_writes = false;
        let mut overflow_units = Vec::new();
        let mut unit_mask = RegisterMask::EMPTY;
        // Keep boundary points even for views excluded by an explicit allowlist.
        // Validated write footprints include all read units.
        for &view_id in &class.views {
            let view = &model.views[usize::from(view_id.0)];
            if view.allocatable && admitted(view_id) {
                extra_writes |= view.units != view.write_units;
                for &unit in &view.write_units {
                    if reservations.reserved_units().binary_search(&unit).is_ok() {
                        continue;
                    }
                    if usize::from(unit.0) < RegisterMask::CAPACITY {
                        unit_mask.set(usize::from(unit.0));
                    } else {
                        overflow_units.push(unit);
                    }
                }
            }
        }
        overflow_units.sort_unstable();
        overflow_units.dedup();
        let masks = (model.units.len() <= RegisterMask::CAPACITY).then(|| {
            let mask = |units: &[RegisterUnitId]| {
                let mut bits = RegisterMask::EMPTY;
                for unit in units {
                    bits.set(usize::from(unit.0));
                }
                bits
            };
            views
                .iter()
                .map(|view_id| {
                    let view = &model.views[usize::from(view_id.0)];
                    (mask(&view.units), mask(&view.write_units))
                })
                .collect()
        });
        Self {
            views,
            extra_writes,
            overflow_units,
            masks,
            unit_mask,
        }
    }

    pub(crate) fn contains_unit(&self, unit: RegisterUnitId) -> bool {
        if usize::from(unit.0) < RegisterMask::CAPACITY {
            self.unit_mask.contains(usize::from(unit.0))
        } else {
            self.overflow_units.binary_search(&unit).is_ok()
        }
    }
}
