// Preservation-cost tie-breaking for equally good legal register views,
// preferring call-clobbered registers before already-saved or unused
// callee-saved registers.
//
// A value placed in a callee-saved register costs a save in the prologue and a
// restore on every exit, while a call-clobbered register costs nothing because
// legality already keeps call-clobbered views away from values live across calls.
// The x86-64 model lists `rbx` second and `rbp` seventh, so "lowest view" handed
// short temporaries in leaf and loop code callee-saved homes. That stole the six
// callee-saved registers from the values that actually cross calls (which then
// spilled to stack homes reloaded on every loop iteration) and made functions save
// registers that a free call-clobbered register could have served.
//
// When the caller provides the function's active ABI `callee_saved` unit slice
// (e.g., System V for Linux/macOS x86-64 and Windows x64 private internal
// functions, Microsoft x64 for public Windows x64 functions, AAPCS64 for ARM64),
// classification is exact for that function so registers like `rdi`/`rsi` are
// ranked as Tier 0 caller-saved whenever the active ABI does not save them.
// When no active convention is supplied (unit tests or targets without a frame
// preservation convention), we fall back to combining all conventions on the
// physical register model.
//
// The cost of a view, lowest first:
//
// 0. Call-clobbered under the active convention (or every convention in fallback).
// 1. Callee-saved, but a view sharing its written units already holds a value
//    in this function, so the register is saved anyway.
// 2. Callee-saved under some conventions only (multi-convention fallback only).
// 3. Callee-saved under the active convention (or every convention) and not yet used.
//
// This only orders legal candidates and never changes which views are legal, so
// allocation soundness does not depend on it. Ties at equal cost still fall back
// to the lowest view.

use crate::register_mask::RegisterMask;
use std::cell::RefCell;

use register_environment::ValidatedTargetRegisterEnvironment;
use register_model::{
    PhysicalRegisterModelIdentity, RegisterUnitId, RegisterViewId, ValidatedPhysicalRegisterModel,
};
use selected_instructions::SelectedInstructionPlan;
use semantic_vocabulary::MachineId;

#[derive(Clone, Copy)]
struct CachedPreservationBase {
    preserved_somewhere_mask: RegisterMask,
    preserved_everywhere_mask: RegisterMask,
    preserved_aliases: [RegisterMask; RegisterMask::CAPACITY],
    alias_view_count: usize,
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct PreservationCacheKey {
    identity: PhysicalRegisterModelIdentity,
    callee_saved_mask: Option<RegisterMask>,
}

thread_local! {
    static PRESERVATION_BASE_CACHE: RefCell<[Option<(PreservationCacheKey, CachedPreservationBase)>; 2]> =
        const { RefCell::new([None, None]) };
}

pub(crate) fn purge_thread_local_scratch() {
    let _ = PRESERVATION_BASE_CACHE.try_with(|cell| {
        if let Ok(mut cached) = cell.try_borrow_mut() {
            *cached = [None, None];
        }
    });
}

/// Returns the active callee-saved physical register units for `machine` under
/// `environment` and `selected_plan`, honoring private Windows x64 System V
/// preservation when applicable.
pub(crate) fn active_callee_saved<'a>(
    environment: &'a ValidatedTargetRegisterEnvironment,
    selected_plan: &SelectedInstructionPlan,
    machine: MachineId,
) -> Option<&'a [RegisterUnitId]> {
    active_callee_saved_for_private(environment, selected_plan.uses_private_windows_x64(machine))
}

/// Returns the active callee-saved physical register units for a function whose
/// private Windows x64 status is already known.
pub(crate) fn active_callee_saved_for_private(
    environment: &ValidatedTargetRegisterEnvironment,
    private_windows_x64: bool,
) -> Option<&[RegisterUnitId]> {
    if private_windows_x64
        && let Some(units) = register_environment::private_x64_saved_units(environment.physical())
    {
        return Some(units);
    }
    register_environment::selected_abi_preservation(environment)
        .ok()
        .map(|preservation| preservation.convention.callee_saved.as_slice())
}

/// A neutral preference that ranks every view equally, so ties fall back to
/// the lowest view; unit tests of the affinity rules use it.
#[cfg(test)]
pub(crate) static NEUTRAL: PreservationPreference = PreservationPreference {
    preserved_somewhere_mask: RegisterMask::EMPTY,
    preserved_everywhere_mask: RegisterMask::EMPTY,
    preserved_aliases: [RegisterMask::EMPTY; RegisterMask::CAPACITY],
    alias_view_count: 0,
    avoid_mask: RegisterMask::EMPTY,
    static_cost: Vec::new(),
    write_unit_offsets: Vec::new(),
    write_units: Vec::new(),
    preserved_views: Vec::new(),
};

/// The preservation preference and the callee-saved views already marked
/// saved, as the final tie-break of one placement decision. The mask path
/// reads `used_mask`; the slice path reads `used`.
#[derive(Clone, Copy)]
pub(crate) struct ViewChoice<'a> {
    pub preference: &'a PreservationPreference,
    pub used_mask: RegisterMask,
    pub used: &'a [bool],
}

impl ViewChoice<'_> {
    #[cfg(test)]
    pub(crate) fn neutral() -> ViewChoice<'static> {
        ViewChoice {
            preference: &NEUTRAL,
            used_mask: RegisterMask::EMPTY,
            used: &[],
        }
    }

    pub(crate) fn pick(self, mask: RegisterMask) -> RegisterViewId {
        self.preference.pick(mask, self.used_mask)
    }

    pub(crate) fn slice_cost(self, view: RegisterViewId) -> u8 {
        self.preference.slice_cost(view, self.used)
    }
}

pub(crate) struct PreservationPreference {
    /// Views (below 256) that are callee-saved under at least one convention.
    preserved_somewhere_mask: RegisterMask,
    /// Views (below 256) that are callee-saved under every convention.
    preserved_everywhere_mask: RegisterMask,
    /// For each view below `alias_view_count` (at most 256), the callee-saved
    /// views whose written units overlap it, so assigning one marks every alias
    /// as already saved. Stored inline to avoid per-function heap allocation.
    preserved_aliases: [RegisterMask; RegisterMask::CAPACITY],
    alias_view_count: usize,
    /// Caller-saved views (below 256) to avoid clobbering when non-argument
    /// scratch registers are available (used for private internal callees so
    /// direct callers can keep arguments live across calls without shuffles).
    avoid_mask: RegisterMask,
    /// Per-view static cost (`0`, `1`, `3` or `4`) when the physical model has
    /// more than 256 views; empty on the <=256-view bitmask path.
    static_cost: Vec<u8>,
    /// Flat CSR offsets into `write_units`, populated only when the physical
    /// model has more than 256 views.
    write_unit_offsets: Vec<usize>,
    /// Flat per-view sorted written units, populated only when the physical
    /// model has more than 256 views.
    write_units: Vec<register_model::RegisterUnitId>,
    /// View indices with `static_cost >= 3` on the >256-view path so `mark_used`
    /// only checks callee-saved views.
    preserved_views: Vec<usize>,
}

impl PreservationPreference {
    #[cfg(test)]
    pub(crate) fn with_avoided_views(
        physical: &ValidatedPhysicalRegisterModel,
        avoid_mask: RegisterMask,
        avoid_views: &[bool],
    ) -> Self {
        Self::for_convention(physical, None, avoid_mask, avoid_views)
    }

    pub(crate) fn for_convention(
        physical: &ValidatedPhysicalRegisterModel,
        callee_saved: Option<&[RegisterUnitId]>,
        avoid_mask: RegisterMask,
        avoid_views: &[bool],
    ) -> Self {
        let model = physical.model();
        let view_count = model.views.len();
        if view_count <= RegisterMask::CAPACITY {
            let identity = physical.identity();
            let cache_key = match callee_saved {
                None => Some(PreservationCacheKey {
                    identity,
                    callee_saved_mask: None,
                }),
                Some(units) => {
                    let mut mask = RegisterMask::EMPTY;
                    let mut all_inline = true;
                    for &unit in units {
                        let unit_index = usize::from(unit.0);
                        if unit_index < RegisterMask::CAPACITY {
                            mask.set(unit_index);
                        } else {
                            all_inline = false;
                            break;
                        }
                    }
                    all_inline.then_some(PreservationCacheKey {
                        identity,
                        callee_saved_mask: Some(mask),
                    })
                }
            };
            let base = if let Some(key) = cache_key {
                PRESERVATION_BASE_CACHE.with(|cache| {
                    let mut slots = cache.borrow_mut();
                    if let Some((cached_key, base)) = slots[0]
                        && cached_key == key
                    {
                        return base;
                    }
                    if let Some((cached_key, base)) = slots[1]
                        && cached_key == key
                    {
                        slots.swap(0, 1);
                        return base;
                    }
                    let computed = Self::compute_compact_base(model, callee_saved);
                    slots[1] = slots[0];
                    slots[0] = Some((key, computed));
                    computed
                })
            } else {
                Self::compute_compact_base(model, callee_saved)
            };
            return Self {
                preserved_somewhere_mask: base.preserved_somewhere_mask,
                preserved_everywhere_mask: base.preserved_everywhere_mask,
                preserved_aliases: base.preserved_aliases,
                alias_view_count: base.alias_view_count,
                avoid_mask,
                static_cost: Vec::new(),
                write_unit_offsets: Vec::new(),
                write_units: Vec::new(),
                preserved_views: Vec::new(),
            };
        }
        Self::compute_wide(model, callee_saved, avoid_mask, avoid_views)
    }

    fn compute_compact_base(
        model: &register_model::PhysicalRegisterModel,
        active_callee_saved: Option<&[RegisterUnitId]>,
    ) -> CachedPreservationBase {
        let conventions = &model.conventions;
        let convention_count = if active_callee_saved.is_some() {
            1
        } else {
            conventions.len()
        };
        let alias_view_count = model.views.len();

        let mut conv_masks = [RegisterMask::EMPTY; 16];
        let mut conv_has_high = [false; 16];
        let use_inline_conv =
            active_callee_saved.is_some() || conventions.len() <= conv_masks.len();
        if let Some(saved_units) = active_callee_saved {
            let mut mask = RegisterMask::EMPTY;
            let mut high = false;
            for &unit in saved_units {
                if usize::from(unit.0) < RegisterMask::CAPACITY {
                    mask.set(usize::from(unit.0));
                } else {
                    high = true;
                }
            }
            conv_masks[0] = mask;
            conv_has_high[0] = high;
        } else if use_inline_conv {
            for (ci, convention) in conventions.iter().enumerate() {
                let mut mask = RegisterMask::EMPTY;
                let mut high = false;
                for &unit in &convention.callee_saved {
                    if usize::from(unit.0) < RegisterMask::CAPACITY {
                        mask.set(usize::from(unit.0));
                    } else {
                        high = true;
                    }
                }
                conv_masks[ci] = mask;
                conv_has_high[ci] = high;
            }
        }

        let mut view_unit_masks = [RegisterMask::EMPTY; RegisterMask::CAPACITY];
        let mut view_has_high_unit = [false; RegisterMask::CAPACITY];
        let mut any_high_unit = false;
        let mut preserved_somewhere_mask = RegisterMask::EMPTY;
        let mut preserved_everywhere_mask = RegisterMask::EMPTY;

        for (index, view) in model.views.iter().enumerate() {
            let mut unit_mask = RegisterMask::EMPTY;
            let mut has_high = false;
            for &unit in &view.write_units {
                if usize::from(unit.0) < RegisterMask::CAPACITY {
                    unit_mask.set(usize::from(unit.0));
                } else {
                    has_high = true;
                }
            }
            view_unit_masks[index] = unit_mask;
            view_has_high_unit[index] = has_high;
            any_high_unit |= has_high;
            let preserving = if let Some(saved_units) = active_callee_saved {
                let overlaps = unit_mask.intersects(conv_masks[0])
                    || (has_high
                        && conv_has_high[0]
                        && view.write_units.iter().any(|unit| {
                            usize::from(unit.0) >= RegisterMask::CAPACITY
                                && saved_units.contains(unit)
                        }));
                usize::from(overlaps)
            } else if use_inline_conv {
                let mut count = 0usize;
                for (ci, convention) in conventions.iter().enumerate() {
                    let overlaps = unit_mask.intersects(conv_masks[ci])
                        || (has_high
                            && conv_has_high[ci]
                            && view.write_units.iter().any(|unit| {
                                usize::from(unit.0) >= RegisterMask::CAPACITY
                                    && convention.callee_saved.contains(unit)
                            }));
                    if overlaps {
                        count += 1;
                    }
                }
                count
            } else {
                conventions
                    .iter()
                    .filter(|convention| {
                        view.write_units
                            .iter()
                            .any(|unit| convention.callee_saved.contains(unit))
                    })
                    .count()
            };
            if preserving != 0 {
                preserved_somewhere_mask.set(index);
                if preserving == convention_count {
                    preserved_everywhere_mask.set(index);
                }
            }
        }

        let mut preserved_aliases = [RegisterMask::EMPTY; RegisterMask::CAPACITY];
        if preserved_somewhere_mask != RegisterMask::EMPTY {
            for index in 0..alias_view_count {
                let my_mask = view_unit_masks[index];
                let my_high = view_has_high_unit[index];
                let mut aliases = RegisterMask::EMPTY;
                for other in preserved_somewhere_mask.iter_ones().map(usize::from) {
                    let overlaps = my_mask.intersects(view_unit_masks[other])
                        || (any_high_unit
                            && my_high
                            && view_has_high_unit[other]
                            && model.views[other].write_units.iter().any(|unit| {
                                usize::from(unit.0) >= RegisterMask::CAPACITY
                                    && model.views[index].write_units.contains(unit)
                            }));
                    if overlaps {
                        aliases.set(other);
                    }
                }
                preserved_aliases[index] = aliases;
            }
        }

        CachedPreservationBase {
            preserved_somewhere_mask,
            preserved_everywhere_mask,
            preserved_aliases,
            alias_view_count,
        }
    }

    fn compute_wide(
        model: &register_model::PhysicalRegisterModel,
        active_callee_saved: Option<&[RegisterUnitId]>,
        avoid_mask: RegisterMask,
        avoid_views: &[bool],
    ) -> Self {
        let conventions = &model.conventions;
        let convention_count = if active_callee_saved.is_some() {
            1
        } else {
            conventions.len()
        };
        let view_count = model.views.len();
        let alias_view_count = view_count.min(RegisterMask::CAPACITY);

        let mut conv_masks = [RegisterMask::EMPTY; 16];
        let mut conv_has_high = [false; 16];
        let use_inline_conv =
            active_callee_saved.is_some() || conventions.len() <= conv_masks.len();
        if let Some(saved_units) = active_callee_saved {
            let mut mask = RegisterMask::EMPTY;
            let mut high = false;
            for &unit in saved_units {
                if usize::from(unit.0) < RegisterMask::CAPACITY {
                    mask.set(usize::from(unit.0));
                } else {
                    high = true;
                }
            }
            conv_masks[0] = mask;
            conv_has_high[0] = high;
        } else if use_inline_conv {
            for (ci, convention) in conventions.iter().enumerate() {
                let mut mask = RegisterMask::EMPTY;
                let mut high = false;
                for &unit in &convention.callee_saved {
                    if usize::from(unit.0) < RegisterMask::CAPACITY {
                        mask.set(usize::from(unit.0));
                    } else {
                        high = true;
                    }
                }
                conv_masks[ci] = mask;
                conv_has_high[ci] = high;
            }
        }

        let mut view_unit_masks = [RegisterMask::EMPTY; RegisterMask::CAPACITY];
        let mut view_has_high_unit = [false; RegisterMask::CAPACITY];
        let mut any_high_unit = false;
        let total_write_units: usize = model.views.iter().map(|view| view.write_units.len()).sum();
        let mut static_cost = Vec::with_capacity(view_count);
        let mut write_unit_offsets = Vec::with_capacity(view_count + 1);
        let mut write_units = Vec::with_capacity(total_write_units);
        let mut preserved_views = Vec::new();
        let mut preserved_somewhere_mask = RegisterMask::EMPTY;
        let mut preserved_everywhere_mask = RegisterMask::EMPTY;
        write_unit_offsets.push(0);

        for (index, view) in model.views.iter().enumerate() {
            let mut unit_mask = RegisterMask::EMPTY;
            let mut has_high = false;
            for &unit in &view.write_units {
                if usize::from(unit.0) < RegisterMask::CAPACITY {
                    unit_mask.set(usize::from(unit.0));
                } else {
                    has_high = true;
                }
            }
            if index < RegisterMask::CAPACITY {
                view_unit_masks[index] = unit_mask;
                view_has_high_unit[index] = has_high;
                any_high_unit |= has_high;
            }
            let preserving = if let Some(saved_units) = active_callee_saved {
                let overlaps = unit_mask.intersects(conv_masks[0])
                    || (has_high
                        && conv_has_high[0]
                        && view.write_units.iter().any(|unit| {
                            usize::from(unit.0) >= RegisterMask::CAPACITY
                                && saved_units.contains(unit)
                        }));
                usize::from(overlaps)
            } else if use_inline_conv {
                let mut count = 0usize;
                for (ci, convention) in conventions.iter().enumerate() {
                    let overlaps = unit_mask.intersects(conv_masks[ci])
                        || (has_high
                            && conv_has_high[ci]
                            && view.write_units.iter().any(|unit| {
                                usize::from(unit.0) >= RegisterMask::CAPACITY
                                    && convention.callee_saved.contains(unit)
                            }));
                    if overlaps {
                        count += 1;
                    }
                }
                count
            } else {
                conventions
                    .iter()
                    .filter(|convention| {
                        view.write_units
                            .iter()
                            .any(|unit| convention.callee_saved.contains(unit))
                    })
                    .count()
            };
            if index < RegisterMask::CAPACITY && preserving != 0 {
                preserved_somewhere_mask.set(index);
                if preserving == convention_count {
                    preserved_everywhere_mask.set(index);
                }
            }
            let avoided = if index < RegisterMask::CAPACITY {
                avoid_mask.contains(index)
            } else {
                avoid_views.get(index).copied().unwrap_or(false)
            };
            let cost = if preserving == 0 {
                if avoided { 1 } else { 0 }
            } else if preserving == convention_count {
                4
            } else {
                3
            };
            static_cost.push(cost);
            if cost >= 3 {
                preserved_views.push(index);
            }
            let unit_start = write_units.len();
            write_units.extend_from_slice(&view.write_units);
            if write_units.len() - unit_start > 1 {
                write_units[unit_start..].sort_unstable();
            }
            write_unit_offsets.push(write_units.len());
        }

        let mut preserved_aliases = [RegisterMask::EMPTY; RegisterMask::CAPACITY];
        if preserved_somewhere_mask != RegisterMask::EMPTY {
            for index in 0..alias_view_count {
                let my_mask = view_unit_masks[index];
                let my_high = view_has_high_unit[index];
                let mut aliases = RegisterMask::EMPTY;
                for other in preserved_somewhere_mask.iter_ones().map(usize::from) {
                    let overlaps = my_mask.intersects(view_unit_masks[other])
                        || (any_high_unit
                            && my_high
                            && view_has_high_unit[other]
                            && model.views[other].write_units.iter().any(|unit| {
                                usize::from(unit.0) >= RegisterMask::CAPACITY
                                    && model.views[index].write_units.contains(unit)
                            }));
                    if overlaps {
                        aliases.set(other);
                    }
                }
                preserved_aliases[index] = aliases;
            }
        }

        Self {
            preserved_somewhere_mask,
            preserved_everywhere_mask,
            preserved_aliases,
            alias_view_count,
            avoid_mask,
            static_cost,
            write_unit_offsets,
            write_units,
            preserved_views,
        }
    }

    /// The preferred view of a non-empty `mask`, given the callee-saved views
    /// `used_mask` already marked saved by earlier assignments.
    pub(crate) fn pick(&self, mask: RegisterMask, used_mask: RegisterMask) -> RegisterViewId {
        debug_assert!(mask != RegisterMask::EMPTY);
        if self.avoid_mask != RegisterMask::EMPTY {
            let unpreserved = mask & !self.preserved_somewhere_mask;
            let scratch = unpreserved & !self.avoid_mask;
            if scratch != RegisterMask::EMPTY {
                return RegisterViewId(scratch.trailing_zeros() as u16);
            }
            if unpreserved != RegisterMask::EMPTY {
                // When forced to spill into argument registers, consume higher
                // argument slots first (e.g., x7..x0 / r9..rdi) so low argument
                // registers stay un-clobbered for direct callers.
                return RegisterViewId(unpreserved.highest_index());
            }
        }
        let tier0 = mask & !self.preserved_somewhere_mask;
        if tier0 != RegisterMask::EMPTY {
            return RegisterViewId(tier0.trailing_zeros() as u16);
        }
        let tier1 = mask & used_mask;
        if tier1 != RegisterMask::EMPTY {
            return RegisterViewId(tier1.trailing_zeros() as u16);
        }
        let tier2 = mask & !self.preserved_everywhere_mask;
        let chosen = if tier2 != RegisterMask::EMPTY {
            tier2
        } else {
            mask
        };
        RegisterViewId(chosen.trailing_zeros() as u16)
    }

    /// Callee-saved views marked saved once `view` holds a value.
    pub(crate) fn aliases_of(&self, view: RegisterViewId) -> RegisterMask {
        let index = usize::from(view.0);
        if index < self.alias_view_count {
            self.preserved_aliases[index]
        } else {
            RegisterMask::EMPTY
        }
    }

    /// The cost of `view` given per-view `used` flags (slice path).
    pub(crate) fn slice_cost(&self, view: RegisterViewId, used: &[bool]) -> u8 {
        let index = usize::from(view.0);
        let cost = if !self.static_cost.is_empty() {
            self.static_cost.get(index).copied().unwrap_or(0)
        } else if index < RegisterMask::CAPACITY {
            let bit = RegisterMask::bit(index);
            if !self.preserved_somewhere_mask.intersects(bit) {
                u8::from(self.avoid_mask.intersects(bit))
            } else if self.preserved_everywhere_mask.intersects(bit) {
                4
            } else {
                3
            }
        } else {
            0
        };
        if cost >= 3 && used.get(index).copied().unwrap_or(false) {
            2
        } else {
            cost
        }
    }

    /// Marks in `used` every callee-saved view sharing written units with
    /// `view` (slice path).
    pub(crate) fn mark_used(&self, view: RegisterViewId, used: &mut [bool]) {
        let index = usize::from(view.0);
        if self.write_unit_offsets.is_empty() {
            for other in (self.aliases_of(view)).iter_ones().map(usize::from) {
                if let Some(slot) = used.get_mut(other) {
                    *slot = true;
                }
            }
            return;
        }
        if index + 1 >= self.write_unit_offsets.len() {
            return;
        }
        let units =
            &self.write_units[self.write_unit_offsets[index]..self.write_unit_offsets[index + 1]];
        if units.is_empty() {
            return;
        }
        for &other in &self.preserved_views {
            let other_units = &self.write_units
                [self.write_unit_offsets[other]..self.write_unit_offsets[other + 1]];
            if sorted_units_overlap(units, other_units)
                && let Some(slot) = used.get_mut(other)
            {
                *slot = true;
            }
        }
    }
}

#[inline]
fn sorted_units_overlap(
    left: &[register_model::RegisterUnitId],
    right: &[register_model::RegisterUnitId],
) -> bool {
    let mut left_index = 0usize;
    let mut right_index = 0usize;
    while left_index < left.len() && right_index < right.len() {
        match left[left_index].cmp(&right[right_index]) {
            std::cmp::Ordering::Equal => return true,
            std::cmp::Ordering::Less => left_index += 1,
            std::cmp::Ordering::Greater => right_index += 1,
        }
    }
    false
}

#[cfg(test)]
mod bitmask_preference_tests {
    use super::{NEUTRAL, PreservationPreference};
    use crate::register_mask::RegisterMask;
    use register_model::RegisterViewId;

    #[test]
    fn neutral_and_inline_bitmask_slice_cost_and_mark_used_agree() {
        assert_eq!(NEUTRAL.slice_cost(RegisterViewId(0), &[]), 0);
        assert_eq!(NEUTRAL.aliases_of(RegisterViewId(0)), RegisterMask::EMPTY);

        let mut aliases = [RegisterMask::EMPTY; RegisterMask::CAPACITY];
        aliases[2] = RegisterMask::bit(2) | RegisterMask::bit(3);
        let pref = PreservationPreference {
            preserved_somewhere_mask: RegisterMask::bit(2) | RegisterMask::bit(3),
            preserved_everywhere_mask: RegisterMask::bit(3),
            preserved_aliases: aliases,
            alias_view_count: 8,
            avoid_mask: RegisterMask::bit(1),
            static_cost: Vec::new(),
            write_unit_offsets: Vec::new(),
            write_units: Vec::new(),
            preserved_views: Vec::new(),
        };
        let mut used = [false; 8];
        assert_eq!(pref.slice_cost(RegisterViewId(0), &used), 0);
        assert_eq!(pref.slice_cost(RegisterViewId(1), &used), 1);
        assert_eq!(pref.slice_cost(RegisterViewId(2), &used), 3);
        assert_eq!(pref.slice_cost(RegisterViewId(3), &used), 4);
        pref.mark_used(RegisterViewId(2), &mut used);
        assert!(used[2] && used[3] && !used[0]);
        assert_eq!(pref.slice_cost(RegisterViewId(2), &used), 2);
        assert_eq!(pref.slice_cost(RegisterViewId(3), &used), 2);

        // Wide CSR path: view 0 (cost 0, unit 1), view 1 (cost 3, units [1, 2]),
        // view 2 (cost 4, units [2, 3]), view 3 (cost 4, units [4]).
        let wide = PreservationPreference {
            preserved_somewhere_mask: RegisterMask::EMPTY,
            preserved_everywhere_mask: RegisterMask::EMPTY,
            preserved_aliases: [RegisterMask::EMPTY; RegisterMask::CAPACITY],
            alias_view_count: 0,
            avoid_mask: RegisterMask::EMPTY,
            static_cost: vec![0, 3, 4, 4],
            write_unit_offsets: vec![0, 1, 3, 5, 6],
            write_units: vec![
                register_model::RegisterUnitId(1),
                register_model::RegisterUnitId(1),
                register_model::RegisterUnitId(2),
                register_model::RegisterUnitId(2),
                register_model::RegisterUnitId(3),
                register_model::RegisterUnitId(4),
            ],
            preserved_views: vec![1, 2, 3],
        };
        let mut wide_used = [false; 4];
        wide.mark_used(RegisterViewId(1), &mut wide_used);
        assert!(!wide_used[0] && wide_used[1] && wide_used[2] && !wide_used[3]);
        assert_eq!(wide.slice_cost(RegisterViewId(1), &wide_used), 2);
        assert_eq!(wide.slice_cost(RegisterViewId(2), &wide_used), 2);
        assert_eq!(wide.slice_cost(RegisterViewId(3), &wide_used), 4);
    }
}
