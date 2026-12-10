/*
Home assignment breaks its final ties between equally good legal views by
preservation cost instead of by raw view number.

A value placed in a callee-saved register costs a save in the prologue and a
restore on every exit, while a call-clobbered register costs nothing because
legality already keeps call-clobbered views away from values live across calls.
The x86-64 model lists `rbx` second and `rbp` seventh, so "lowest view" handed
short temporaries in leaf and loop code callee-saved homes. That stole the six
callee-saved registers from the values that actually cross calls (which then
spilled to stack homes reloaded on every loop iteration) and made functions save
registers that a free call-clobbered register could have served.

The cost of a view, lowest first:

0. Call-clobbered under every preservation convention of the physical model.
1. Callee-saved somewhere, but a view sharing its written units already holds a
   value in this function, so the register is saved anyway.
2. Callee-saved under some conventions only (`rsi`/`rdi` are callee-saved on
   Microsoft x64 but not System V).
3. Callee-saved under every convention and not yet used.

The physical model carries every convention its targets can select and home
assignment never sees the target, so cost reads the conventions together rather
than the one target ABI; this only orders legal candidates and never changes
which views are legal, so allocation soundness does not depend on it. Ties at
equal cost still fall back to the lowest view.
*/

use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};

/// A neutral preference that ranks every view equally, so ties fall back to
/// the lowest view; unit tests of the affinity rules use it.
#[cfg(test)]
pub(crate) static NEUTRAL: PreservationPreference = PreservationPreference {
    preserved_somewhere_mask: 0,
    preserved_everywhere_mask: 0,
    preserved_aliases: Vec::new(),
    avoid_mask: 0,
    static_cost: Vec::new(),
    write_units: Vec::new(),
};

/// The preservation preference and the callee-saved views already marked
/// saved, as the final tie-break of one placement decision. The mask path
/// reads `used_mask`; the slice path reads `used`.
#[derive(Clone, Copy)]
pub(crate) struct ViewChoice<'a> {
    pub preference: &'a PreservationPreference,
    pub used_mask: u128,
    pub used: &'a [bool],
}

impl ViewChoice<'_> {
    #[cfg(test)]
    pub(crate) fn neutral() -> ViewChoice<'static> {
        ViewChoice {
            preference: &NEUTRAL,
            used_mask: 0,
            used: &[],
        }
    }

    pub(crate) fn pick(self, mask: u128) -> RegisterViewId {
        self.preference.pick(mask, self.used_mask)
    }

    pub(crate) fn slice_cost(self, view: RegisterViewId) -> u8 {
        self.preference.slice_cost(view, self.used)
    }
}

pub(crate) struct PreservationPreference {
    /// Views (below 128) that are callee-saved under at least one convention.
    preserved_somewhere_mask: u128,
    /// Views (below 128) that are callee-saved under every convention.
    preserved_everywhere_mask: u128,
    /// For each view below 128, the callee-saved views whose written units
    /// overlap it, so assigning one marks every alias as already saved.
    preserved_aliases: Vec<u128>,
    /// Caller-saved views (below 128) to avoid clobbering when non-argument
    /// scratch registers are available (used for private internal callees so
    /// direct callers can keep arguments live across calls without shuffles).
    avoid_mask: u128,
    /// Per-view static cost (`0`, `1`, `3` or `4`) for views outside the mask range.
    static_cost: Vec<u8>,
    /// Per-view written units, for alias marking outside the mask range.
    write_units: Vec<Vec<register_model::RegisterUnitId>>,
}

impl PreservationPreference {
    pub(crate) fn with_avoided_views(
        physical: &ValidatedPhysicalRegisterModel,
        avoid_mask: u128,
        avoid_views: &[bool],
    ) -> Self {
        let model = physical.model();
        let conventions = &model.conventions;
        let mut static_cost = Vec::with_capacity(model.views.len());
        let mut write_units = Vec::with_capacity(model.views.len());
        let mut preserved_somewhere_mask = 0u128;
        let mut preserved_everywhere_mask = 0u128;
        for (index, view) in model.views.iter().enumerate() {
            let preserving = conventions
                .iter()
                .filter(|convention| {
                    view.write_units
                        .iter()
                        .any(|unit| convention.callee_saved.contains(unit))
                })
                .count();
            let avoided = if index < 128 {
                (avoid_mask & (1u128 << index)) != 0
            } else {
                avoid_views.get(index).copied().unwrap_or(false)
            };
            let cost = if preserving == 0 {
                if avoided { 1 } else { 0 }
            } else if preserving == conventions.len() {
                4
            } else {
                3
            };
            if index < 128 && preserving != 0 {
                preserved_somewhere_mask |= 1u128 << index;
                if preserving == conventions.len() {
                    preserved_everywhere_mask |= 1u128 << index;
                }
            }
            static_cost.push(cost);
            let mut units = view.write_units.clone();
            units.sort_unstable();
            write_units.push(units);
        }
        let mut preserved_aliases = vec![0u128; model.views.len().min(128)];
        for (index, aliases) in preserved_aliases.iter_mut().enumerate() {
            let mut remaining = preserved_somewhere_mask;
            while remaining != 0 {
                let other = remaining.trailing_zeros() as usize;
                remaining &= remaining - 1;
                if write_units[other]
                    .iter()
                    .any(|unit| write_units[index].binary_search(unit).is_ok())
                {
                    *aliases |= 1u128 << other;
                }
            }
        }
        Self {
            preserved_somewhere_mask,
            preserved_everywhere_mask,
            preserved_aliases,
            avoid_mask,
            static_cost,
            write_units,
        }
    }

    /// The preferred view of a non-empty `mask`, given the callee-saved views
    /// `used_mask` already marked saved by earlier assignments.
    pub(crate) fn pick(&self, mask: u128, used_mask: u128) -> RegisterViewId {
        debug_assert!(mask != 0);
        if self.avoid_mask != 0 {
            let unpreserved = mask & !self.preserved_somewhere_mask;
            let scratch = unpreserved & !self.avoid_mask;
            if scratch != 0 {
                return RegisterViewId(scratch.trailing_zeros() as u16);
            }
            if unpreserved != 0 {
                // When forced to spill into argument registers, consume higher
                // argument slots first (e.g., x7..x0 / r9..rdi) so low argument
                // registers stay un-clobbered for direct callers.
                return RegisterViewId((127 - unpreserved.leading_zeros()) as u16);
            }
        }
        let tiers = [
            mask & !self.preserved_somewhere_mask,
            mask & used_mask,
            mask & !self.preserved_everywhere_mask,
            mask,
        ];
        let chosen = tiers.into_iter().find(|tier| *tier != 0).unwrap_or(mask);
        RegisterViewId(chosen.trailing_zeros() as u16)
    }

    /// Callee-saved views marked saved once `view` holds a value.
    pub(crate) fn aliases_of(&self, view: RegisterViewId) -> u128 {
        self.preserved_aliases
            .get(usize::from(view.0))
            .copied()
            .unwrap_or(0)
    }

    /// The cost of `view` given per-view `used` flags (slice path).
    pub(crate) fn slice_cost(&self, view: RegisterViewId, used: &[bool]) -> u8 {
        let index = usize::from(view.0);
        let cost = self.static_cost.get(index).copied().unwrap_or(0);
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
        let Some(units) = self.write_units.get(index) else {
            return;
        };
        for (other, other_units) in self.write_units.iter().enumerate() {
            if self.static_cost[other] >= 3
                && other_units
                    .iter()
                    .any(|unit| units.binary_search(unit).is_ok())
                && let Some(slot) = used.get_mut(other)
            {
                *slot = true;
            }
        }
    }
}
