// Resolves fixed-register constraints at live points and early-clobber sites,
// detects pinned execution-owner registers, and enumerates cross-view entry
// transitions.

use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::SelectedBlockId;

use crate::AllocationLegalityError;
use register_homes::EntryFixedViewTransition;
use selected_instructions::{
    EarlyClobberConstraint, LiveRangePoint, VirtualFixedConstraint, VirtualFixedConstraintSite,
    VirtualLiveRange,
};

// Collects fixed views matching a single site; if two distinct views collide,
// we retain the highest view id so the `IllegalFixedView` error is deterministic
// regardless of constraint order.
#[derive(Default, Clone, Copy)]
struct FixedViewAccumulator {
    first: Option<RegisterViewId>, // First fixed view observed at this site.
    ambiguous_max: Option<RegisterViewId>, // Set only when a second, distinct view collides; holds the max view id.
}

impl FixedViewAccumulator {
    #[inline]
    fn record(&mut self, view: RegisterViewId) {
        match self.first {
            None => self.first = Some(view),
            Some(existing) if existing == view => {}
            Some(existing) => {
                let current_max = self.ambiguous_max.unwrap_or(existing);
                self.ambiguous_max = Some(current_max.max(view));
            }
        }
    }

    #[inline]
    fn finish(
        self,
        function_index: usize,
        register: &VirtualLiveRange,
    ) -> Result<Option<RegisterViewId>, AllocationLegalityError> {
        if let Some(max_view) = self.ambiguous_max {
            return Err(AllocationLegalityError::IllegalFixedView {
                function: function_index,
                register: register.virtual_register.0,
                view: max_view.0,
            });
        }
        Ok(self.first)
    }
}

/// When the fixed-activation owner register (`r12` on x86-64, `x19` on AArch64)
/// is withheld from unconstrained allocation, the worker's `ActivationOwner`
/// enters in that register and passes it to suspension crossings without copies.
/// Keep it pinned to that exact view across its entire live range.
pub(super) fn pinned_execution_owner(
    fixed_constraints: &[VirtualFixedConstraint],
    available: &[RegisterViewId],
    physical: &ValidatedPhysicalRegisterModel,
) -> Option<RegisterViewId> {
    // Few registers enter pinned to one view throughout. Test that before
    // finding the owner's view by name.
    let pinned = fixed_constraints.first()?.view;
    if fixed_constraints
        .iter()
        .any(|constraint| constraint.view != pinned)
        || !fixed_constraints
            .iter()
            .any(|constraint| constraint.site == VirtualFixedConstraintSite::Entry)
        || available.binary_search(&pinned).is_ok()
    {
        return None;
    }
    let owner = selected_instructions::calls::private_inputs::execution_owner(physical)?.id;
    (pinned == owner).then_some(owner)
}

pub(super) fn for_early_clobber(
    function_index: usize,
    register: &VirtualLiveRange,
    fixed_constraints: &[VirtualFixedConstraint],
    early: &EarlyClobberConstraint,
) -> Result<Option<RegisterViewId>, AllocationLegalityError> {
    let mut fixed = FixedViewAccumulator::default();
    for constraint in fixed_constraints {
        if matches!(
            constraint.site,
            VirtualFixedConstraintSite::Operand {
                position,
                instruction,
                operand,
                access: register_model::RegisterOperandAccess::Def,
                ..
            } if position == early.position
                && instruction == early.instruction
                && operand == early.def_operand
        ) {
            fixed.record(constraint.view);
        }
    }
    fixed.finish(function_index, register)
}

pub(super) fn at_live_point(
    function_index: usize,
    register: &VirtualLiveRange,
    fixed_constraints: &[VirtualFixedConstraint],
    block: SelectedBlockId,
    point: LiveRangePoint,
    entry_point: Option<(SelectedBlockId, LiveRangePoint)>,
) -> Result<Option<RegisterViewId>, AllocationLegalityError> {
    if fixed_constraints.is_empty() {
        return Ok(None);
    }
    let mut fixed = FixedViewAccumulator::default();
    for constraint in fixed_constraints {
        let applies = match constraint.site {
            VirtualFixedConstraintSite::Entry => entry_point == Some((block, point)),
            VirtualFixedConstraintSite::Operand {
                point: constraint_point,
                ..
            } => constraint_point == point,
        };
        if applies {
            fixed.record(constraint.view);
        }
    }
    fixed.finish(function_index, register)
}

// When a virtual register is pinned to more than one distinct view across its
// live range, emit every `(from_view, to_site, to_view)` transition into a fixed
// `Use` site so the allocator knows which cross-view copies may be required.
pub(super) fn entry_transitions(
    fixed_constraints: &[VirtualFixedConstraint],
) -> Vec<EntryFixedViewTransition> {
    if fixed_constraints.len() < 2 {
        return Vec::new();
    }
    let first_view = fixed_constraints[0].view;
    if fixed_constraints[1..]
        .iter()
        .all(|constraint| constraint.view == first_view)
    {
        return Vec::new();
    }
    let mut pinned = Vec::with_capacity(fixed_constraints.len());
    for constraint in fixed_constraints {
        pinned.push(constraint.view);
    }
    pinned.sort_unstable();
    pinned.dedup();
    let mut transitions = Vec::new();
    for constraint in fixed_constraints {
        let site @ VirtualFixedConstraintSite::Operand {
            access: register_model::RegisterOperandAccess::Use,
            ..
        } = constraint.site
        else {
            continue;
        };
        transitions.extend(
            pinned
                .iter()
                .copied()
                .filter(|from| *from != constraint.view)
                .map(|from| EntryFixedViewTransition {
                    from_view: from,
                    to_site: site,
                    to_view: constraint.view,
                }),
        );
    }
    transitions
}
