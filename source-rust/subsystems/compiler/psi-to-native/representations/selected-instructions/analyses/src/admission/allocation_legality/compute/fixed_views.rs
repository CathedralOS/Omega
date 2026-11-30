use std::collections::BTreeSet;

use register_model::{RegisterViewId, ValidatedPhysicalRegisterModel};
use selected_instructions::SelectedBlockId;

use crate::AllocationLegalityError;
use register_homes::EntryFixedViewTransition;
use selected_instructions::{
    EarlyClobberConstraint, LiveRangePoint, VirtualFixedConstraintSite, VirtualLiveRange,
};

/// When the fixed-activation owner register (`r12` on x86-64, `x19` on AArch64)
/// is withheld from unconstrained allocation, the worker's `ActivationOwner`
/// enters in that register and passes it to suspension crossings without copies.
/// Keep it pinned to that exact view across its entire live range.
pub(super) fn pinned_execution_owner(
    register: &VirtualLiveRange,
    available: &[RegisterViewId],
    physical: &ValidatedPhysicalRegisterModel,
) -> Option<RegisterViewId> {
    let owner = selected_instructions::calls::private_inputs::execution_owner(physical)?.id;
    if available.binary_search(&owner).is_ok() || register.fixed_constraints.is_empty() {
        return None;
    }
    let has_entry = register.fixed_constraints.iter().any(|constraint| {
        constraint.site == VirtualFixedConstraintSite::Entry && constraint.view == owner
    });
    let all_owner = register
        .fixed_constraints
        .iter()
        .all(|constraint| constraint.view == owner);
    (has_entry && all_owner).then_some(owner)
}

pub(super) fn for_early_clobber(
    function_index: usize,
    register: &VirtualLiveRange,
    early: &EarlyClobberConstraint,
) -> Result<Option<RegisterViewId>, AllocationLegalityError> {
    let fixed = register
        .fixed_constraints
        .iter()
        .filter_map(|constraint| match constraint.site {
            VirtualFixedConstraintSite::Operand {
                position,
                instruction,
                operand,
                access: register_model::RegisterOperandAccess::Def,
                ..
            } if position == early.position
                && instruction == early.instruction
                && operand == early.def_operand =>
            {
                Some(constraint.view)
            }
            _ => None,
        })
        .collect::<BTreeSet<_>>();
    reject_ambiguous(function_index, register, fixed)
}

pub(super) fn at_live_point(
    function_index: usize,
    register: &VirtualLiveRange,
    block: SelectedBlockId,
    point: LiveRangePoint,
    entry_point: Option<(SelectedBlockId, LiveRangePoint)>,
) -> Result<Option<RegisterViewId>, AllocationLegalityError> {
    if register.fixed_constraints.is_empty() {
        return Ok(None);
    }
    let mut fixed = BTreeSet::new();
    for constraint in &register.fixed_constraints {
        let applies = match constraint.site {
            VirtualFixedConstraintSite::Entry => entry_point == Some((block, point)),
            VirtualFixedConstraintSite::Operand {
                point: constraint_point,
                ..
            } => constraint_point == point,
        };
        if applies {
            fixed.insert(constraint.view);
        }
    }
    reject_ambiguous(function_index, register, fixed)
}

pub(super) fn entry_transitions(register: &VirtualLiveRange) -> Vec<EntryFixedViewTransition> {
    if register.fixed_constraints.len() < 2 {
        return Vec::new();
    }
    let pinned = register
        .fixed_constraints
        .iter()
        .map(|constraint| constraint.view)
        .collect::<BTreeSet<_>>();
    if pinned.len() < 2 {
        return Vec::new();
    }
    let mut transitions = Vec::new();
    for constraint in &register.fixed_constraints {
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

fn reject_ambiguous(
    function_index: usize,
    register: &VirtualLiveRange,
    fixed: BTreeSet<RegisterViewId>,
) -> Result<Option<RegisterViewId>, AllocationLegalityError> {
    if fixed.len() > 1 {
        return Err(AllocationLegalityError::IllegalFixedView {
            function: function_index,
            register: register.virtual_register.0,
            view: fixed.last().expect("two fixed views exist").0,
        });
    }
    Ok(fixed.into_iter().next())
}
