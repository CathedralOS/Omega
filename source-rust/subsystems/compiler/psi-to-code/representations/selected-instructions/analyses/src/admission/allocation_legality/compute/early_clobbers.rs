// Computes legal candidate view sets at each early-clobber definition site for
// a virtual register.

use std::sync::Arc;

use register_model::{RegisterClass, RegisterViewId};

use super::{fixed_views, view_candidates::CandidateViews};
use crate::AllocationLegalityError;
use register_homes::VirtualEarlyClobberPointLegality;
use selected_instructions::{EarlyClobberConstraint, VirtualLiveRange};

pub fn compute(
    function_index: usize,
    early_clobbers: &[&EarlyClobberConstraint],
    register: &VirtualLiveRange,
    class: &RegisterClass,
    available: &[RegisterViewId],
    views: &mut CandidateViews<'_>,
) -> Result<Vec<VirtualEarlyClobberPointLegality>, AllocationLegalityError> {
    if early_clobbers.is_empty() {
        return Ok(Vec::new());
    }
    let mut early_clobber_points = Vec::with_capacity(early_clobbers.len());
    for &early in early_clobbers {
        if early.def_class != register.class {
            return Err(AllocationLegalityError::UnknownClass {
                function: function_index,
                register: register.virtual_register.0,
                class: early.def_class.0,
            });
        }
        let fixed = fixed_views::for_early_clobber(function_index, register, early)?;
        // Pass `is_write = true` because an early-clobber def writes its
        // destination before inputs finish reading, so write-only units on the
        // view must also be conflict-free at `early.early_point`.
        let candidates = views.candidates_at(
            function_index,
            register,
            class,
            available,
            early.block,
            early.early_point,
            fixed,
            true,
        )?;
        if candidates.is_empty() {
            return Err(AllocationLegalityError::NoCandidateViews {
                function: function_index,
                register: register.virtual_register.0,
                block: early.block.0,
                point: early.early_point.0,
            });
        }
        early_clobber_points.push(VirtualEarlyClobberPointLegality {
            block: early.block,
            position: early.position,
            instruction: early.instruction,
            operand: early.def_operand,
            point: early.early_point,
            candidates: Arc::clone(candidates),
        });
    }
    Ok(early_clobber_points)
}
