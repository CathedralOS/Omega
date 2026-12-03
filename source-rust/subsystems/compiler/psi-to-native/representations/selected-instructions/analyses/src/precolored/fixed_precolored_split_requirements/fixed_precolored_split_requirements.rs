/*
  Fixed-constraint live-range split requirement analysis
  (`analyze_fixed_precolored_split_requirements`,
  `ValidatedFixedPrecoloredSplitRequirements`).

  Partitions authenticated source live points and records cut boundaries where
  incoming and fixed-use exact-view domains are incompatible.
*/

#[path = "compute/compute.rs"]
mod compute;
mod error;

use crate::WorkDefect;
pub use error::FixedPrecoloredSplitRequirementError;
use register_homes::{FixedPrecoloredSplitRequirementPlan, FixedPrecoloredSplitRequirementPolicy};

pub fn analyze_fixed_precolored_split_requirements(
    ranges: &crate::ValidatedLiveRanges,
    legality: &crate::ValidatedAllocationLegality,
    fixed: &crate::ValidatedFixedPrecoloredIntervals,
    policy: FixedPrecoloredSplitRequirementPolicy,
    budget: optimization_core::OptimizationWorkBudget,
) -> Result<ValidatedFixedPrecoloredSplitRequirements, FixedPrecoloredSplitRequirementError> {
    let plan = compute::compute(ranges, legality, fixed, policy, budget)?;
    Ok(ValidatedFixedPrecoloredSplitRequirements { plan })
}

validated_plan_carrier!(
    ValidatedFixedPrecoloredSplitRequirements: FixedPrecoloredSplitRequirementPlan
);

pub(super) type SiteKey = (u8, u32, u32, u32, u16, u8);

pub(super) fn site_key(site: selected_instructions::VirtualFixedConstraintSite) -> SiteKey {
    match site {
        selected_instructions::VirtualFixedConstraintSite::Entry => (0, 0, 0, 0, 0, 0),
        selected_instructions::VirtualFixedConstraintSite::Operand {
            position,
            point,
            instruction,
            operand,
            access,
        } => (
            1,
            position.0,
            point.0,
            instruction.0,
            operand,
            access.access_tag(),
        ),
    }
}

pub(super) fn site_point(site: selected_instructions::VirtualFixedConstraintSite) -> u32 {
    match site {
        selected_instructions::VirtualFixedConstraintSite::Entry => 0,
        selected_instructions::VirtualFixedConstraintSite::Operand { point, .. } => point.0,
    }
}

pub(super) fn early_clobber_uses(
    ranges: &selected_instructions::FunctionLiveRanges,
) -> Result<usize, FixedPrecoloredSplitRequirementError> {
    let mut use_count = 0usize;
    for row in &ranges.early_clobbers {
        use_count = use_count
            .checked_add(row.uses.len())
            .ok_or(WorkDefect::Overflow)?;
    }
    Ok(use_count)
}
