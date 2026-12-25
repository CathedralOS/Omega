// Indexes fixed-precolored intervals and entry view transitions to authenticate
// domain breaks at fixed-use operand sites.

use super::super::{SiteKey, site_key, site_point};

use register_model::{RegisterOperandAccess, RegisterViewId};

use crate::FixedPrecoloredSplitRequirementError;
use register_homes::{
    EntryFixedViewTransition, FixedPrecoloredInterval, FunctionAllocationLegality,
    VirtualLegalitySpan,
};
use selected_instructions::VirtualFixedConstraintSite;

pub(super) struct CutIndex<'a> {
    fixed: Vec<((u32, u32), &'a FixedPrecoloredInterval)>, // Sorted by `(block, start_point)` for range lookup.
    transitions: Vec<((SiteKey, u16), u16)>, // Sorted, deduplicated `((to_site, to_view), from_view)` rows.
}

impl<'a> CutIndex<'a> {
    pub fn new(
        fixed: &'a [FixedPrecoloredInterval],
        transitions: &[EntryFixedViewTransition],
    ) -> Self {
        let mut fixed_by_point: Vec<_> = fixed
            .iter()
            .map(|row| ((row.block.0, row.start.0), row))
            .collect();
        fixed_by_point.sort_unstable_by_key(|&(key, _)| key);
        let mut transition_index: Vec<_> = transitions
            .iter()
            .map(|row| ((site_key(row.to_site), row.to_view.0), row.from_view.0))
            .collect();
        transition_index.sort_unstable();
        transition_index.dedup();
        Self {
            fixed: fixed_by_point,
            transitions: transition_index,
        }
    }

    pub(super) fn boundary(
        &self,
        function: usize,
        register: u32,
        legality: &FunctionAllocationLegality,
        point: &VirtualLegalitySpan,
    ) -> Result<(VirtualFixedConstraintSite, RegisterViewId), FixedPrecoloredSplitRequirementError>
    {
        let key = (point.block.0, point.start.0);
        let start = self
            .fixed
            .partition_point(|&(entry_key, _)| entry_key < key);
        let mut end = start;
        while end < self.fixed.len() && self.fixed[end].0 == key {
            end += 1;
        }
        let rows = &self.fixed[start..end];
        if rows.is_empty() {
            return Err(
                FixedPrecoloredSplitRequirementError::UnauthenticatedDomainBreak {
                    function,
                    register,
                    point: point.start.0,
                },
            );
        }
        if rows.len() != 1 {
            return Err(
                FixedPrecoloredSplitRequirementError::AmbiguousFixedCutSite {
                    function,
                    register,
                    point: point.start.0,
                },
            );
        }
        let row = rows[0].1;
        let VirtualFixedConstraintSite::Operand {
            instruction,
            operand,
            access,
            ..
        } = row.site
        else {
            return Err(
                FixedPrecoloredSplitRequirementError::UnauthenticatedDomainBreak {
                    function,
                    register,
                    point: point.start.0,
                },
            );
        };
        if access != RegisterOperandAccess::Use {
            return Err(
                FixedPrecoloredSplitRequirementError::UnsupportedFixedTransitionAccess {
                    function,
                    register,
                    instruction: instruction.0,
                    operand,
                },
            );
        }
        if legality.span_candidates(point) != [row.view] {
            return Err(
                FixedPrecoloredSplitRequirementError::UnauthenticatedDomainBreak {
                    function,
                    register,
                    point: point.start.0,
                },
            );
        }
        Ok((row.site, row.view))
    }

    pub(super) fn require_transition(
        &self,
        function: usize,
        register: u32,
        source: &[RegisterViewId],
        site: VirtualFixedConstraintSite,
        destination: RegisterViewId,
    ) -> Result<(), FixedPrecoloredSplitRequirementError> {
        let key = (site_key(site), destination.0);
        let start = self
            .transitions
            .partition_point(|&(entry_key, _)| entry_key < key);
        let mut matches = 0usize;
        for &(entry_key, from_view) in &self.transitions[start..] {
            if entry_key != key {
                break;
            }
            if source.binary_search(&RegisterViewId(from_view)).is_ok() {
                matches += 1;
                if matches > 1 {
                    break;
                }
            }
        }
        // Require exactly one matching `from_view` in `source` so ambiguous
        // multi-source transitions fail closed as `UnauthenticatedDomainBreak`.
        if matches == 1 {
            Ok(())
        } else {
            Err(
                FixedPrecoloredSplitRequirementError::UnauthenticatedDomainBreak {
                    function,
                    register,
                    point: site_point(site),
                },
            )
        }
    }
}

#[cfg(test)]
mod tests;
