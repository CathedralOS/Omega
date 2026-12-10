use super::super::{SiteKey, site_key, site_point};
use std::collections::{BTreeMap, BTreeSet};

use register_model::{RegisterOperandAccess, RegisterViewId};

use crate::FixedPrecoloredSplitRequirementError;
use register_homes::{EntryFixedViewTransition, FixedPrecoloredInterval, VirtualLegalitySpan};
use selected_instructions::VirtualFixedConstraintSite;

pub(super) struct CutIndex<'a> {
    fixed: BTreeMap<(u32, u32), Vec<&'a FixedPrecoloredInterval>>,
    transitions: BTreeMap<(SiteKey, u16), BTreeSet<u16>>,
}

impl<'a> CutIndex<'a> {
    pub fn new(
        fixed: &'a [FixedPrecoloredInterval],
        transitions: &[EntryFixedViewTransition],
    ) -> Self {
        let mut fixed_by_point = BTreeMap::<_, Vec<_>>::new();
        for row in fixed {
            fixed_by_point
                .entry((row.block.0, row.start.0))
                .or_default()
                .push(row);
        }
        let mut transition_index = BTreeMap::<_, BTreeSet<_>>::new();
        for row in transitions {
            transition_index
                .entry((site_key(row.to_site), row.to_view.0))
                .or_default()
                .insert(row.from_view.0);
        }
        Self {
            fixed: fixed_by_point,
            transitions: transition_index,
        }
    }

    pub(super) fn boundary(
        &self,
        function: usize,
        register: u32,
        point: &VirtualLegalitySpan,
    ) -> Result<(VirtualFixedConstraintSite, RegisterViewId), FixedPrecoloredSplitRequirementError>
    {
        let rows = self.fixed.get(&(point.block.0, point.start.0));
        let Some(rows) = rows else {
            return Err(
                FixedPrecoloredSplitRequirementError::UnauthenticatedDomainBreak {
                    function,
                    register,
                    point: point.start.0,
                },
            );
        };
        if rows.len() != 1 {
            return Err(
                FixedPrecoloredSplitRequirementError::AmbiguousFixedCutSite {
                    function,
                    register,
                    point: point.start.0,
                },
            );
        }
        let row = rows[0];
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
        if point.candidates.as_ref() != [row.view] {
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
        let unique = self
            .transitions
            .get(&(site_key(site), destination.0))
            .is_some_and(|from| {
                let mut matching = from
                    .iter()
                    .copied()
                    .filter(|view| source.binary_search(&RegisterViewId(*view)).is_ok());
                matching.next().is_some() && matching.next().is_none()
            });
        if unique {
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
