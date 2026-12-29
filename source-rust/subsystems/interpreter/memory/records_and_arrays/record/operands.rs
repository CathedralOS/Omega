// Stages and commits linear claim transport, affine frontier splitting, and
// consumed operand subtree retirement for record and aggregate constructors.

use crate::SortedIdSet;
use crate::boundary::errors::TerminalInterpretError;
use crate::boundary::structural_inputs::case_membership::case_projection_with_membership_is_active;
use crate::boundary::values::StructuralRuntimePlace;
use crate::engine::custody::{
    resolve_single_structural_argument, resolve_structural_path_type, whole_path_discard,
};
use crate::engine::execution::{LiveClaim, TerminalExecution};
use crate::storage::scalar_array::initialization::ArrayRetirement;
use semantic_vocabulary::{PlaceId, StructuralCaseId, StructuralTypeId};
use terminal_psi::{
    StructuralAffineDiscard, StructuralArgument, StructuralMultiplicity, StructuralOperationResult,
    StructuralPathSegment,
};

fn frontier_place_start(place: PlaceId) -> StructuralAffineDiscard {
    StructuralAffineDiscard {
        place,
        path: Vec::new(),
        structural_type: StructuralTypeId::new(1).expect("1 is nonzero"),
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum ResultClaimOrigin {
    Construction, // Fresh aggregate construction; may mint an intrinsic nominal root claim.
    Transfer,     // Ownership transfer of an existing value; never mints a new nominal root.
}

pub(crate) struct PreparedConstructorOperands {
    homes: Vec<(Option<semantic_vocabulary::PlaceId>, ArrayRetirement)>, // Whole-place binding (if root consumed) plus subtree retirement plan.
    frontier: Option<SortedIdSet<StructuralAffineDiscard>>,
    claims: Option<crate::SortedIdMap<semantic_vocabulary::ClaimId, LiveClaim>>,
}

impl PreparedConstructorOperands {
    pub(crate) fn commit(
        self,
        execution: &mut TerminalExecution<'_>,
    ) -> Result<(), TerminalInterpretError> {
        let had_homes = !self.homes.is_empty();
        for (whole_place, retirement) in self.homes {
            execution.prune_subtree(retirement)?;
            if let Some(place) = whole_place {
                execution.structural_values.remove(&place);
            }
        }
        if let Some(frontier) = self.frontier {
            execution.live_affine_frontier = frontier;
        }
        if let Some(claims) = self.claims {
            execution.live_claims = claims;
        }
        if had_homes {
            execution.mark_retired_storage_dirty_if_needed();
        }
        Ok(())
    }
}

// Fast path for dense monotonic `ClaimId` slices: probe the direct offset from
// the first ID before falling back to binary search on the interior slice.
fn lookup_transported_claim(
    transported: &[(semantic_vocabulary::ClaimId, Vec<StructuralPathSegment>)],
    claim: semantic_vocabulary::ClaimId,
) -> Option<usize> {
    let first = transported.first()?;
    if claim < first.0 {
        return None;
    }
    if claim == first.0 {
        return Some(0);
    }
    let last_index = transported.len() - 1;
    if last_index == 0 {
        return None;
    }
    let last = &transported[last_index];
    if claim > last.0 {
        return None;
    }
    if claim == last.0 {
        return Some(last_index);
    }
    if last_index <= 1 {
        return None;
    }
    if let Ok(offset) = usize::try_from(claim.get() - first.0.get())
        && let Some(candidate) = transported.get(offset)
        && candidate.0 == claim
    {
        return Some(offset);
    }
    transported[1..last_index]
        .binary_search_by_key(&claim, |(id, _)| *id)
        .ok()
        .map(|offset| offset + 1)
}

fn bind_constructor_claims(
    origin: ResultClaimOrigin,
    result: &StructuralOperationResult,
    is_live: impl Fn(semantic_vocabulary::ClaimId) -> bool,
    mut transported: Vec<(semantic_vocabulary::ClaimId, Vec<StructuralPathSegment>)>,
    nominal_root: Option<semantic_vocabulary::ClaimId>,
    active: impl Fn(&[StructuralPathSegment]) -> Result<bool, TerminalInterpretError>,
) -> Result<Vec<(semantic_vocabulary::ClaimId, LiveClaim)>, TerminalInterpretError> {
    let invalid = || TerminalInterpretError::ClaimTransferMismatch;
    if origin == ResultClaimOrigin::Transfer && nominal_root.is_some() {
        return Err(invalid());
    }
    if transported.len() > 1 && !transported.windows(2).all(|pair| pair[0].0 < pair[1].0) {
        if !transported.is_sorted_by_key(|(id, _)| *id) {
            transported.sort_unstable_by_key(|(id, _)| *id);
        }
        if transported.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(invalid());
        }
    }
    let mut consumed_transported = vec![false; transported.len()];
    let mut remaining_transported = transported.len();
    let mut bound = Vec::with_capacity(result.claims.len());
    for binding in &result.claims {
        let transported_position = lookup_transported_claim(&transported, binding.claim)
            .filter(|&position| !consumed_transported[position]);
        if !active(&binding.path)? {
            if transported_position.is_some() || is_live(binding.claim) {
                return Err(invalid());
            }
            continue;
        }
        match transported_position {
            Some(position) if transported[position].1.as_slice() == binding.path.as_ref() => {
                consumed_transported[position] = true;
                remaining_transported -= 1;
            }
            None if nominal_root == Some(binding.claim) => {}
            _ => return Err(invalid()),
        }
        bound.push((
            binding.claim,
            LiveClaim::at(
                result.place,
                binding.path.to_vec(),
                StructuralMultiplicity::Linear,
            ),
        ));
    }
    if remaining_transported != 0 {
        return Err(invalid());
    }
    if bound.len() > 1 && !bound.windows(2).all(|pair| pair[0].0 < pair[1].0) {
        if !bound.is_sorted_by_key(|(id, _)| *id) {
            bound.sort_unstable_by_key(|(id, _)| *id);
        }
        if bound.windows(2).any(|pair| pair[0].0 == pair[1].0) {
            return Err(invalid());
        }
    }
    Ok(bound)
}

impl TerminalExecution<'_> {
    pub(crate) fn stored_case_at_value(
        &self,
        value: &crate::boundary::values::TerminalStructuralValue,
        path: &[StructuralPathSegment],
    ) -> Option<StructuralCaseId> {
        crate::boundary::structural_inputs::case_membership::stored_case_at_projection(
            &self.structural_types(),
            value,
            &self.array_initialization.cases(&self.structural_cases),
            path,
        )
    }

    pub(crate) fn stored_case_at(
        &self,
        current: &StructuralAffineDiscard,
    ) -> Option<StructuralCaseId> {
        self.stored_case_at_value(self.structural_values.get(&current.place)?, &current.path)
    }

    pub(crate) fn validate_transferred_affine_complement(
        &self,
        source: &StructuralArgument,
        result: &StructuralOperationResult,
        result_frontier: &SortedIdSet<StructuralAffineDiscard>,
        result_case: &impl Fn(&StructuralAffineDiscard) -> Option<StructuralCaseId>,
    ) -> Result<(), TerminalInterpretError> {
        let types = self.structural_types();
        for (_, claim) in
            crate::engine::custody::projected_ownership_claims(&self.live_claims, source)?
        {
            if claim.path.is_empty() && claim.multiplicity != Some(result.multiplicity) {
                return Err(TerminalInterpretError::ClaimTransferMismatch);
            }
        }
        let mut actual: SortedIdSet<StructuralAffineDiscard> = self
            .live_affine_frontier
            .range(frontier_place_start(source.place)..)
            .take_while(|entry| entry.place == source.place)
            .cloned()
            .collect();
        let source_case = |current: &StructuralAffineDiscard| self.stored_case_at(current);
        if let Some(containing) = actual
            .iter()
            .find(|entry| source.path.starts_with(&entry.path) && entry.path != source.path)
            .cloned()
        {
            actual.remove(&containing);
            crate::engine::custody::split_affine_frontier_at_projection(
                &types,
                &mut actual,
                containing,
                &source.path,
                &source_case,
            )?;
            actual.insert(StructuralAffineDiscard {
                place: source.place,
                path: source.path.to_vec(),
                structural_type: result.structural_type,
            });
        }
        // A separately owned component may still hold a linear claim.
        // Compare cleanup regions after those claims take their own
        // regions out, as when forming the destination frontier.
        if !actual.is_empty() && !self.live_claims.is_empty() {
            let covered_claims = self
                .live_claims
                .values()
                .filter_map(|claim| {
                    (claim.place == Some(source.place)
                        && actual
                            .iter()
                            .any(|entry| claim.path.starts_with(&entry.path)))
                    .then_some((source.place, claim.path.as_slice()))
                })
                .collect::<Vec<_>>();
            if !covered_claims.is_empty() {
                crate::engine::custody::exclude_linear_regions(
                    &types,
                    &mut actual,
                    covered_claims,
                    &source_case,
                )?;
            }
        }
        let mut remaining = result_frontier
            .range(frontier_place_start(result.place)..)
            .take_while(|entry| entry.place == result.place)
            .cloned()
            .collect::<SortedIdSet<_>>();
        for entry in actual
            .iter()
            .filter(|entry| entry.path.starts_with(&source.path))
        {
            let path = &entry.path[source.path.len()..];
            let containing = remaining
                .iter()
                .find(|expected| path.starts_with(&expected.path))
                .cloned()
                .ok_or(TerminalInterpretError::AffineFrontierMismatch)?;
            let selected = resolve_structural_path_type(&types, result.structural_type, path)?;
            if selected != entry.structural_type {
                return Err(TerminalInterpretError::AffineFrontierMismatch);
            }
            remaining.remove(&containing);
            crate::engine::custody::split_affine_frontier_at_projection(
                &types,
                &mut remaining,
                containing,
                path,
                result_case,
            )?;
        }
        if !remaining.is_empty() {
            return Err(TerminalInterpretError::AffineFrontierMismatch);
        }
        Ok(())
    }

    pub(crate) fn stage_constructor_operand(
        &self,
        argument: &StructuralArgument,
        frontier: &mut SortedIdSet<StructuralAffineDiscard>,
        consumed: &mut Vec<StructuralArgument>,
    ) -> Result<bool, TerminalInterpretError> {
        let owned = self.require_owned_value_claims(argument)?;
        let affine = self
            .live_affine_frontier
            .range(frontier_place_start(argument.place)..)
            .take_while(|entry| entry.place == argument.place)
            .any(|entry| {
                terminal_semantics::structural_paths_may_overlap(&entry.path, &argument.path)
            });
        if affine {
            if argument.path.is_empty() {
                if crate::engine::custody::remove_frontier_entries_for_place(
                    frontier,
                    argument.place,
                    |_| true,
                ) == 0
                {
                    return Err(TerminalInterpretError::AffineFrontierMismatch);
                }
            } else if !crate::engine::custody::consume_projected_affine_complement(
                &self.structural_types(),
                &self.structural_values,
                &self.array_initialization.cases(&self.structural_cases),
                frontier,
                argument,
            )? {
                return Err(TerminalInterpretError::AffineFrontierMismatch);
            }
            consumed.push(argument.clone());
            return Ok(true);
        }

        // A linear value can carry its only claim in an unselected case.
        // Its live source must still move exactly once, even when there is
        // no active payload to transfer and no affine region to discard.
        let claimed = self.live_claims.values().any(|claim| {
            claim.place == Some(argument.place) && claim.path.starts_with(&argument.path)
        });
        if owned != Some(StructuralMultiplicity::Linear) && !claimed {
            return if argument.path.is_empty() {
                Ok(false)
            } else {
                Err(TerminalInterpretError::AffineFrontierMismatch)
            };
        }
        if consumed.iter().any(|previous| {
            previous.place == argument.place
                && (previous.path.starts_with(&argument.path)
                    || argument.path.starts_with(&previous.path))
        }) {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }
        consumed.push(argument.clone());
        Ok(true)
    }

    pub(crate) fn stage_constructor_claims(
        &self,
        origin: ResultClaimOrigin,
        result: &StructuralOperationResult,
        operands: &[(&StructuralArgument, Vec<StructuralPathSegment>)],
        frontier: &mut SortedIdSet<StructuralAffineDiscard>,
        case_membership: &impl Fn(&StructuralAffineDiscard) -> Option<StructuralCaseId>,
    ) -> Result<crate::SortedIdMap<semantic_vocabulary::ClaimId, LiveClaim>, TerminalInterpretError>
    {
        let invalid = || TerminalInterpretError::ClaimTransferMismatch;
        let nominal_root = match result.claims.as_slice() {
            [binding]
                if origin == ResultClaimOrigin::Construction
                    && result.multiplicity == StructuralMultiplicity::Linear
                    && binding.path.is_empty()
                    && !self.live_claims.contains_key(&binding.claim) =>
            {
                let types = self.structural_types();
                if types
                    .get(&result.structural_type)
                    .is_some_and(|declaration| {
                        declaration.owns_linear_claim
                            && declaration.multiplicity == StructuralMultiplicity::Linear
                            && matches!(
                                declaration.shape,
                                terminal_psi::StructuralTypeShape::Record { .. }
                                    | terminal_psi::StructuralTypeShape::Sum { .. }
                                    | terminal_psi::StructuralTypeShape::TargetSum { .. }
                                    | terminal_psi::StructuralTypeShape::Mixed { .. }
                            )
                    })
                {
                    let roster = self.program.claim_roster().map_err(|reason| {
                        TerminalInterpretError::VerifiedOperationContractInvalid { reason }
                    })?;
                    let lookup = |identity| types.get(&identity);
                    let claim_types =
                        terminal_semantics::owned_structure::ClaimTypes::prepared(&lookup, &roster);
                    (terminal_semantics::owned_structure::intrinsic_claim_root_by(
                        &claim_types,
                        result.structural_type,
                    ) == Ok(true))
                    .then_some(binding.claim)
                } else {
                    None
                }
            }
            _ => None,
        };
        let mut remaining = self.live_claims.clone();
        let mut transported = Vec::new();
        if !self.live_claims.is_empty() {
            for (argument, destination) in operands {
                for (identity, claim) in &self.live_claims {
                    if claim.place != Some(argument.place) {
                        continue;
                    }
                    let Some(suffix) = claim.path.strip_prefix(argument.path.as_slice()) else {
                        continue;
                    };
                    let mut path = Vec::with_capacity(destination.len() + suffix.len());
                    path.extend_from_slice(destination);
                    path.extend_from_slice(suffix);
                    if remaining.remove(identity).is_none() {
                        return Err(invalid());
                    }
                    transported.push((*identity, path));
                }
            }
        }
        let bound = bind_constructor_claims(
            origin,
            result,
            |identity| self.live_claims.contains_key(&identity),
            transported,
            nominal_root,
            |path| self.constructor_claim_is_active(result, path, case_membership),
        )?;
        for (identity, claim) in bound {
            if remaining.insert(identity, claim).is_some() {
                return Err(invalid());
            }
        }
        self.stage_result_affine_frontier(result, frontier, case_membership)?;
        Ok(remaining)
    }

    pub(crate) fn constructor_claim_is_active(
        &self,
        result: &StructuralOperationResult,
        path: &[StructuralPathSegment],
        membership: &impl Fn(&StructuralAffineDiscard) -> Option<StructuralCaseId>,
    ) -> Result<bool, TerminalInterpretError> {
        let types = self.structural_types();
        case_projection_with_membership_is_active(&types, result.structural_type, path, &|prefix| {
            let structural_type =
                resolve_structural_path_type(&types, result.structural_type, prefix).ok()?;
            membership(&StructuralAffineDiscard {
                place: result.place,
                path: prefix.to_vec(),
                structural_type,
            })
        })
    }

    pub(crate) fn stage_result_affine_frontier(
        &self,
        result: &StructuralOperationResult,
        frontier: &mut SortedIdSet<StructuralAffineDiscard>,
        case_membership: &impl Fn(&StructuralAffineDiscard) -> Option<StructuralCaseId>,
    ) -> Result<(), TerminalInterpretError> {
        if result.multiplicity == StructuralMultiplicity::Affine {
            let mut active_claims = Vec::new();
            for claim in &result.claims {
                if self.constructor_claim_is_active(result, &claim.path, case_membership)? {
                    active_claims.push((result.place, claim.path.as_ref()));
                }
            }
            let root = whole_path_discard(result.place, result.structural_type);
            if !frontier.insert(root) {
                return Err(TerminalInterpretError::AffineFrontierMismatch);
            }
            if !active_claims.is_empty() {
                crate::engine::custody::exclude_linear_regions(
                    &self.structural_types(),
                    frontier,
                    active_claims,
                    case_membership,
                )?;
            }
        }
        Ok(())
    }

    pub(crate) fn commit_constructor_operands(
        &mut self,
        frontier: SortedIdSet<StructuralAffineDiscard>,
        consumed: &[StructuralArgument],
        claims: crate::SortedIdMap<semantic_vocabulary::ClaimId, LiveClaim>,
    ) -> Result<(), TerminalInterpretError> {
        self.prepare_constructor_operands(frontier, consumed, claims)?
            .commit(self)?;
        Ok(())
    }

    pub(crate) fn prepare_constructor_operands(
        &self,
        frontier: SortedIdSet<StructuralAffineDiscard>,
        consumed: &[StructuralArgument],
        claims: crate::SortedIdMap<semantic_vocabulary::ClaimId, LiveClaim>,
    ) -> Result<PreparedConstructorOperands, TerminalInterpretError> {
        self.prepare_constructor_operands_optional(Some(frontier), consumed, Some(claims))
    }

    pub(crate) fn prepare_constructor_operands_optional(
        &self,
        frontier: Option<SortedIdSet<StructuralAffineDiscard>>,
        consumed: &[StructuralArgument],
        claims: Option<crate::SortedIdMap<semantic_vocabulary::ClaimId, LiveClaim>>,
    ) -> Result<PreparedConstructorOperands, TerminalInterpretError> {
        let homes = consumed
            .iter()
            .map(|argument| {
                let child = resolve_single_structural_argument(
                    &self.structural_types(),
                    &self.structural_values,
                    argument,
                )?;
                Ok((
                    argument.path.is_empty().then_some(argument.place),
                    self.prepare_subtree_retirement(&StructuralRuntimePlace::from(&child))?,
                ))
            })
            .collect::<Result<Vec<_>, TerminalInterpretError>>()?;
        Ok(PreparedConstructorOperands {
            homes,
            frontier,
            claims,
        })
    }
}

#[cfg(test)]
mod claim_binding_tests {
    use super::*;
    use semantic_vocabulary::{ClaimId, PlaceId, StructuralTypeId};
    use terminal_psi::{StructuralResultClaimBinding, TerminalIdentityIndex};

    fn result(
        multiplicity: StructuralMultiplicity,
        paths: &[(u64, Vec<StructuralPathSegment>)],
    ) -> StructuralOperationResult {
        StructuralOperationResult {
            place: PlaceId::new(1).unwrap(),
            structural_type: StructuralTypeId::new(1).unwrap(),
            multiplicity,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
            qualification_establishments: Vec::new().into(),
            claims: paths
                .iter()
                .map(|(id, path)| StructuralResultClaimBinding {
                    claim: ClaimId::new(*id).unwrap(),
                    path: path.clone().into(),
                })
                .collect(),
        }
    }
    fn field(id: u32) -> Vec<StructuralPathSegment> {
        vec![StructuralPathSegment::Field(TerminalIdentityIndex(id))]
    }
    fn claim_pairs(
        paths: &[(u64, Vec<StructuralPathSegment>)],
    ) -> Vec<(ClaimId, Vec<StructuralPathSegment>)> {
        paths
            .iter()
            .map(|(id, path)| (ClaimId::new(*id).unwrap(), path.clone()))
            .collect()
    }
    fn bind_claims(
        origin: ResultClaimOrigin,
        result: &StructuralOperationResult,
        transported: &[(u64, Vec<StructuralPathSegment>)],
        nominal_root: Option<ClaimId>,
        active: impl Fn(&[StructuralPathSegment]) -> Result<bool, TerminalInterpretError>,
    ) -> Result<Vec<(ClaimId, LiveClaim)>, TerminalInterpretError> {
        bind_constructor_claims(
            origin,
            result,
            |_| false,
            claim_pairs(transported),
            nominal_root,
            active,
        )
    }

    #[test]
    fn transported_sibling_claims_stay_linear_in_an_affine_result() {
        let paths = [(1, field(1)), (2, field(2))];
        let result = result(StructuralMultiplicity::Affine, &paths);
        let bound = bind_claims(ResultClaimOrigin::Transfer, &result, &paths, None, |_| {
            Ok(true)
        })
        .unwrap();
        assert_eq!(bound.len(), 2);
        for binding in &result.claims {
            let claim = &bound
                .iter()
                .find(|(identity, _)| *identity == binding.claim)
                .unwrap()
                .1;
            assert_eq!(claim.place, Some(result.place));
            assert_eq!(claim.path.as_slice(), binding.path.as_ref());
            assert_eq!(claim.multiplicity, Some(StructuralMultiplicity::Linear));
        }
    }

    #[test]
    fn a_new_root_never_subsumes_transported_children_or_mints_during_transfer() {
        let root = ClaimId::new(3).unwrap();
        let result = result(StructuralMultiplicity::Linear, &[(3, Vec::new())]);
        let fresh = bind_claims(
            ResultClaimOrigin::Construction,
            &result,
            &[],
            Some(root),
            |_| Ok(true),
        )
        .unwrap();
        assert_eq!(fresh.len(), 1);
        assert!(
            bind_claims(
                ResultClaimOrigin::Transfer,
                &result,
                &[],
                Some(root),
                |_| Ok(true),
            )
            .is_err()
        );
        let children = [(1, field(1)), (2, field(2))];
        assert!(
            bind_claims(
                ResultClaimOrigin::Construction,
                &result,
                &children,
                Some(root),
                |_| Ok(true),
            )
            .is_err()
        );
    }

    #[test]
    fn inactive_case_bindings_cannot_hide_a_transported_claim() {
        let case_field = |case_id, field_index| {
            vec![
                StructuralPathSegment::Case(
                    semantic_vocabulary::StructuralCaseId::new(case_id).unwrap(),
                ),
                StructuralPathSegment::Field(TerminalIdentityIndex(field_index)),
            ]
        };
        let (first, second) = (case_field(1, 1), case_field(2, 2));
        let result = result(
            StructuralMultiplicity::Affine,
            &[(1, first.clone()), (2, second.clone())],
        );
        let bound = bind_claims(
            ResultClaimOrigin::Transfer,
            &result,
            &[(1, first.clone())],
            None,
            |path| Ok(path == first),
        )
        .unwrap();
        assert_eq!(bound.len(), 1);
        assert!(
            bind_claims(
                ResultClaimOrigin::Transfer,
                &result,
                &[(1, first.clone()), (2, second)],
                None,
                |path| Ok(path == first),
            )
            .is_err()
        );
    }
}
