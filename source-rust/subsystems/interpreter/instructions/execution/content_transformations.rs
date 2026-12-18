// Validates parent ownership claims, descendant accounting, and active case memberships for `TransformContent` operations.

use crate::boundary::errors::TerminalInterpretError;
use crate::engine::execution::TerminalExecution;
use crate::storage::record::storage::ConstructorValue;
use semantic_vocabulary::ClaimId;
use terminal_psi::{ContentTransformationDerivation, StructuralArgument};
use terminal_semantics::structural_paths_may_overlap;

impl TerminalExecution<'_> {
    pub(crate) fn content_parent_claims(
        &self,
        parents: &[StructuralArgument],
        derivations: &[ContentTransformationDerivation],
    ) -> Result<Vec<ClaimId>, TerminalInterpretError> {
        let invalid = || TerminalInterpretError::ClaimTransferMismatch;
        if parents.is_empty() && derivations.is_empty() {
            return Ok(Vec::new());
        }
        if parents.is_empty() || derivations.is_empty() {
            return Err(invalid());
        }
        let module = &self.program.catalogs;
        // Every derived input claim must match a live claim owned by one of the
        // listed parents, and conversely those parents may not hold any extra
        // unaccounted claims or live affine frontier entries.
        let mut expected = Vec::new();
        for derived in derivations {
            for input in &derived.inputs {
                let root = self
                    .structural_values
                    .get(&input.subject.root)
                    .ok_or_else(invalid)?;
                let path = terminal_semantics::content_transformations::structural_path(
                    module.types.structural_types.iter(),
                    &module.identities,
                    root.structural_type,
                    &input.subject.segments,
                )
                .ok_or_else(invalid)?;
                let claim = self.live_claims.get(&input.claim).ok_or_else(invalid)?;
                if claim.place != Some(input.subject.root)
                    || claim.path != path
                    || !parents.iter().any(|parent| {
                        parent.place == input.subject.root && path.starts_with(&parent.path)
                    })
                {
                    return Err(invalid());
                }
                if !expected.contains(&input.claim) {
                    expected.push(input.claim);
                }
            }
        }
        let mut actual = Vec::new();
        let mut types = module
            .types
            .structural_types
            .iter()
            .map(|declaration| (declaration.id, declaration))
            .collect::<Vec<_>>();
        if !types.is_sorted_by_key(|(id, _)| *id) {
            types.sort_unstable_by_key(|(id, _)| *id);
        }
        let mut boundaries = module
            .types
            .structural_types
            .iter()
            .filter_map(|declaration| {
                (declaration.owns_linear_claim || declaration.nominal_cleanup.is_some())
                    .then_some(declaration.id)
            })
            .collect::<Vec<_>>();
        if !boundaries.is_sorted() {
            boundaries.sort_unstable();
        }
        boundaries.dedup();
        let structural_types = self.structural_types();
        let active_cases = self.array_initialization.cases(&self.structural_cases);
        for parent in parents {
            if parent.access != terminal_psi::StructuralAccess::Owned {
                return Err(invalid());
            }
            let selected = ConstructorValue::resolve(self, parent)?;
            if let ConstructorValue::Access(value) = &selected
                && (crate::engine::custody::has_live_loan(self.reference_referents.as_map(), value)
                    || self
                        .reference_referents
                        .as_map()
                        .range(
                            crate::boundary::values::StructuralRuntimePlace {
                                opaque_identity: value.opaque_identity,
                                path: Vec::new(),
                            }..,
                        )
                        .take_while(|(carrier, _)| carrier.opaque_identity == value.opaque_identity)
                        .any(|(carrier, _)| {
                            structural_paths_may_overlap(&carrier.path, &value.path)
                        }))
            {
                return Err(TerminalInterpretError::ContentTransformationMismatch(
                    "content parent retains a live loan or resident reference descriptor",
                ));
            }
            let claims =
                crate::engine::custody::projected_ownership_claims(&self.live_claims, parent)?;
            if claims.is_empty() {
                return Err(invalid());
            }
            let root = self
                .structural_values
                .get(&parent.place)
                .ok_or_else(invalid)?;
            let accounted = expected
                .iter()
                .filter_map(|identity| self.live_claims.get(identity))
                .filter(|claim| claim.place == Some(parent.place))
                .map(|claim| claim.path.clone())
                .collect::<Vec<_>>();
            terminal_semantics::owned_structure::validate_accounted_descendants(
                &types,
                &boundaries,
                selected.structural_type(),
                &parent.path,
                &accounted,
                &|path, case| {
                    crate::boundary::structural_inputs::case_membership::stored_case_at_projection(
                        &structural_types,
                        root,
                        &active_cases,
                        path,
                    ) == Some(case)
                },
            )
            .map_err(TerminalInterpretError::ContentTransformationMismatch)?;
            for (identity, _) in &claims {
                if actual.contains(identity) {
                    return Err(invalid());
                }
                actual.push(*identity);
            }
            if self
                .live_affine_frontier
                .range(crate::engine::custody::frontier_place_start(parent.place)..)
                .take_while(|entry| entry.place == parent.place)
                .any(|entry| structural_paths_may_overlap(&entry.path, &parent.path))
            {
                return Err(TerminalInterpretError::AffineFrontierMismatch);
            }
            let (whole, projected) = selected.memberships();
            terminal_semantics::content_transformations::validate_parent_memberships(
            &module.types.structural_types,
            &module.types.structural_domains,
            &module.identities,
            root.structural_type,
            parent,
            derivations,
            whole,
            projected,
            &|relative| {
                let mut path = Vec::with_capacity(parent.path.len() + relative.len());
                path.extend_from_slice(&parent.path);
                for segment in relative {
                    if let terminal_psi::StructuralPathSegment::Case(case) = segment
                        && crate::boundary::structural_inputs::case_membership::stored_case_at_projection(
                            &structural_types,
                            root,
                            &active_cases,
                            &path,
                        )
                        .is_some_and(|selected| selected != *case)
                    {
                        return true;
                    }
                    path.push(segment.clone());
                }
                false
            },
        )
        .map_err(TerminalInterpretError::ContentTransformationMismatch)?;
        }
        if expected.len() > 1 && !expected.is_sorted() {
            expected.sort_unstable();
        }
        if actual.len() > 1 && !actual.is_sorted() {
            actual.sort_unstable();
        }
        if expected != actual {
            return Err(invalid());
        }
        Ok(expected)
    }
}
