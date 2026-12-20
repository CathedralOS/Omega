// Transfers linear claims, affine frontiers, and retained runtime storage when
// reading, taking, writing, or swapping a structural field inside a live resident.

use super::{ProviderStorageBinding, ResidentStorageSlot};
use crate::SortedIdSet;
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{StructuralRuntimePlace, TerminalStructuralValue};
use crate::engine::custody::{bind_result_claim, project_structural_value, whole_value_frontier};
use crate::engine::execution::{LiveClaim, TerminalExecution};
use crate::storage::record::owned_value::{FlatSegmentSpans, OwnedAffineRegion, StagedOwnedValue};
use crate::storage::record::storage::ConstructorStorage;
use semantic_vocabulary::{ClaimId, PlaceId, StructuralTypeId};
use terminal_psi::{
    CompletionReceipt, Operation, OperationKind, OperationResult, StructuralAccess,
    StructuralAffineDiscard, StructuralMultiplicity, StructuralPathQualification,
    StructuralPathSegment, TerminalAccessorKind,
};

/// Only the owned replacement can surrender claims. The view's loan and
/// every unrelated claim remain in the calling frame.
fn validate_replacement_receipts(
    projected: &[(ClaimId, LiveClaim)],
    receipts: &[CompletionReceipt],
) -> Result<(), TerminalInterpretError> {
    if receipts.len() != projected.len() {
        return Err(TerminalInterpretError::CompletionReceiptMismatch);
    }
    if receipts.is_empty() {
        return Ok(());
    }
    // The live claim projection follows the calling frame's claim identity order.
    if receipts.is_sorted_by_key(|receipt| receipt.claim) {
        if receipts
            .iter()
            .zip(projected)
            .any(|(receipt, (id, claim))| {
                receipt.argument_index != 1 || receipt.claim != *id || receipt.path != claim.path
            })
        {
            return Err(TerminalInterpretError::CompletionReceiptMismatch);
        }
        return Ok(());
    }
    let mut supplied: Vec<_> = receipts.iter().collect();
    supplied.sort_unstable_by_key(|receipt| receipt.claim);
    if supplied
        .into_iter()
        .zip(projected)
        .any(|(receipt, (id, claim))| {
            receipt.argument_index != 1 || receipt.claim != *id || receipt.path != claim.path
        })
    {
        return Err(TerminalInterpretError::CompletionReceiptMismatch);
    }
    Ok(())
}

struct ResidentFieldUpdate {
    storage: ConstructorStorage, // Staged replacement subtree (empty on a pure `Take`).
    claim_paths: FlatSegmentSpans, // Resident-relative paths of all claims remaining after the update.
    affine_regions: Vec<OwnedAffineRegion>, // Recomputed affine frontier excluding claims and structural holes.
}

impl TerminalExecution<'_> {
    pub(crate) fn transfer_resident_custody(
        &mut self,
        operation: &Operation,
        binding: ProviderStorageBinding,
        field_path: &[StructuralPathSegment],
        kind: TerminalAccessorKind,
        value_type: StructuralTypeId,
        decoded: Option<(TerminalStructuralValue, ConstructorStorage)>,
    ) -> Result<(), TerminalInterpretError> {
        let OperationKind::BoundaryCall {
            structural_arguments,
            completion_receipts,
            ..
        } = &operation.kind
        else {
            return Err(malformed());
        };
        let incoming = match (kind, structural_arguments.as_slice()) {
            (TerminalAccessorKind::Write | TerminalAccessorKind::Swap, [_, arg])
                if arg.access == StructuralAccess::Owned =>
            {
                Some(arg)
            }
            (TerminalAccessorKind::Read | TerminalAccessorKind::Take, [_]) => None,
            _ => return Err(malformed()),
        };
        let (_, custody, _) = self.live_resident_custody(binding.resident)?;
        let types = self.structural_types();
        let selected = project_structural_value(&types, &custody.value, field_path)?;
        if !crate::boundary::structural_inputs::case_membership::case_projection_with_membership_is_active(
            &types, custody.value.structural_type, field_path, &|prefix| custody.storage.case_at_projection(self, &custody.value, prefix),
        )? {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }
        let hole = StructuralRuntimePlace::from(&selected);
        let declaration = self.structural_declaration(value_type)?;
        let multiplicity = declaration.multiplicity;
        if selected.structural_type != value_type
            || (kind == TerminalAccessorKind::Read && !declaration.is_copyable())
        {
            return Err(malformed());
        }
        // Collect all claims inside `field_path`; an ancestor claim covering
        // `field_path` cannot be partially split by a child-field operation.
        let mut expected = crate::SortedIdSet::new();
        for claim in custody.claim_paths.iter() {
            if let Some(suffix) = claim.strip_prefix(field_path) {
                if !expected.insert(suffix.to_vec()) {
                    return Err(TerminalInterpretError::ClaimTransferMismatch);
                }
            } else if field_path.starts_with(claim) {
                return Err(TerminalInterpretError::ClaimTransferMismatch);
            }
        }
        if (kind == TerminalAccessorKind::Read && !expected.is_empty())
            || (kind == TerminalAccessorKind::Write
                && !custody.vacant_fields.iter().any(|p| p == field_path)
                && !terminal_semantics::discardable_store_value(
                    types,
                    value_type,
                    multiplicity,
                    !expected.is_empty(),
                ))
        {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }
        let projected = incoming
            .map(|source| {
                crate::engine::custody::projected_ownership_claims(&self.live_claims, source)
            })
            .transpose()?
            .unwrap_or_default();
        validate_replacement_receipts(&projected, completion_receipts)?;
        let mut claims = self.live_claims.clone();
        for receipt in completion_receipts {
            claims.remove(&receipt.claim);
        }
        let mut frontier = self.live_affine_frontier.clone();
        let mut consumed = Vec::new();
        let returned = match (&operation.result, decoded) {
            (OperationResult::Unit, None) if kind == TerminalAccessorKind::Write => None,
            (OperationResult::Structural(result), Some((returned, decoded)))
                if kind != TerminalAccessorKind::Write =>
            {
                if self.result_place_in_use(result.place)
                    || result.structural_type != value_type
                    || returned.structural_type != value_type
                    || result.multiplicity != multiplicity
                    || !result.qualification_establishments.is_empty()
                    || !result
                        .qualifications
                        .iter()
                        .all(|domain| selected.qualifications.contains(domain))
                {
                    return Err(malformed());
                }
                let mut storage = ConstructorStorage::new(self.account.as_ref());
                storage.stage_resident_part(
                    self,
                    &custody.storage,
                    &selected,
                    &StructuralRuntimePlace::from(&returned),
                    decoded,
                    kind != TerminalAccessorKind::Read,
                )?;
                storage.validate_projected_memberships(
                    self,
                    &returned,
                    &result.projected_qualifications,
                )?;
                let active = |r: &StructuralAffineDiscard| {
                    storage.case_at_projection(self, &returned, &r.path)
                };
                self.bind_expected_access_claims(result, &mut expected, &active, |binding| {
                    bind_result_claim(&mut claims, binding, result)
                })?;
                let mut result_frontier = SortedIdSet::new();
                self.stage_result_affine_frontier(result, &mut result_frontier, &active)?;
                if multiplicity == StructuralMultiplicity::Affine {
                    for region in &result_frontier {
                        let mut path = field_path.to_vec();
                        path.extend_from_slice(&region.path);
                        if !custody
                            .affine_regions
                            .iter()
                            .any(|held| path.starts_with(&held.path))
                        {
                            return Err(TerminalInterpretError::AffineFrontierMismatch);
                        }
                    }
                }
                frontier.extend(result_frontier);
                Some((result.place, returned, storage.into_detached()?))
            }
            _ => return Err(malformed()),
        };
        let mut cursor = self.local_structural_identities.cursor();
        let replacement = incoming
            .map(|argument| {
                let staged =
                    self.stage_owned_value(argument, value_type, multiplicity, &mut cursor)?;
                // The initialized window keeps the same membership contract across stores.
                let (required, projected) = StructuralPathQualification::select_restorable(
                    &custody.value.qualifications,
                    &custody.value.projected_qualifications,
                    field_path,
                )
                .ok_or(malformed())?;
                if !required
                    .iter()
                    .all(|q| staged.value.qualifications.contains(q))
                    || !projected
                        .iter()
                        .all(|q| staged.value.projected_qualifications.contains(q))
                {
                    return Err(malformed());
                }
                if (multiplicity != StructuralMultiplicity::Unrestricted
                    || !staged.claim_paths.is_empty())
                    && !self.stage_constructor_operand(argument, &mut frontier, &mut consumed)?
                {
                    return Err(TerminalInterpretError::ClaimTransferMismatch);
                }
                Ok(staged)
            })
            .transpose()?;
        let update = if kind == TerminalAccessorKind::Read {
            None
        } else {
            Some(self.prepare_resident_field_update(
                custody,
                field_path,
                &hole,
                replacement.as_ref(),
                structural_arguments[0].place,
            )?)
        };
        let operands = self.prepare_constructor_operands(frontier, &consumed, claims)?;
        let loan_completions = self.loan_completions_for_operation(operation.id)?;
        if let Some(update) = update {
            let ResidentStorageSlot::Live { cells, .. } =
                self.provider_storage.residents.get_mut(binding.resident)
            else {
                return Err(malformed());
            };
            let update_result = cells.single_mut_with(|custody| {
                custody
                    .storage
                    .replace_resident_part(&hole, update.storage)?;
                custody.claim_paths = update.claim_paths;
                custody.affine_regions = update.affine_regions;
                Ok::<(), TerminalInterpretError>(())
            });
            match update_result {
                Some(result) => result?,
                None => return Err(malformed()),
            }
        }
        operands.commit(self)?;
        if let Some((place, value, storage)) = returned {
            storage.install(self)?;
            self.structural_values.insert(place, value)?;
        }
        self.local_structural_identities.commit_cursor(cursor);
        self.complete_loan_custody(&loan_completions)
    }

    fn prepare_resident_field_update(
        &self,
        custody: &StagedOwnedValue,
        field_path: &[StructuralPathSegment],
        hole: &StructuralRuntimePlace,
        replacement: Option<&StagedOwnedValue>,
        receiver: PlaceId,
    ) -> Result<ResidentFieldUpdate, TerminalInterpretError> {
        let mut incoming_storage = ConstructorStorage::new(self.account.as_ref());
        let mut claim_paths = FlatSegmentSpans::default();
        for path in custody
            .claim_paths
            .iter()
            .filter(|path| !path.starts_with(field_path))
        {
            claim_paths.push(path);
        }
        if let Some(incoming) = replacement {
            incoming_storage.stage_resident_part(
                self,
                &incoming.storage,
                &incoming.value,
                hole,
                ConstructorStorage::new(self.account.as_ref()),
                true,
            )?;
            for relative in incoming.claim_paths.iter() {
                claim_paths.push_joined(field_path, relative);
            }
        }
        let types = self.structural_types();
        let active = |r: &StructuralAffineDiscard| {
            if let Some(relative) = r.path.strip_prefix(field_path) {
                return replacement
                    .and_then(|s| s.storage.case_at_projection(self, &s.value, relative));
            }
            custody
                .storage
                .case_at_projection(self, &custody.value, &r.path)
        };
        // Scalar holes constrain occupancy only. Their refill transfers no affine value.
        let structural_holes = custody.vacant_fields.iter().filter(|&path| {
            if path == field_path {
                return false;
            }
            terminal_semantics::runtime_structural_path_tip(
                types,
                custody.value.structural_type,
                path,
            )
            .is_some_and(|tip| {
                !matches!(
                    tip.shape,
                    terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
                )
            })
        });
        let exclusions = claim_paths
            .iter()
            .chain(structural_holes)
            .chain(replacement.is_none().then_some(field_path));
        let affine = whole_value_frontier(
            &types,
            receiver,
            custody.value.structural_type,
            self.structural_declaration(custody.value.structural_type)?
                .multiplicity,
            exclusions,
            &active,
        )?
        .into_iter()
        .map(|r| OwnedAffineRegion {
            path: r.path,
            structural_type: r.structural_type,
        })
        .collect();
        Ok(ResidentFieldUpdate {
            storage: incoming_storage,
            claim_paths,
            affine_regions: affine,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::calls::frames::tests::empty_program;
    use crate::storage::reference::ReferenceReferent;
    use semantic_vocabulary::PlaceId;

    fn value(id: u64, path: &[StructuralPathSegment]) -> TerminalStructuralValue {
        TerminalStructuralValue {
            opaque_identity: id,
            structural_type: StructuralTypeId::new(1).unwrap(),
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            path: path.to_vec(),
        }
    }

    #[test]
    fn resident_swap_keeps_displaced_and_replacement_referents_distinct() {
        let mut execution = TerminalExecution::start_with_program(
            empty_program(),
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            None,
        )
        .unwrap();
        let field = StructuralPathSegment::Field(terminal_psi::TerminalIdentityIndex(1));
        let sibling = StructuralPathSegment::Field(terminal_psi::TerminalIdentityIndex(2));
        let selected = value(10, &[field]);
        let neighbor = value(10, &[sibling]);
        let incoming = value(20, &[]);
        let returned = value(30, &[]);
        let mut retained = ConstructorStorage::new(None);
        let mut replacement = ConstructorStorage::new(None);
        for (storage, home, referent) in [
            (&mut retained, &selected, 101),
            (&mut replacement, &incoming, 202),
        ] {
            storage
                .stage_reference(
                    StructuralRuntimePlace::from(home),
                    ReferenceReferent::from_view(value(referent, &[])),
                )
                .unwrap();
        }
        retained
            .stage_reference(
                StructuralRuntimePlace::from(&neighbor),
                ReferenceReferent::from_view(value(303, &[])),
            )
            .unwrap();
        let decoded_pointer = || {
            let mut decoded = ConstructorStorage::new(None);
            decoded
                .require_resident_reference(StructuralRuntimePlace::from(&returned))
                .unwrap();
            decoded
        };
        let mut result = ConstructorStorage::new(None);
        assert!(
            result
                .stage_resident_part(
                    &execution,
                    &ConstructorStorage::new(None),
                    &selected,
                    &StructuralRuntimePlace::from(&returned),
                    decoded_pointer(),
                    true,
                )
                .is_err()
        );
        result
            .stage_resident_part(
                &execution,
                &retained,
                &selected,
                &StructuralRuntimePlace::from(&returned),
                decoded_pointer(),
                true,
            )
            .unwrap();
        let mut refill = ConstructorStorage::new(None);
        let hole = StructuralRuntimePlace::from(&selected);
        refill
            .stage_resident_part(
                &execution,
                &replacement,
                &incoming,
                &hole,
                ConstructorStorage::new(None),
                true,
            )
            .unwrap();
        retained.replace_resident_part(&hole, refill).unwrap();
        retained
            .into_detached()
            .unwrap()
            .install(&mut execution)
            .unwrap();
        result
            .into_detached()
            .unwrap()
            .install(&mut execution)
            .unwrap();
        for (home, expected) in [(&returned, 101), (&selected, 202), (&neighbor, 303)] {
            assert_eq!(
                execution
                    .reference_referents
                    .get(&StructuralRuntimePlace::from(home))
                    .unwrap()
                    .view
                    .opaque_identity,
                expected
            );
        }
    }

    #[test]
    fn replacement_requires_the_exact_active_claim_identity_and_path() {
        let place = PlaceId::new(1).unwrap();
        let first = ClaimId::new(1).unwrap();
        let second = ClaimId::new(2).unwrap();
        let path = vec![StructuralPathSegment::Field(
            terminal_psi::TerminalIdentityIndex(2),
        )];
        let claims = [(
            first,
            LiveClaim::at(place, path.clone(), StructuralMultiplicity::Linear),
        )];
        let exact = CompletionReceipt {
            argument_index: 1,
            claim: first,
            path,
        };
        for wrong in [
            CompletionReceipt {
                claim: second,
                ..exact.clone()
            },
            CompletionReceipt {
                path: vec![],
                ..exact.clone()
            },
            CompletionReceipt {
                argument_index: 0,
                ..exact.clone()
            },
        ] {
            assert!(validate_replacement_receipts(&claims, &[wrong]).is_err());
        }
        assert!(validate_replacement_receipts(&claims, &[]).is_err());
        validate_replacement_receipts(&claims, &[exact]).unwrap();
    }
}
