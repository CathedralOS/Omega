// Structural ownership, linear claim ledgers, affine cleanup frontiers, argument binding,
// field-store restoration, and borrowed-window custody for the Terminal Psi engine.
//
// Custody splits into two ledgers maintained alongside live structural values:
// - `live_claims` (`SortedIdMap<ClaimId, LiveClaim>`) tracks linear obligations at exact
//   `(place, path)` projections. At call boundaries `transfer_claims` matches caller claims to
//   callee `EntryClaim`s by projected path (skipping inactive sum cases), `rebind_structural_result_claims`
//   maps returned callee claims back onto the caller's result place, and `complete_claims` drains
//   claims covered by completion receipts.
// - `live_affine_frontier` (`SortedIdSet<StructuralAffineDiscard>`) tracks owned affine regions
//   that still require cleanup. Splitting a projection replaces the containing entry with its
//   non-erased siblings; `decompose_owned_subject` trades an intact record wrapper's custody entry
//   (and optional intrinsic linear claim) for its field entries without moving payload storage.
//
// Scope boundary: this anchor owns linear claim binding/transfer/rebind/completion, cleanup-action
// commits, owned-subject decomposition, structural path-type resolution, and the `windows`
// submodule for loan completions and window move/store staging. Affine frontier splitting lives in
// `affine_frontier.rs`, call/entry argument binding and aliasing checks live in
// `argument_binding.rs`, complete-value linear-claim validation lives in `complete_values.rs`, and
// upward sibling coalescing after field stores lives in `field_stores.rs`.
//
// Provenance: unit tests for frontier range edits, sibling coalescing, moves, claim transfers,
// decomposition, and retained-lender aliasing live in `tests.rs`.

mod affine_frontier;
mod argument_binding;
pub(crate) mod complete_values;
pub(crate) mod field_stores;
#[cfg(test)]
pub(crate) mod tests;

pub(crate) use affine_frontier::*;
pub(crate) use argument_binding::*;

pub(crate) mod windows {
    use crate::boundary::errors::{TerminalInterpretError, malformed};
    use crate::boundary::values::StructuralRuntimePlace;
    use crate::engine::custody::{project_structural_value, verified_structural_place};
    use crate::engine::execution::{LiveClaim, TerminalExecution};
    use semantic_vocabulary::{ClaimId, PlaceId};
    use terminal_psi::{
        StructuralAccess, StructuralAffineDiscard, StructuralArgument, StructuralMultiplicity,
        StructuralOperationResult, StructuralPathSegment,
    };
    use terminal_semantics::structural_paths_may_overlap;

    impl TerminalExecution<'_> {
        pub(crate) fn loan_completions_for_operation(
            &self,
            operation: semantic_vocabulary::OperationId,
        ) -> Result<Vec<terminal_psi::LoanCompletion>, TerminalInterpretError> {
            if let Some(compiled) = self.program.compiled()
                && let Some(compiled_machine) =
                    compiled.compiled_machine_if_ready(self.current_machine)
                && !compiled_machine.has_loan_completion(operation)
            {
                return Ok(Vec::new());
            }
            let machine = self.program.verified_machine(self.current_machine)?;
            if machine.loan_completions.is_empty() {
                return Ok(Vec::new());
            }
            Ok(machine
                .loan_completions
                .iter()
                .filter(|completion| completion.operation == operation)
                .cloned()
                .collect())
        }
        pub(crate) fn complete_loan_custody(
            &mut self,
            completions: &[terminal_psi::LoanCompletion],
        ) -> Result<(), TerminalInterpretError> {
            if completions.is_empty() {
                return Ok(());
            }
            let mut claims = self.live_claims.clone();
            let mut frontier = self.live_affine_frontier.clone();
            for completion in completions {
                let owner = verified_structural_place(&self.structural_values, completion.place)?;
                let returned =
                    project_structural_value(&self.structural_types(), owner, &completion.path)?;
                if completion
                    .claims
                    .iter()
                    .any(|binding| !binding.path.starts_with(&completion.path))
                {
                    return Err(TerminalInterpretError::ClaimTransferMismatch);
                }
                claims.retain(|_, claim| {
                    claim.place != Some(completion.place)
                        || !claim.path.starts_with(&completion.path)
                });
                let active_claims = self.active_claims_in_value(owner, &completion.claims)?;
                for binding in &active_claims {
                    if claims
                        .insert(
                            binding.claim,
                            LiveClaim::at(
                                completion.place,
                                binding.path.to_vec(),
                                StructuralMultiplicity::Linear,
                            ),
                        )
                        .is_some()
                    {
                        return Err(TerminalInterpretError::ClaimTransferMismatch);
                    }
                }
                let case_membership =
                    |current: &StructuralAffineDiscard| self.stored_case_at(current);
                if let Some(containing) = frontier
                    .range(super::frontier_place_start(completion.place)..)
                    .take_while(|entry| entry.place == completion.place)
                    .find(|entry| {
                        entry.path != completion.path && completion.path.starts_with(&entry.path)
                    })
                    .cloned()
                {
                    frontier.remove(&containing);
                    crate::engine::custody::split_affine_frontier_at_projection(
                        &self.structural_types(),
                        &mut frontier,
                        containing,
                        &completion.path,
                        &case_membership,
                    )?;
                }
                super::remove_frontier_entries_for_place(
                    &mut frontier,
                    completion.place,
                    |entry| entry.path.starts_with(&completion.path),
                );
                if completion.multiplicity == StructuralMultiplicity::Affine {
                    frontier.insert(StructuralAffineDiscard {
                        place: completion.place,
                        path: completion.path.clone(),
                        structural_type: returned.structural_type,
                    });
                    crate::engine::custody::exclude_linear_regions(
                        &self.structural_types(),
                        &mut frontier,
                        active_claims
                            .iter()
                            .map(|claim| (completion.place, claim.path.as_ref())),
                        &case_membership,
                    )?;
                }
            }
            self.live_claims = claims;
            self.live_affine_frontier = frontier;
            Ok(())
        }

        pub(crate) fn owned_window_projection(
            &self,
            root: PlaceId,
            value: &crate::boundary::values::TerminalStructuralValue,
            path: &[StructuralPathSegment],
            hole: &StructuralRuntimePlace,
        ) -> Result<Option<StructuralArgument>, TerminalInterpretError> {
            let (machine, body) = self
                .program
                .verified_machine_with_body(self.current_machine)?;
            if path.contains(&StructuralPathSegment::Referent)
                || self.element_view_values.contains_key(&root)
                || body
                    .structural_parameter(machine, root)
                    .is_some_and(|parameter| parameter.access == StructuralAccess::MutableBorrow)
            {
                return Ok(None);
            }
            if hole.opaque_identity != value.opaque_identity {
                return Err(malformed());
            }
            let path = hole
                .path
                .strip_prefix(value.path.as_slice())
                .ok_or(malformed())?
                .to_vec();
            Ok(Some(StructuralArgument {
                place: root,
                path: path.into(),
                access: StructuralAccess::Owned,
            }))
        }

        pub(crate) fn stage_window_move_custody(
            &self,
            source: PlaceId,
            path: &[StructuralPathSegment],
            hole: &StructuralRuntimePlace,
            result: &StructuralOperationResult,
            frontier: &mut crate::SortedIdSet<StructuralAffineDiscard>,
        ) -> Result<crate::SortedIdMap<ClaimId, LiveClaim>, TerminalInterpretError> {
            let selected = crate::boundary::values::TerminalStructuralValue {
                opaque_identity: hole.opaque_identity,
                structural_type: result.structural_type,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                path: hole.path.clone(),
            };
            let mut active_result = result.clone();
            active_result.claims = self
                .active_claims_in_value(&selected, &result.claims)?
                .into();
            let result = &active_result;
            let case_membership = |current: &StructuralAffineDiscard| {
                self.stored_case_at_value(&selected, &current.path)
            };
            let storage = self.structural_value(source)?;
            if let Some(argument) = self.owned_window_projection(source, storage, path, hole)? {
                let selected = self
                    .live_claims
                    .iter()
                    .filter(|(_, claim)| {
                        claim.place == Some(source) && claim.path.starts_with(&argument.path)
                    })
                    .collect::<Vec<_>>();
                if selected.len() != result.claims.len()
                    || result.claims.iter().any(|binding| {
                        !selected.iter().any(|(identity, claim)| {
                            **identity == binding.claim
                                && claim.path.strip_prefix(argument.path.as_slice())
                                    == Some(binding.path.as_ref())
                        })
                    })
                {
                    return Err(TerminalInterpretError::ClaimTransferMismatch);
                }
                if result.multiplicity == StructuralMultiplicity::Unrestricted
                    && selected.is_empty()
                    && !self
                        .live_affine_frontier
                        .range(super::frontier_place_start(source)..)
                        .take_while(|entry| entry.place == source)
                        .any(|entry| structural_paths_may_overlap(&entry.path, &argument.path))
                {
                    return Ok(self.live_claims.clone());
                }
                self.stage_constructor_operand(&argument, frontier, &mut Vec::new())?;
                return self.stage_constructor_claims(
                    crate::storage::record::ResultClaimOrigin::Transfer,
                    result,
                    &[(&argument, Vec::new())],
                    frontier,
                    &case_membership,
                );
            }
            let mut claims = self.live_claims.clone();
            for binding in &result.claims {
                super::bind_result_claim(&mut claims, binding, result)?;
            }
            self.stage_result_affine_frontier(result, frontier, &case_membership)?;
            Ok(claims)
        }

        pub(crate) fn stage_window_store_claims(
            &self,
            claims: &mut crate::SortedIdMap<ClaimId, LiveClaim>,
            destination: PlaceId,
            storage: &crate::boundary::values::TerminalStructuralValue,
            path: &[StructuralPathSegment],
            hole: &StructuralRuntimePlace,
            value: &StructuralArgument,
            frontier: &mut crate::SortedIdSet<StructuralAffineDiscard>,
        ) -> Result<(), TerminalInterpretError> {
            let destination = self.owned_window_projection(destination, storage, path, hole)?;
            for (identity, claim) in &self.live_claims {
                if claim.place != Some(value.place) {
                    continue;
                }
                let Some(relative) = claim.path.strip_prefix(value.path.as_slice()) else {
                    continue;
                };
                claims.remove(identity);
                let Some(destination) = &destination else {
                    continue;
                };
                let mut restored = claim.clone();
                restored.place = Some(destination.place);
                restored.path = destination.path.iter().chain(relative).cloned().collect();
                if claims.values().any(|held| {
                    held.place == restored.place
                        && structural_paths_may_overlap(&held.path, &restored.path)
                }) {
                    return Err(TerminalInterpretError::ClaimTransferMismatch);
                }
                if let Some(containing) = frontier
                    .range(super::frontier_place_start(destination.place)..)
                    .take_while(|entry| entry.place == destination.place)
                    .find(|entry| restored.path.starts_with(&entry.path))
                    .cloned()
                {
                    frontier.remove(&containing);
                    super::split_affine_frontier_at_linear_claim(
                        &self.structural_types(),
                        frontier,
                        containing,
                        &restored.path,
                        &|current| {
                            if let Some(relative) =
                                current.path.strip_prefix(destination.path.as_slice())
                            {
                                let root = self.structural_values.get(&value.place)?;
                                let selected = project_structural_value(
                                    &self.structural_types(),
                                    root,
                                    &value.path,
                                )
                                .ok()?;
                                self.stored_case_at_value(&selected, relative)
                            } else {
                                self.stored_case_at_value(storage, &current.path)
                            }
                        },
                    )?;
                }
                claims.insert(*identity, restored);
            }
            Ok(())
        }
    }
}

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::structural_inputs::case_membership::CaseSelections;
use crate::boundary::values::StructuralRuntimePlace;
use crate::boundary::values::{
    TerminalScalarValue, TerminalStructuralPrimitiveValue, TerminalStructuralValue,
};
use crate::engine::execution::LiveClaim;
use crate::engine::scalar_operations::terminal_scalar_belongs_to_type;
use crate::storage::flat_ordered_map::FlatOrderedMap;
use crate::storage::reference;
use crate::storage::runtime_rows::RuntimeRows;
use build_model::accounting::EvaluationInvocationAccount;
use semantic_vocabulary::{ClaimId, PlaceId, ScalarType, StructuralFieldId, StructuralTypeId};
use terminal_psi::TerminalMachine;
use terminal_psi::{
    BoundaryMachineDeclaration, ClaimTransfer, CompletionReceipt, EntryClaim, StructuralAccess,
    StructuralAffineDiscard, StructuralArgument, StructuralMultiplicity, StructuralOperationResult,
    StructuralParameterDeclaration, StructuralPathSegment, StructuralResultClaimBinding,
    StructuralTypeDeclaration, StructuralTypeShape, TerminalAffineCleanupAction,
    find_structural_case,
};

pub(crate) fn bind_result_claim(
    live_claims: &mut crate::SortedIdMap<ClaimId, crate::engine::execution::LiveClaim>,
    binding: &StructuralResultClaimBinding,
    result: &StructuralOperationResult,
) -> Result<(), TerminalInterpretError> {
    if live_claims
        .insert(
            binding.claim,
            LiveClaim::at(result.place, binding.path.to_vec(), result.multiplicity),
        )
        .is_some()
    {
        return Err(malformed());
    }
    Ok(())
}

pub(crate) fn place_is_claimed(
    claims: &crate::SortedIdMap<ClaimId, LiveClaim>,
    place: PlaceId,
) -> bool {
    claims.values().any(|claim| claim.place == Some(place))
}

pub(crate) fn require_owned_value_claims<'claims>(
    structural_types: &crate::embedding::program::ProgramDeclarations<
        '_,
        StructuralTypeDeclaration,
    >,
    roster: Result<&terminal_semantics::owned_structure::ClaimRoster, &'static str>,
    live_claims: impl Iterator<Item = &'claims LiveClaim> + Clone,
    root_type: StructuralTypeId,
    argument: &StructuralArgument,
    selected_case: &impl Fn(&[StructuralPathSegment], semantic_vocabulary::StructuralCaseId) -> bool,
) -> Result<(), TerminalInterpretError> {
    if argument.access != StructuralAccess::Owned {
        return Ok(());
    }
    let selected = resolve_structural_path_type(structural_types, root_type, &argument.path)?;
    let refusal = |reason| TerminalInterpretError::OwnedValueCustodyMismatch {
        source: argument.place,
        structural_type: selected,
        path_length: argument.path.len(),
        path_prefix: argument.path.iter().take(4).cloned().collect(),
        reason,
    };
    let claims = live_claims.filter(|claim| {
        claim.place == Some(argument.place)
            && (claim.path.starts_with(&argument.path) || argument.path.starts_with(&claim.path))
    });
    if claims
        .clone()
        .any(|claim| claim.multiplicity != Some(StructuralMultiplicity::Linear))
    {
        return Err(refusal(
            "owned value claim has no exact linear multiplicity",
        ));
    }
    let roster = roster.map_err(refusal)?;
    let lookup = |identity| structural_types.get(&identity);
    let claim_types = terminal_semantics::owned_structure::ClaimTypes::prepared(&lookup, roster);
    terminal_semantics::owned_structure::validate_owned_claim_frontier(
        &claim_types,
        selected,
        &argument.path,
        claims.map(|claim| claim.path.as_slice()),
        selected_case,
    )
    .map_err(refusal)
}

impl crate::engine::execution::TerminalExecution<'_> {
    /// Return the selected multiplicity only for an owned inline value whose
    /// active claims and affine regions have been checked.
    pub(crate) fn require_owned_value_claims(
        &self,
        argument: &StructuralArgument,
    ) -> Result<Option<StructuralMultiplicity>, TerminalInterpretError> {
        if argument.access != StructuralAccess::Owned {
            return Ok(None);
        }
        if let Some(home) = self.linear_homes.get(&argument.place) {
            return Err(TerminalInterpretError::OwnedValueCustodyMismatch {
                source: argument.place,
                structural_type: home.structural_type,
                path_length: argument.path.len(),
                path_prefix: argument.path.iter().take(4).cloned().collect(),
                reason: "owned operand is an unestablished storage home",
            });
        }
        let (machine, body) = self
            .program
            .verified_machine_with_body(self.current_machine)?;
        let root_type = machine
            .structural_place_type(argument.place)
            .ok_or(malformed())?;
        if body
            .structural_parameter(machine, argument.place)
            .is_some_and(|parameter| parameter.access != StructuralAccess::Owned)
            || !terminal_semantics::projection_stays_in_inline_storage(
                self.structural_types(),
                root_type,
                &argument.path,
            )
        {
            return Ok(None);
        }
        let selected = terminal_semantics::runtime_structural_path_tip(
            self.structural_types(),
            root_type,
            &argument.path,
        )
        .ok_or(malformed())?;
        let component_covers_operand = self
            .live_affine_frontier
            .range(frontier_place_start(argument.place)..)
            .take_while(|component| component.place == argument.place)
            .any(|component| argument.path.starts_with(&component.path));
        if selected.multiplicity != StructuralMultiplicity::Unrestricted
            && !component_covers_operand
        {
            validate_complete_affine_frontier(
                &self.structural_types(),
                &self.structural_values,
                &self.array_initialization.cases(&self.structural_cases),
                &self.live_affine_frontier,
                self.live_claims.values(),
                argument,
                selected.id,
            )
            .map_err(|error| match error {
                TerminalInterpretError::AffineFrontierMismatch => {
                    TerminalInterpretError::OwnedValueCustodyMismatch {
                        source: argument.place,
                        structural_type: selected.id,
                        path_length: argument.path.len(),
                        path_prefix: argument.path.iter().take(4).cloned().collect(),
                        reason: "owned operand is not a complete live value",
                    }
                }
                other @ TerminalInterpretError::UnsuppliedErasedEntryInputs { .. }
                | other @ TerminalInterpretError::ZeroInitializedArgumentInvalid { .. }
                | other @ TerminalInterpretError::StructuralContentsArgumentInvalid { .. }
                | other @ TerminalInterpretError::StructuralContentsResultInvalid { .. }
                | other @ TerminalInterpretError::UnboundExternalCompletions { .. }
                | other @ TerminalInterpretError::ExternalCompletion(_)
                | other @ TerminalInterpretError::ExternalCompletionProviderReturned { .. }
                | other @ TerminalInterpretError::NoNormalInvocationReturned { .. }
                | other @ TerminalInterpretError::ScalarEntryQualificationUnsupported
                | other @ TerminalInterpretError::HostAddressMixed
                | other @ TerminalInterpretError::UnsupportedCapability(_)
                | other @ TerminalInterpretError::UnsupportedSemanticVariant(_)
                | other @ TerminalInterpretError::ScalarDescriptorNotRetained { .. }
                | other @ TerminalInterpretError::ResidentStorage(_)
                | other @ TerminalInterpretError::StructuralReturnAffineFrontierMismatch {
                    ..
                }
                | other @ TerminalInterpretError::UnsettledReturnFrontier { .. }
                | other @ TerminalInterpretError::StructuralReturnClaimsMismatch { .. }
                | other @ TerminalInterpretError::AffineProjectionNotRepresentable { .. }
                | other @ TerminalInterpretError::AccessViewInputsRequireCustody
                | other @ TerminalInterpretError::AccessReference(_)
                | other @ TerminalInterpretError::AccessViewInputEstablishmentDuplicate { .. }
                | other @ TerminalInterpretError::AccessViewInputEstablishmentUnexpected {
                    ..
                }
                | other @ TerminalInterpretError::AccessViewInputEstablishmentAliasing(_)
                | other @ TerminalInterpretError::AccessViewReferent(_)
                | other @ TerminalInterpretError::AccessViewInput(_)
                | other @ TerminalInterpretError::ArgumentCount { .. }
                | other @ TerminalInterpretError::ArgumentType { .. }
                | other @ TerminalInterpretError::ArgumentIntegerOutsideType { .. }
                | other @ TerminalInterpretError::StructuralArgumentCount { .. }
                | other @ TerminalInterpretError::StructuralArgumentType { .. }
                | other @ TerminalInterpretError::StructuralQualificationsNonCanonical
                | other @ TerminalInterpretError::StructuralCallResultContract { .. }
                | other @ TerminalInterpretError::StructuralArgumentPreparation { .. }
                | other @ TerminalInterpretError::StructuralStorePreparation { .. }
                | other @ TerminalInterpretError::ReferenceFormation { .. }
                | other @ TerminalInterpretError::StructuralQualificationMissing(_)
                | other @ TerminalInterpretError::StructuralArgumentAliasing(_)
                | other @ TerminalInterpretError::StructuralPrimitiveValueCount { .. }
                | other @ TerminalInterpretError::StructuralPrimitiveValueInvalid { .. }
                | other @ TerminalInterpretError::StructuralPrimitiveValueType { .. }
                | other @ TerminalInterpretError::StructuralPrimitiveStorageMissing(_)
                | other @ TerminalInterpretError::StructuralIdentityExhausted
                | other @ TerminalInterpretError::StructuralScalarFieldMissing { .. }
                | other @ TerminalInterpretError::StructuralScalarFieldArgumentInvalid { .. }
                | other @ TerminalInterpretError::BoundaryQualificationMissing { .. }
                | other @ TerminalInterpretError::ClaimTransferMismatch
                | other @ TerminalInterpretError::OwnedValueCustodyMismatch { .. }
                | other @ TerminalInterpretError::ContentTransformationMismatch(_)
                | other @ TerminalInterpretError::ResourceProfile { .. }
                | other @ TerminalInterpretError::ValueImage(_)
                | other @ TerminalInterpretError::ValueImageGeometry(_)
                | other @ TerminalInterpretError::CompletionReceiptMismatch
                | other @ TerminalInterpretError::ProviderInstallationIdentityMismatch
                | other @ TerminalInterpretError::FoldedConstantClosure(_)
                | other @ TerminalInterpretError::InstallationServiceReach(_)
                | other @ TerminalInterpretError::EntryResultObservation(_)
                | other @ TerminalInterpretError::UnclosedScalarApplication(_)
                | other @ TerminalInterpretError::ScalarApplicationEvaluation(_)
                | other @ TerminalInterpretError::UnclosedArrayExtent(_)
                | other @ TerminalInterpretError::TargetContextIdentityMismatch
                | other @ TerminalInterpretError::TargetLayoutSelectionIdentityMismatch
                | other @ TerminalInterpretError::TargetLayoutSelectionMissing(_)
                | other @ TerminalInterpretError::TargetLayoutSelection(_)
                | other @ TerminalInterpretError::TerminalEntry(_)
                | other @ TerminalInterpretError::RuntimeSupplySelectionRejected { .. }
                | other @ TerminalInterpretError::ProviderInstallationMissing(_)
                | other @ TerminalInterpretError::VerifiedEntryMachineMissing
                | other @ TerminalInterpretError::VerifiedCallTargetMissing(_)
                | other @ TerminalInterpretError::VerifiedBoundaryMachineMissing(_)
                | other @ TerminalInterpretError::VerifiedBlockMissing
                | other @ TerminalInterpretError::VerifiedOperationMalformed { .. }
                | other @ TerminalInterpretError::ScalarObligationViolated { .. }
                | other @ TerminalInterpretError::VerifiedOperationContractInvalid { .. }
                | other @ TerminalInterpretError::ExecutionSite { .. }
                | other @ TerminalInterpretError::StructuralReplacement { .. }
                | other @ TerminalInterpretError::VerifiedStructuralPlaceMissing(_)
                | other @ TerminalInterpretError::VerifiedValueMissing(_)
                | other @ TerminalInterpretError::EffectRejected { .. }
                | other @ TerminalInterpretError::BoundaryCrashNotPermitted { .. }
                | other @ TerminalInterpretError::Crash(_)
                | other @ TerminalInterpretError::Work(_)
                | other @ TerminalInterpretError::Storage(_)
                | other @ TerminalInterpretError::StorageAllocationFailed { .. } => other,
            })?;
        }
        if argument.path.is_empty()
            && self.live_claims.is_empty()
            && self.linear_homes.is_empty()
            && self.program.structural_type_is_claim_free(selected.id)
        {
            return Ok(Some(selected.multiplicity));
        }
        let roster = self.program.claim_roster();
        require_owned_value_claims(
            &self.structural_types(),
            roster.as_deref().map_err(|reason| *reason),
            self.live_claims.values(),
            root_type,
            argument,
            &|path, case| {
                self.structural_values
                    .get(&argument.place)
                    .is_some_and(|value| self.stored_case_at_value(value, path) == Some(case))
            },
        )?;
        Ok(Some(selected.multiplicity))
    }
}

pub(crate) fn whole_path_discard(
    place: PlaceId,
    structural_type: StructuralTypeId,
) -> StructuralAffineDiscard {
    StructuralAffineDiscard {
        place,
        path: Vec::new(),
        structural_type,
    }
}

pub(crate) fn has_live_loan(
    references: &FlatOrderedMap<
        StructuralRuntimePlace,
        crate::storage::reference::ReferenceReferent,
    >,
    value: &TerminalStructuralValue,
) -> bool {
    references.values().any(|referent| {
        referent.view.opaque_identity == value.opaque_identity
            && terminal_semantics::structural_paths_may_overlap(&referent.view.path, &value.path)
    })
}

pub(crate) fn commit_cleanup_action(
    structural_types: &crate::embedding::program::ProgramDeclarations<
        '_,
        StructuralTypeDeclaration,
    >,
    structural_cases: &impl CaseSelections,
    current_machine: &TerminalMachine,
    current_body: crate::embedding::program::body_view::MachineBodyView<'_>,
    structural_values: &mut crate::storage::runtime_rows::DensePlaceRows<TerminalStructuralValue>,
    linear_homes: &mut crate::storage::runtime_rows::DensePlaceRows<TerminalStructuralValue>,
    scalar_arrays: &mut crate::storage::scalar_array::ScalarArrayBindings,
    reference_referents: &mut RuntimeRows<
        StructuralRuntimePlace,
        crate::storage::reference::ReferenceReferent,
    >,
    element_views: &mut RuntimeRows<
        StructuralRuntimePlace,
        crate::storage::element_views::ElementView,
    >,
    frontier: &mut crate::SortedIdSet<StructuralAffineDiscard>,
    live_claims: &mut crate::SortedIdMap<ClaimId, LiveClaim>,
    retired_homes: &mut Vec<(
        PlaceId,
        TerminalStructuralValue,
        Option<Box<crate::storage::reference::ReferenceReferent>>,
    )>,
    action: &TerminalAffineCleanupAction,
) -> Result<(), TerminalInterpretError> {
    match action {
        TerminalAffineCleanupAction::InvokeOwned(_) => {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "owned cleanup requires its ordinary call transaction",
            ));
        }
        TerminalAffineCleanupAction::DiscardRoot(place) => {
            if place_is_claimed(live_claims, *place) {
                return Err(TerminalInterpretError::AffineFrontierMismatch);
            }
            if reference::discard_structural_value(
                structural_values,
                reference_referents,
                element_views,
                retired_homes,
                *place,
                current_machine,
                current_body,
            )
            .is_none()
                || !remove_affine_root(frontier, *place)
            {
                return Err(TerminalInterpretError::AffineFrontierMismatch);
            }
            live_claims.retain(|_, claim| claim.place != Some(*place));
        }
        TerminalAffineCleanupAction::DiscardResidual(discard) => {
            let root = crate::engine::custody::verified_structural_place(
                structural_values,
                discard.place,
            )?;
            consume_affine_discard(
                structural_types,
                structural_values,
                structural_cases,
                frontier,
                live_claims.values(),
                discard,
            )?;
            let path = project_structural_value(structural_types, root, &discard.path)?.path;
            reference_referents.retain(|carrier, _| {
                carrier.opaque_identity != root.opaque_identity || !carrier.path.starts_with(&path)
            });
            element_views.retain(|carrier, _| {
                carrier.opaque_identity != root.opaque_identity || !carrier.path.starts_with(&path)
            });
        }
        TerminalAffineCleanupAction::RetireHome(place) => {
            if linear_homes.contains_key(place) && structural_values.contains_key(place) {
                return Err(malformed());
            }
            retire_cleanup_home(
                if linear_homes.contains_key(place) {
                    linear_homes
                } else {
                    structural_values
                },
                scalar_arrays,
                frontier,
                live_claims,
                *place,
            )?;
        }
    }
    Ok(())
}

pub(crate) fn retire_cleanup_home(
    values: &mut crate::storage::runtime_rows::DensePlaceRows<TerminalStructuralValue>,
    scalar_arrays: &mut crate::storage::scalar_array::ScalarArrayBindings,
    frontier: &mut crate::SortedIdSet<StructuralAffineDiscard>,
    claims: &crate::SortedIdMap<ClaimId, LiveClaim>,
    place: PlaceId,
) -> Result<(), TerminalInterpretError> {
    if place_is_claimed(claims, place) {
        return Err(TerminalInterpretError::AffineFrontierMismatch);
    }
    if retiring_structural_home(
        place,
        values.contains_key(&place),
        scalar_arrays.contains_key(&place),
    )? {
        values.remove(&place);
    } else {
        scalar_arrays.remove(&place);
    }
    remove_frontier_entries_for_place(frontier, place, |_| true);
    Ok(())
}

pub(crate) fn retiring_structural_home(
    place: PlaceId,
    structural: bool,
    packed: bool,
) -> Result<bool, TerminalInterpretError> {
    match (structural, packed) {
        (true, false) => Ok(true),
        (false, true) => Ok(false),
        (false, false) => Err(TerminalInterpretError::VerifiedStructuralPlaceMissing(
            place,
        )),
        (true, true) => Err(malformed()),
    }
}

/// Decomposition changes custody, never the allocation or its payload bytes.
/// The exact intrinsic claim or affine wrapper entry ends here. Each component
/// keeps its own claims and is consumed through the ordinary projection machinery.
pub(crate) fn decompose_owned_subject(
    types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
    values: &crate::storage::runtime_rows::DensePlaceRows<TerminalStructuralValue>,
    references: &FlatOrderedMap<
        StructuralRuntimePlace,
        crate::storage::reference::ReferenceReferent,
    >,
    cases: &impl CaseSelections,
    frontier: &mut crate::SortedIdSet<StructuralAffineDiscard>,
    claims: &mut crate::SortedIdMap<ClaimId, LiveClaim>,
    subject: &StructuralArgument,
    structural_type: StructuralTypeId,
) -> Result<(), TerminalInterpretError> {
    let invalid = || TerminalInterpretError::AffineFrontierMismatch;
    let root = verified_structural_place(values, subject.place)?;
    let selected = project_structural_value(types, root, &subject.path)?;
    if subject.access != StructuralAccess::Owned
        || selected.structural_type != structural_type
        || has_live_loan(references, &selected)
        || claims.values().any(|claim| {
            claim.place == Some(subject.place)
                && subject.path.starts_with(&claim.path)
                && claim.path != subject.path
        })
    {
        return Err(invalid());
    }
    let declaration = types.declaration(&structural_type)?;
    let mut exact = claims
        .iter()
        .filter(|(_, claim)| claim.place == Some(subject.place) && claim.path == subject.path);
    let intrinsic_claim = exact.next().map(|(identity, _)| *identity);
    if exact.next().is_some() || declaration.owns_linear_claim != intrinsic_claim.is_some() {
        return Err(invalid());
    }
    let expected = validate_complete_affine_frontier(
        types,
        values,
        cases,
        frontier,
        claims.values(),
        subject,
        structural_type,
    )?;
    let StructuralTypeShape::Record { fields, .. } = &declaration.shape else {
        return Err(malformed());
    };
    let mut components = Vec::new();
    for field in fields {
        if field.relevance.is_erased() {
            if matches!(
                field.field_type,
                terminal_psi::StructuralFieldType::Erased { .. }
            ) {
                continue;
            }
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "erased component decomposition needs its retained custody",
            ));
        }
        if let Some(structural_type) = cleanup_field_type(types, field)? {
            let mut path = subject.path.to_vec();
            path.push(StructuralPathSegment::Field(field.identity));
            let component = StructuralAffineDiscard {
                place: subject.place,
                path,
                structural_type,
            };
            components.push(component);
        }
    }
    if let Some(identity) = intrinsic_claim {
        claims.remove(&identity);
    }
    for entry in expected {
        frontier.remove(&entry);
    }
    frontier.extend(components);
    Ok(())
}

pub(crate) fn literal_fixed_array(
    types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
    structural_type: StructuralTypeId,
) -> Result<(StructuralTypeId, u64), TerminalInterpretError> {
    let StructuralTypeShape::FixedArray {
        element,
        length: terminal_psi::ArrayExtent::Literal(length),
    } = types.declaration(&structural_type)?.shape
    else {
        return Err(malformed());
    };
    Ok((element, length))
}

pub(crate) fn fixed_index_step(
    types: &crate::embedding::program::ProgramDeclarations<'_, StructuralTypeDeclaration>,
    structural_type: StructuralTypeId,
    segment: &StructuralPathSegment,
) -> Result<(StructuralTypeId, u64, u64), TerminalInterpretError> {
    let StructuralPathSegment::FixedIndex(index) = segment else {
        return Err(malformed());
    };
    let (element, length) = literal_fixed_array(types, structural_type)?;
    if *index >= length {
        return Err(malformed());
    }
    Ok((element, *index, length))
}

pub(crate) fn resolve_structural_path_type(
    structural_types: &crate::embedding::program::ProgramDeclarations<
        '_,
        StructuralTypeDeclaration,
    >,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Result<StructuralTypeId, TerminalInterpretError> {
    resolve_structural_path_type_with_leaf(
        structural_types,
        root,
        path,
        None,
        terminal_psi::StructuralFieldType::canonical_leaf_type,
    )
}

pub(crate) fn resolve_structural_path_shape<'types>(
    structural_types: &crate::embedding::program::ProgramDeclarations<
        'types,
        StructuralTypeDeclaration,
    >,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Result<std::borrow::Cow<'types, StructuralTypeShape>, TerminalInterpretError> {
    if let Some(carrier) = inline_structural_field(structural_types, root, path)
        .and_then(|field| field.field_type.byte_sequence_carrier())
    {
        return Ok(std::borrow::Cow::Owned(StructuralTypeShape::ByteSequence(
            carrier,
        )));
    }
    terminal_semantics::runtime_structural_path_tip(structural_types, root, path)
        .map(|declaration| std::borrow::Cow::Borrowed(&declaration.shape))
        .ok_or_else(
            || TerminalInterpretError::AffineProjectionNotRepresentable {
                context: format!("no structural shape for type {:?} at {:?}", root, path).into(),
            },
        )
}

pub(crate) fn resolve_structural_path_type_with_leaf(
    structural_types: &crate::embedding::program::ProgramDeclarations<
        '_,
        StructuralTypeDeclaration,
    >,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
    expected: Option<StructuralTypeId>,
    leaf_type: impl Fn(&terminal_psi::StructuralFieldType) -> Option<terminal_psi::StructuralFieldType>
    + Copy,
) -> Result<StructuralTypeId, TerminalInterpretError> {
    if let Some(field) = inline_structural_field(structural_types, root, path)
        && !matches!(
            field.field_type,
            terminal_psi::StructuralFieldType::Structural(_)
        )
    {
        return terminal_semantics::inline_field_presentation(
            structural_types.values(),
            field,
            expected,
            leaf_type(&field.field_type),
        )
        .ok_or_else(
            || TerminalInterpretError::AffineProjectionNotRepresentable {
                context: format!(
                    "inline field {:?} has no presentation {:?}",
                    field.field_type, expected
                )
                .into(),
            },
        );
    }
    terminal_semantics::runtime_structural_path_tip(structural_types, root, path)
        .map(|declaration| declaration.id)
        .ok_or_else(
            || TerminalInterpretError::AffineProjectionNotRepresentable {
                context: format!(
                    "no structural endpoint for type {:?} at {:?}, expected {:?}",
                    root, path, expected
                )
                .into(),
            },
        )
}

pub(crate) fn inline_structural_field<'a>(
    structural_types: &crate::embedding::program::ProgramDeclarations<
        'a,
        StructuralTypeDeclaration,
    >,
    root: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<&'a terminal_psi::StructuralFieldDeclaration> {
    terminal_semantics::runtime_structural_field(structural_types, root, path)
}

pub(crate) fn bind_entry_claims(
    entry_claims: &[EntryClaim],
    content_entry_claims: &[terminal_psi::ContentEntryClaim],
    parameters: &[StructuralParameterDeclaration],
    values: &crate::storage::runtime_rows::DensePlaceRows<TerminalStructuralValue>,
) -> Result<crate::SortedIdMap<ClaimId, LiveClaim>, TerminalInterpretError> {
    let mut claims = crate::SortedIdMap::new();
    for entry_claim in entry_claims {
        let parameter = parameters
            .iter()
            .find(|parameter| parameter.place == entry_claim.input)
            .ok_or(malformed())?;
        if parameter.multiplicity == StructuralMultiplicity::Unrestricted
            || !values.contains_key(&parameter.place)
            || claims
                .insert(
                    entry_claim.claim,
                    LiveClaim::at(
                        parameter.place,
                        entry_claim.path.to_vec(),
                        parameter.multiplicity,
                    ),
                )
                .is_some()
        {
            return Err(malformed());
        }
    }
    for entry_claim in content_entry_claims {
        let parameter = parameters
            .iter()
            .find(|parameter| parameter.place == entry_claim.input.root);
        claims.or_insert(
            entry_claim.claim,
            LiveClaim {
                place: parameter.map(|_| entry_claim.input.root),
                path: Vec::new(),
                multiplicity: parameter.map(|parameter| parameter.multiplicity),
            },
        );
    }
    Ok(claims)
}

pub(crate) fn verified_structural_place<'v, V: 'v>(
    values: &'v crate::storage::runtime_rows::DensePlaceRows<V>,
    place: PlaceId,
) -> Result<&'v V, TerminalInterpretError> {
    values
        .get(&place)
        .ok_or(TerminalInterpretError::VerifiedStructuralPlaceMissing(
            place,
        ))
}

pub(crate) fn resolve_single_structural_argument(
    structural_types: &crate::embedding::program::ProgramDeclarations<
        '_,
        StructuralTypeDeclaration,
    >,
    values: &crate::storage::runtime_rows::DensePlaceRows<TerminalStructuralValue>,
    argument: &StructuralArgument,
) -> Result<TerminalStructuralValue, TerminalInterpretError> {
    let value = verified_structural_place(values, argument.place)?;
    project_structural_value(structural_types, value, &argument.path)
}

pub(crate) fn project_structural_value(
    structural_types: &crate::embedding::program::ProgramDeclarations<
        '_,
        StructuralTypeDeclaration,
    >,
    root: &TerminalStructuralValue,
    path: &[StructuralPathSegment],
) -> Result<TerminalStructuralValue, TerminalInterpretError> {
    project_structural_value_with_leaf(
        structural_types,
        root,
        path,
        None,
        terminal_psi::StructuralFieldType::canonical_leaf_type,
    )
}

pub(crate) fn project_shared_structural_observation(
    structural_types: &crate::embedding::program::ProgramDeclarations<
        '_,
        StructuralTypeDeclaration,
    >,
    root: &TerminalStructuralValue,
    path: &[StructuralPathSegment],
) -> Result<TerminalStructuralValue, TerminalInterpretError> {
    project_structural_value_with_leaf(
        structural_types,
        root,
        path,
        None,
        terminal_psi::StructuralFieldType::shared_observation_type,
    )
}

pub(crate) fn project_structural_value_with_leaf(
    structural_types: &crate::embedding::program::ProgramDeclarations<
        '_,
        StructuralTypeDeclaration,
    >,
    root: &TerminalStructuralValue,
    path: &[StructuralPathSegment],
    expected: Option<StructuralTypeId>,
    leaf_type: impl Fn(&terminal_psi::StructuralFieldType) -> Option<terminal_psi::StructuralFieldType>
    + Copy,
) -> Result<TerminalStructuralValue, TerminalInterpretError> {
    let structural_type = resolve_structural_path_type_with_leaf(
        structural_types,
        root.structural_type,
        path,
        expected,
        leaf_type,
    )?;
    let (qualifications, projected_qualifications) =
        terminal_psi::StructuralPathQualification::select(
            &root.qualifications,
            &root.projected_qualifications,
            path,
        );
    let suffix = crate::boundary::values::structural_storage_path(path);
    let mut projected_path = Vec::with_capacity(root.path.len() + suffix.len());
    projected_path.extend_from_slice(&root.path);
    projected_path.extend_from_slice(suffix);
    Ok(TerminalStructuralValue {
        opaque_identity: root.opaque_identity,
        structural_type,
        qualifications,
        projected_qualifications,
        path: projected_path,
    })
}

pub(crate) fn direct_scalar_field_type(
    structural_types: &crate::embedding::program::ProgramDeclarations<
        '_,
        StructuralTypeDeclaration,
    >,
    structural_type: StructuralTypeId,
    field: StructuralFieldId,
) -> Option<ScalarType> {
    let declaration = structural_types.get(&structural_type)?;
    let fields = declaration.shape.direct_fields()?;
    fields.iter().find_map(|candidate| {
        (candidate.id == field && !candidate.relevance.is_erased())
            .then_some(&candidate.field_type)
            .and_then(terminal_psi::StructuralFieldType::scalar_type)
    })
}

pub(crate) fn transfer_claims(
    structural_types: &crate::embedding::program::ProgramDeclarations<
        '_,
        StructuralTypeDeclaration,
    >,
    structural_cases: &impl CaseSelections,
    caller_claims: &crate::SortedIdMap<ClaimId, LiveClaim>,
    caller_arguments: &[StructuralArgument],
    transfers: &[ClaimTransfer],
    callee_parameters: &[StructuralParameterDeclaration],
    callee_entry_claims: &[EntryClaim],
    callee_content_entry_claims: &[terminal_psi::ContentEntryClaim],
    callee_values: &crate::storage::runtime_rows::DensePlaceRows<TerminalStructuralValue>,
) -> Result<
    (
        crate::SortedIdMap<ClaimId, LiveClaim>,
        crate::SortedIdMap<ClaimId, LiveClaim>,
    ),
    TerminalInterpretError,
> {
    if caller_arguments.len() != callee_parameters.len() {
        return Err(TerminalInterpretError::ClaimTransferMismatch);
    }
    if caller_claims.is_empty()
        && transfers.is_empty()
        && callee_entry_claims.is_empty()
        && callee_content_entry_claims.is_empty()
    {
        return Ok((crate::SortedIdMap::new(), crate::SortedIdMap::new()));
    }
    if transfers.len() > 1 {
        // Avoid allocating a `SortedIdSet` for the common small-arity call case.
        if transfers.len() <= 16 {
            for (index, transfer) in transfers.iter().enumerate() {
                if transfers[..index]
                    .iter()
                    .any(|prior| prior.claim == transfer.claim)
                {
                    return Err(TerminalInterpretError::ClaimTransferMismatch);
                }
            }
        } else if transfers
            .iter()
            .map(|transfer| transfer.claim)
            .collect::<crate::SortedIdSet<_>>()
            .len()
            != transfers.len()
        {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }
    }

    let mut remaining = caller_claims.clone();
    let mut callee_claims = crate::SortedIdMap::new();

    if !callee_entry_claims.is_empty() || !transfers.is_empty() {
        // Group active callee entry claims per parameter via an intrusive linked list in a single
        // flat `Vec` (`expected_nodes`), avoiding per-parameter `Vec` allocations while preserving order.
        const EMPTY_EXPECTED_NODE: u32 = u32::MAX;
        let parameter_count = callee_parameters.len();
        let mut expected_counts = vec![0u32; parameter_count];
        let mut expected_head = vec![EMPTY_EXPECTED_NODE; parameter_count];
        let mut expected_tail = vec![EMPTY_EXPECTED_NODE; parameter_count];
        let mut expected_nodes: Vec<(&EntryClaim, u32)> =
            Vec::with_capacity(callee_entry_claims.len());
        for entry_claim in callee_entry_claims {
            let (index, parameter) = callee_parameters
                .iter()
                .enumerate()
                .find(|(_, parameter)| parameter.place == entry_claim.input)
                .ok_or(TerminalInterpretError::ClaimTransferMismatch)?;
            if parameter.multiplicity == StructuralMultiplicity::Unrestricted
                || !callee_values.contains_key(&parameter.place)
            {
                return Err(TerminalInterpretError::ClaimTransferMismatch);
            }
            if !crate::boundary::structural_inputs::case_membership::case_projection_is_active(
                structural_types,
                callee_values,
                structural_cases,
                entry_claim.input,
                &entry_claim.path,
            )? {
                continue;
            }
            let node_id = u32::try_from(expected_nodes.len())
                .map_err(|_| TerminalInterpretError::ClaimTransferMismatch)?;
            if node_id == EMPTY_EXPECTED_NODE {
                return Err(TerminalInterpretError::ClaimTransferMismatch);
            }
            expected_nodes.push((entry_claim, EMPTY_EXPECTED_NODE));
            let prev_tail = expected_tail[index];
            if prev_tail == EMPTY_EXPECTED_NODE {
                expected_head[index] = node_id;
            } else {
                expected_nodes[prev_tail as usize].1 = node_id;
            }
            expected_tail[index] = node_id;
            expected_counts[index] += 1;
        }

        let mut actual_counts = vec![0u32; parameter_count];
        let mut active_transfers: Vec<&ClaimTransfer> = Vec::with_capacity(transfers.len());
        for transfer in transfers {
            let arg_index = transfer.argument_index as usize;
            let parameter = callee_parameters
                .get(arg_index)
                .ok_or(TerminalInterpretError::ClaimTransferMismatch)?;
            if !callee_entry_claims
                .iter()
                .any(|entry| entry.input == parameter.place && entry.path == transfer.path)
            {
                return Err(TerminalInterpretError::ClaimTransferMismatch);
            }
            let active =
                crate::boundary::structural_inputs::case_membership::case_projection_is_active(
                    structural_types,
                    callee_values,
                    structural_cases,
                    parameter.place,
                    &transfer.path,
                )?;
            if !active {
                if caller_claims.contains_key(&transfer.claim) {
                    return Err(TerminalInterpretError::ClaimTransferMismatch);
                }
                continue;
            }
            if !caller_claims.contains_key(&transfer.claim) {
                return Err(TerminalInterpretError::ClaimTransferMismatch);
            }
            actual_counts[arg_index] += 1;
            active_transfers.push(transfer);
        }

        if expected_counts != actual_counts {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }

        let mut expected_matched = vec![false; expected_nodes.len()];
        for transfer in active_transfers {
            let argument_index = transfer.argument_index as usize;
            let caller_place = caller_arguments[argument_index].place;
            let argument_path = &caller_arguments[argument_index].path;
            let caller_claim = remaining
                .remove(&transfer.claim)
                .ok_or(TerminalInterpretError::ClaimTransferMismatch)?;
            if caller_claim.place != Some(caller_place) {
                return Err(TerminalInterpretError::ClaimTransferMismatch);
            }
            let suffix = caller_claim
                .path
                .strip_prefix(argument_path.as_slice())
                .ok_or(TerminalInterpretError::ClaimTransferMismatch)?;
            if suffix != transfer.path {
                return Err(TerminalInterpretError::ClaimTransferMismatch);
            }
            let mut cursor = expected_head[argument_index];
            let mut matched_entry: Option<&EntryClaim> = None;
            while cursor != EMPTY_EXPECTED_NODE {
                let slot = cursor as usize;
                let (entry_claim, next) = expected_nodes[slot];
                if !expected_matched[slot] && entry_claim.path == suffix {
                    expected_matched[slot] = true;
                    matched_entry = Some(entry_claim);
                    break;
                }
                cursor = next;
            }
            let entry_claim = matched_entry.ok_or(TerminalInterpretError::ClaimTransferMismatch)?;
            let parameter = callee_parameters
                .get(argument_index)
                .ok_or(TerminalInterpretError::ClaimTransferMismatch)?;
            if callee_claims
                .insert(
                    entry_claim.claim,
                    LiveClaim::at(
                        parameter.place,
                        entry_claim.path.to_vec(),
                        parameter.multiplicity,
                    ),
                )
                .is_some()
            {
                return Err(TerminalInterpretError::ClaimTransferMismatch);
            }
        }
    }
    for argument in caller_arguments
        .iter()
        .filter(|argument| argument.access == StructuralAccess::Owned)
    {
        if remaining.values().any(|claim| {
            claim.place == Some(argument.place)
                && (claim.path.starts_with(&argument.path)
                    || argument.path.starts_with(&claim.path))
        }) {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }
    }
    for entry_claim in callee_content_entry_claims {
        // Its structural transfer already selected the active case. An attached
        // projection cannot bring an inactive ordinary claim back to life.
        if contains_sorted_entry_claim(callee_entry_claims, entry_claim.claim) {
            continue;
        }
        callee_claims.or_insert(
            entry_claim.claim,
            LiveClaim {
                place: None,
                path: Vec::new(),
                multiplicity: None,
            },
        );
    }
    Ok((remaining, callee_claims))
}

fn contains_sorted_entry_claim(entries: &[EntryClaim], claim: ClaimId) -> bool {
    let Some(first) = entries.first() else {
        return false;
    };
    if claim < first.claim {
        return false;
    }
    if claim == first.claim {
        return true;
    }
    let last_index = entries.len() - 1;
    if last_index == 0 {
        return false;
    }
    let last = &entries[last_index];
    if claim > last.claim {
        return false;
    }
    if claim == last.claim {
        return true;
    }
    if last_index <= 1 {
        return false;
    }
    if let Ok(offset) = usize::try_from(claim.get() - first.claim.get())
        && let Some(candidate) = entries.get(offset)
        && candidate.claim == claim
    {
        return true;
    }
    entries[1..last_index]
        .binary_search_by_key(&claim, |entry| entry.claim)
        .is_ok()
}

pub(crate) fn rebind_structural_result_claims<'a>(
    caller_claims: &crate::SortedIdMap<ClaimId, LiveClaim>,
    held_at: impl Fn(ClaimId) -> Option<&'a LiveClaim>,
    source: PlaceId,
    result: &StructuralOperationResult,
    returned_claims: &[StructuralResultClaimBinding],
) -> Result<crate::SortedIdMap<ClaimId, LiveClaim>, TerminalInterpretError> {
    let mut unmatched = returned_claims
        .iter()
        .map(|binding| binding.claim)
        .collect::<crate::SortedIdSet<_>>();
    if unmatched.len() != returned_claims.len() || returned_claims.len() != result.claims.len() {
        return Err(TerminalInterpretError::ClaimTransferMismatch);
    }
    let mut rebound = caller_claims.clone();
    for binding in &result.claims {
        let expected_multiplicity =
            LiveClaim::path_multiplicity(&binding.path, result.multiplicity);
        let mut held = returned_claims.iter().filter(|returned| {
            returned.path == binding.path
                && held_at(returned.claim).is_some_and(|live| {
                    live.place == Some(source) && live.path.as_slice() == returned.path.as_ref()
                })
        });
        let Some(callee_claim) = held.next() else {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        };
        if held.next().is_some()
            || !unmatched.remove(&callee_claim.claim)
            || !held_at(callee_claim.claim)
                .is_some_and(|live| live.multiplicity == Some(expected_multiplicity))
            || rebound
                .insert(
                    binding.claim,
                    LiveClaim::at(result.place, binding.path.to_vec(), result.multiplicity),
                )
                .is_some()
        {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }
    }
    if !unmatched.is_empty() {
        return Err(TerminalInterpretError::ClaimTransferMismatch);
    }
    Ok(rebound)
}

pub(crate) fn validate_boundary_requirements<'value>(
    boundary: &BoundaryMachineDeclaration,
    argument: impl Fn(usize) -> Option<&'value TerminalStructuralValue>,
) -> Result<(), TerminalInterpretError> {
    for requirement in &boundary.requires {
        let argument = argument(requirement.argument_index as usize).ok_or(malformed())?;
        let supplied = if requirement.path.is_empty() {
            argument.qualifications.contains(&requirement.domain)
        } else {
            argument.projected_qualifications.iter().any(|row| {
                row.path.as_ref() == requirement.path.as_slice() && row.domain == requirement.domain
            })
        };
        if !supplied {
            return Err(TerminalInterpretError::BoundaryQualificationMissing {
                boundary: boundary.id,
                argument_index: requirement.argument_index,
                domain: requirement.domain,
            });
        }
    }
    Ok(())
}

pub(crate) fn complete_claims(
    caller_claims: &crate::SortedIdMap<ClaimId, LiveClaim>,
    caller_arguments: &[StructuralArgument],
    receipts: &[CompletionReceipt],
) -> Result<crate::SortedIdMap<ClaimId, LiveClaim>, TerminalInterpretError> {
    if caller_claims.is_empty()
        && receipts.is_empty()
        && u32::try_from(caller_arguments.len()).is_ok()
    {
        return Ok(crate::SortedIdMap::new());
    }
    let held = caller_claims
        .iter()
        .filter_map(|(&claim, live)| Some((claim, live.place?, live.path.as_slice())));
    // Activation can assemble receipts one argument at a time. The shared
    // transfer check compares them in claim order against the caller’s live places.
    let mut rows: Vec<_> = receipts
        .iter()
        .map(|receipt| {
            (
                receipt.claim,
                receipt.argument_index,
                receipt.path.as_slice(),
            )
        })
        .collect();
    if !rows.is_sorted_by_key(|row| row.0) {
        rows.sort_unstable_by_key(|row| row.0);
    }
    terminal_semantics::owned_structure::validate_claim_transfers(caller_arguments, held, rows)
        .map_err(|_| TerminalInterpretError::CompletionReceiptMismatch)?;
    let mut remaining = caller_claims.clone();
    for receipt in receipts {
        remaining.remove(&receipt.claim);
    }
    Ok(remaining)
}
