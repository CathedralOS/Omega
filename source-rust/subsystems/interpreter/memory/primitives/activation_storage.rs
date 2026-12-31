// Manages per-frame activation storage ledgers, backing-home grants, and the establish/split/merge/release lifecycle for activation claims.

use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{StructuralRuntimePlace, TerminalStructuralValue};
use crate::engine::execution::{OperationFlow, TerminalExecution};
use crate::extents::{ActivationClaimId, ActivationClaimRequest};
use crate::storage::byte_sequences::storage::ByteSequenceStorage;
use crate::storage::byte_sequences::{
    ByteSequenceView,
    binding::{ByteOwnerHome, ByteSequenceBinding},
};
use crate::storage::runtime_rows::RuntimeRows;
use access_vocabulary::extent_contracts::ActivationClaimSiteId;
use semantic_vocabulary::{MachineId, OperationId};
use terminal_psi::{Operation, OperationKind, StructuralPathSegment};
use terminal_semantics::resource_bounds::ActivationClaimBranch;

// Checks the endpoints first, then probes the dense offset `target - first`
// in O(1) before falling back to binary search when place IDs have gaps.
fn contains_sorted_place(
    places: &[semantic_vocabulary::PlaceId],
    target: semantic_vocabulary::PlaceId,
) -> bool {
    let Some(&first) = places.first() else {
        return false;
    };
    if target < first {
        return false;
    }
    if target == first {
        return true;
    }
    let last_index = places.len() - 1;
    if last_index == 0 {
        return false;
    }
    let last = places[last_index];
    if target > last {
        return false;
    }
    if target == last {
        return true;
    }
    if last_index <= 1 {
        return false;
    }
    if let Ok(offset) = usize::try_from(target.get() - first.get())
        && places.get(offset) == Some(&target)
    {
        return true;
    }
    places[1..last_index].binary_search(&target).is_ok()
}

pub(crate) mod ledger {
    use crate::boundary::errors::{TerminalInterpretError, malformed};
    use crate::extents::{ActivationClaimId, ActivationClaimLedger, ActivationClaimRequest};
    use build_model::accounting::{EvaluationInvocationAccount, EvaluationStorageLease};

    pub(crate) struct RuntimeActivationLedger {
        ledger: ActivationClaimLedger,
        lease: Option<EvaluationStorageLease>, // Tracks one storage cell per live claim in `ledger`.
        account: Option<EvaluationInvocationAccount>,
    }

    impl RuntimeActivationLedger {
        pub(crate) fn new(account: Option<&EvaluationInvocationAccount>) -> Self {
            Self {
                ledger: ActivationClaimLedger::new(),
                lease: None,
                account: account.cloned(),
            }
        }

        fn reserve_claim(&mut self) -> Result<(), TerminalInterpretError> {
            if let Some(lease) = &mut self.lease {
                lease.grow(1, 0).map_err(TerminalInterpretError::Storage)?;
            } else if let Some(account) = &self.account {
                self.lease = Some(
                    account
                        .reserve_storage(1, 0)
                        .map_err(TerminalInterpretError::Storage)?,
                );
            }
            Ok(())
        }

        fn retire_claims(&mut self) {
            if let Some(lease) = &mut self.lease {
                lease.truncate_cells(
                    u64::try_from(self.ledger.live_claims().count()).unwrap_or(u64::MAX),
                );
            }
        }

        pub(crate) fn is_empty(&self) -> bool {
            self.ledger.live_claims().next().is_none()
        }

        pub(crate) fn establish(
            &mut self,
            request: ActivationClaimRequest,
        ) -> Result<ActivationClaimId, TerminalInterpretError> {
            self.reserve_claim()?;
            let result = self.ledger.establish(request).map_err(|_| malformed());
            self.retire_claims();
            result
        }

        pub(crate) fn release(
            &mut self,
            identity: ActivationClaimId,
        ) -> Result<(), TerminalInterpretError> {
            self.ledger.release(identity).map_err(|_| malformed())?;
            self.retire_claims();
            Ok(())
        }

        pub(crate) fn split(
            &mut self,
            identity: ActivationClaimId,
            committed_at: u64,
            bound_at: u64,
        ) -> Result<Option<(ActivationClaimId, ActivationClaimId)>, TerminalInterpretError>
        {
            self.reserve_claim()?;
            let children = self
                .ledger
                .split_claim(identity, committed_at, bound_at)
                .ok();
            self.retire_claims();
            Ok(children)
        }

        pub(crate) fn merge(
            &mut self,
            lower: ActivationClaimId,
            upper: ActivationClaimId,
        ) -> Option<ActivationClaimId> {
            let parent = self.ledger.merge_claims(lower, upper).ok();
            self.retire_claims();
            parent
        }
    }
}
use ledger::RuntimeActivationLedger;

type Frame = (usize, MachineId);
pub(crate) struct RuntimeActivationStorage {
    ledgers: RuntimeRows<Frame, RuntimeActivationLedger>, // One claim ledger per `(call_depth, machine)` frame.
    grants: RuntimeRows<
        StructuralRuntimePlace, // Keyed by the backing byte-storage home, not the descriptor place.
        (
            Frame,
            ActivationClaimId,
            OperationId,
            semantic_vocabulary::StructuralTypeId,
        ),
    >,
    pub(crate) owners: RuntimeRows<StructuralRuntimePlace, TerminalStructuralValue>,
    pub(crate) claim_descriptors: RuntimeRows<StructuralRuntimePlace, ByteSequenceBinding>,
    split_children: RuntimeRows<StructuralRuntimePlace, (ActivationClaimId, ActivationClaimId)>, // Active `(lower, upper)` child claim IDs for a split backing home.
}

impl RuntimeActivationStorage {
    pub(crate) fn measure_result_custody<'storage>(
        &'storage self,
        root: &StructuralRuntimePlace,
        custody: &mut crate::boundary::result_custody::ResultCustody<'storage>,
    ) -> Result<(), TerminalInterpretError> {
        custody.rows(&self.grants, root)?;
        custody.rows(&self.owners, root)?;
        custody.rows(&self.claim_descriptors, root)?;
        custody.rows(&self.split_children, root)?;
        for (_, binding) in crate::storage::structural_storage::cells(&self.claim_descriptors, root)
        {
            custody.binding(binding)?;
        }
        Ok(())
    }

    pub(crate) fn has_ledgers(&self) -> bool {
        !self.ledgers.is_empty()
    }

    #[inline]
    pub(crate) fn new_local(account: Option<&crate::storage::runtime_rows::LocalAccount>) -> Self {
        Self {
            ledgers: RuntimeRows::new_local(account),
            grants: RuntimeRows::new_local(account),
            owners: RuntimeRows::new_local(account),
            claim_descriptors: RuntimeRows::new_local(account),
            split_children: RuntimeRows::new_local(account),
        }
    }
}

struct PreparedActivationDivision {
    cases: RuntimeRows<
        StructuralRuntimePlace,
        crate::boundary::structural_inputs::case_membership::StructuralCaseContents,
    >,
    values: crate::storage::runtime_rows::DensePlaceRows<TerminalStructuralValue>,
    descriptors: RuntimeRows<StructuralRuntimePlace, ByteSequenceBinding>,
}

fn activation_descriptor_binding(
    opaque_identity: u64,
    claim_type: semantic_vocabulary::StructuralTypeId,
    path: Vec<StructuralPathSegment>,
    home: StructuralRuntimePlace,
    capacity: u64,
    referent: TerminalStructuralValue,
) -> (StructuralRuntimePlace, ByteSequenceBinding) {
    let descriptor = TerminalStructuralValue {
        opaque_identity,
        structural_type: claim_type,
        qualifications: Vec::new(),
        projected_qualifications: Vec::new(),
        path,
    };
    (
        StructuralRuntimePlace::from(&descriptor),
        ByteSequenceBinding::MutableOwner {
            home: ByteOwnerHome::Storage(home),
            capacity,
            referent,
            descriptor_home: Some(descriptor),
        },
    )
}

impl TerminalExecution<'_> {
    pub(crate) fn unsigned_u64_scalar(
        &self,
        value: semantic_vocabulary::ValueId,
    ) -> Result<u64, TerminalInterpretError> {
        match self.scalar_value(value)? {
            crate::boundary::values::TerminalScalarValue::Integer {
                value: semantic_vocabulary::IntegerValue::Unsigned(value),
                ..
            } => u64::try_from(value).map_err(|_| malformed()),
            crate::boundary::values::TerminalScalarValue::UnsizedBoolean(_)
            | crate::boundary::values::TerminalScalarValue::BooleanBits(_, _)
            | crate::boundary::values::TerminalScalarValue::Integer { .. }
            | crate::boundary::values::TerminalScalarValue::WideInteger { .. }
            | crate::boundary::values::TerminalScalarValue::IeeeFloat(_)
            | crate::boundary::values::TerminalScalarValue::Callable { .. }
            | crate::boundary::values::TerminalScalarValue::HostAddress { .. }
            | crate::boundary::values::TerminalScalarValue::UndeterminedNaN(_) => Err(malformed()),
        }
    }

    fn resolve_activation_owner(
        &self,
        argument: &terminal_psi::StructuralArgument,
        stage: &'static str,
    ) -> Result<
        (
            TerminalStructuralValue,
            StructuralRuntimePlace,
            u64,
            TerminalStructuralValue,
        ),
        TerminalInterpretError,
    > {
        let selected = crate::engine::custody::resolve_single_structural_argument(
            &self.structural_types(),
            &self.structural_values,
            argument,
        )?;
        let binding = self
            .byte_descriptor_binding(argument, &selected)
            .map_err(|error| error.in_argument_preparation(stage))?;
        let ByteSequenceBinding::MutableOwner {
            home: ByteOwnerHome::Storage(home),
            capacity,
            referent,
            ..
        } = binding
        else {
            return Err(malformed());
        };
        Ok((selected, home, capacity, referent))
    }

    pub(crate) fn execute_establish_activation_claim(
        &mut self,
        operation: &Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let module = self.program.catalogs.as_ref().as_ref();
        let shape =
            terminal_semantics::activation_storage::activation_claim_shape(module, operation)
                .map_err(|_| malformed())?;
        let OperationKind::EstablishActivationClaim {
            bound,
            committed,
            backing_type,
            established_case,
            rejected_case,
        } = operation.kind
        else {
            return Err(malformed());
        };
        let result = operation.result.structural().ok_or(malformed())?;
        let committed = self.unsigned_u64_scalar(committed)?;
        let frame = (self.call_stack.current(), self.current_machine);
        if self
            .activation_storage
            .grants
            .values()
            .any(|(owner, _, site, _)| *owner == frame && *site == operation.id)
        {
            return Err(malformed());
        }
        let established = committed <= bound;
        let case = if established {
            established_case
        } else {
            rejected_case
        };
        let value = TerminalStructuralValue::minted(
            self.local_structural_identities.allocate()?,
            result.structural_type,
            Vec::new(),
        );
        let root = StructuralRuntimePlace::from(&value);
        self.structural_cases.insert(
            root,
            crate::boundary::structural_inputs::case_membership::StructuralCaseContents {
                structural_type: result.structural_type,
                case,
            },
        )?;
        if established {
            let site = ActivationClaimSiteId::from_normalized_identity(operation.id.get())
                .map_err(|_| malformed())?;
            if !self.activation_storage.ledgers.contains_key(&frame) {
                self.activation_storage
                    .ledgers
                    .insert(frame, RuntimeActivationLedger::new(self.account.as_ref()))?;
            }
            let identity = self
                .activation_storage
                .ledgers
                .get_mut(&frame)
                .ok_or(malformed())?
                .establish(ActivationClaimRequest {
                    site,
                    branch: ActivationClaimBranch::trunk(),
                    bound,
                    committed,
                    alignment: 1,
                })?;
            let owner = TerminalStructuralValue::minted(
                self.local_structural_identities.allocate()?,
                backing_type,
                Vec::new(),
            );
            let home = StructuralRuntimePlace::from(&owner);
            let bytes = ByteSequenceStorage::zeroed(
                usize::try_from(committed).map_err(|_| malformed())?,
                self.account.as_ref(),
            )?;
            self.structural_byte_storage.insert(
                home.clone(),
                crate::boundary::structural_inputs::byte_arrays::storage::StructuralByteArrayStorage::new(
                    backing_type,
                    ByteSequenceView::new(bytes),
                    self.account.as_ref(),
                ),
            )?;
            self.activation_storage
                .owners
                .insert(home.clone(), owner.clone())?;
            self.activation_storage.grants.insert(
                home.clone(),
                (frame, identity, operation.id, shape.claim_type),
            )?;
            let [binding] = result.claims.as_slice() else {
                return Err(malformed());
            };
            let Some(StructuralPathSegment::Field(_)) = binding.path.last() else {
                return Err(malformed());
            };
            let (place, descriptor_binding) = activation_descriptor_binding(
                value.opaque_identity,
                shape.claim_type,
                binding.path.to_vec(),
                home,
                bound,
                owner,
            );
            self.activation_storage
                .claim_descriptors
                .insert(place, descriptor_binding)?;
            crate::engine::custody::bind_result_claim(&mut self.live_claims, binding, result)?;
        }
        let mut frontier = self.live_affine_frontier.clone();
        self.stage_result_affine_frontier(result, &mut frontier, &|current| {
            (current.place == result.place && current.path.is_empty()).then_some(case)
        })?;
        self.live_affine_frontier = frontier;
        self.structural_values.insert(result.place, value)?;
        Ok(OperationFlow::Advance)
    }

    pub(crate) fn is_live_activation_descriptor(
        &self,
        binding: &ByteSequenceBinding,
        selected: &TerminalStructuralValue,
    ) -> bool {
        let ByteSequenceBinding::MutableOwner {
            home: ByteOwnerHome::Storage(home),
            descriptor_home: Some(descriptor),
            ..
        } = binding
        else {
            return false;
        };
        descriptor == selected
            && self
                .activation_storage
                .grants
                .get(home)
                .is_some_and(|(frame, _, _, claim_type)| {
                    *frame == (self.call_stack.current(), self.current_machine)
                        && *claim_type == selected.structural_type
                })
    }

    pub(crate) fn execute_release_activation_claim(
        &mut self,
        operation: &Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let OperationKind::ReleaseActivationClaim { ref source, claim } = operation.kind else {
            return Err(malformed());
        };
        let (selected, home, _, _) =
            self.resolve_activation_owner(source, "activation release descriptor")?;
        let (frame, identity, _, _) = *self.activation_storage.grants.require(&home)?;
        if frame != (self.call_stack.current(), self.current_machine)
            || crate::engine::custody::has_live_loan(self.reference_referents.as_map(), &selected)
        {
            return Err(malformed()
                .in_argument_preparation("activation release frame or live reference loan"));
        }
        let claims = crate::engine::custody::projected_ownership_claims(&self.live_claims, source)?;
        if claims.len() != 1 || claims[0].0 != claim || !claims[0].1.path.is_empty() {
            return Err(malformed().in_argument_preparation("activation release exact claim"));
        }
        let targets_backing = |binding: &ByteSequenceBinding| {
            matches!(binding,
                ByteSequenceBinding::MutableOwner { home: ByteOwnerHome::Storage(candidate), .. }
                    if candidate == &home)
        };
        let mut owned_places = self
            .live_affine_frontier
            .iter()
            .map(|entry| entry.place)
            .chain(self.live_claims.values().filter_map(|claim| claim.place))
            .collect::<Vec<_>>();
        if owned_places.len() > 1 && !owned_places.windows(2).all(|pair| pair[0] < pair[1]) {
            if !owned_places.is_sorted() {
                owned_places.sort_unstable();
            }
            owned_places.dedup();
        }
        let frame_has_loan =
            |bindings: &crate::storage::runtime_rows::DensePlaceRows<ByteSequenceBinding>,
             values: &crate::storage::runtime_rows::DensePlaceRows<TerminalStructuralValue>,
             honor_retired: bool|
             -> Result<bool, TerminalInterpretError> {
                for (place, binding) in bindings {
                    if !targets_backing(binding) {
                        continue;
                    }
                    let Some(current) = values.get(place) else {
                        continue;
                    };
                    if binding.descriptor_home() != Some(current) {
                        return Err(malformed().in_argument_preparation(
                            "activation release current descriptor mismatch",
                        ));
                    }
                    if honor_retired && !contains_sorted_place(&owned_places, *place) {
                        continue;
                    }
                    if current != &selected {
                        return Ok(true);
                    }
                }
                Ok(false)
            };
        // Scan owned activations, current and caller frames, and live structural
        // fields so we refuse release if any byte loan still aliases this backing.
        let mut retained_loan = self.owned_activations.holds_byte_loan(targets_backing)
            || frame_has_loan(&self.byte_sequence_values, &self.structural_values, true)?;
        for frame in self.call_stack.values() {
            retained_loan |=
                frame_has_loan(&frame.byte_sequence_values, &frame.structural_values, false)?;
        }
        for (field, binding) in &self.structural_byte_sequence_fields {
            if !targets_backing(binding) {
                continue;
            }
            let containing_owner = self.live_structural_values().any(|owner| {
                owner.opaque_identity == field.parent.opaque_identity
                    && field.parent.path.starts_with(&owner.path)
            });
            if !containing_owner {
                continue;
            }
            let parent_type = self.actual_storage_type_from_owner(&field.parent)?;
            let case = match field.namespace {
                crate::boundary::values::StructuralFieldNamespace::Member => None,
                crate::boundary::values::StructuralFieldNamespace::CasePayload => {
                    Some(self.require_case(&field.parent)?.case)
                }
            };
            let (fields, _) = self.active_field_declarations(parent_type, &field.parent, case)?;
            if !fields.iter().any(|row| row.id == field.field) {
                return Err(malformed()
                    .in_argument_preparation("activation release byte field declaration"));
            }
            retained_loan = true;
        }
        if retained_loan {
            return Err(
                malformed().in_argument_preparation("activation release retained byte loan")
            );
        }
        let mut frontier = self.live_affine_frontier.clone();
        self.consume_affine_call_argument(&mut frontier, source)?;
        let mut claims = self.live_claims.clone();
        claims.remove(&claim);
        self.activation_storage
            .ledgers
            .get_mut(&frame)
            .ok_or(malformed())?
            .release(identity)?;
        self.commit_constructor_operands(frontier, std::slice::from_ref(source), claims)?;
        self.activation_storage
            .claim_descriptors
            .retain(|_, binding| !targets_backing(binding));
        self.activation_storage.grants.remove(&home);
        self.activation_storage.owners.remove(&home);
        self.structural_byte_storage.remove(&home);
        Ok(OperationFlow::Advance)
    }

    pub(crate) fn complete_activation_storage(&mut self) -> Result<(), TerminalInterpretError> {
        let frame = (self.call_stack.current(), self.current_machine);
        if let Some(ledger) = self.activation_storage.ledgers.get(&frame)
            && !ledger.is_empty()
        {
            return Err(malformed());
        }
        self.activation_storage.ledgers.remove(&frame);
        Ok(())
    }

    pub(crate) fn execute_split_activation_claim(
        &mut self,
        operation: &Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let OperationKind::SplitActivationClaim {
            ref source,
            bound_at,
            committed_at,
            covered_case,
            rejected_case,
            ..
        } = operation.kind
        else {
            return Err(malformed());
        };
        let committed_at = self.unsigned_u64_scalar(committed_at)?;
        let (_, home, capacity, referent) =
            self.resolve_activation_owner(source, "activation split descriptor")?;
        let frame = (self.call_stack.current(), self.current_machine);
        let (grant_frame, identity, _, claim_type) =
            *self.activation_storage.grants.require(&home)?;
        if grant_frame != frame || !self.structural_byte_storage.contains_key(&home) {
            return Err(malformed());
        }
        let publication = self.prepare_activation_division(
            operation,
            rejected_case,
            &home,
            capacity,
            &referent,
            claim_type,
        )?;
        let mut children = RuntimeRows::new(self.account.as_ref());
        children.insert(home.clone(), (identity, identity))?;
        self.activation_storage
            .split_children
            .validate_append(&children)?;
        let covered = self
            .activation_storage
            .ledgers
            .get_mut(&frame)
            .ok_or(malformed())?
            .split(identity, committed_at, bound_at)?;
        if let Some((lower_id, upper_id)) = covered {
            *children.get_mut(&home).ok_or(malformed())? = (lower_id, upper_id);
            self.activation_storage
                .split_children
                .append(&mut children)?;
            let mut frontier = self.live_affine_frontier.clone();
            self.consume_affine_call_argument(&mut frontier, source)?;
            self.live_affine_frontier = frontier;
            self.live_claims
                .retain(|_, claim| claim.place != Some(source.place));
        }
        self.publish_activation_division(
            operation,
            if covered.is_some() {
                covered_case
            } else {
                rejected_case
            },
            publication,
        )
    }

    pub(crate) fn execute_merge_activation_claim(
        &mut self,
        operation: &Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let OperationKind::MergeActivationClaim {
            ref lower,
            ref upper,
            covered_case,
            rejected_case,
            ..
        } = operation.kind
        else {
            return Err(malformed());
        };
        let (lower_selected, lower_home, capacity, referent) =
            self.resolve_activation_owner(lower, "activation merge descriptor")?;
        let (upper_selected, upper_home, _, _) =
            self.resolve_activation_owner(upper, "activation merge descriptor")?;
        let frame = (self.call_stack.current(), self.current_machine);
        let (grant_frame, _, _, claim_type) =
            *self.activation_storage.grants.require(&lower_home)?;
        if grant_frame != frame || !self.structural_byte_storage.contains_key(&lower_home) {
            return Err(malformed());
        }
        let publication = self.prepare_activation_division(
            operation,
            rejected_case,
            &lower_home,
            capacity,
            &referent,
            claim_type,
        )?;
        if lower_home != upper_home || lower_selected == upper_selected {
            return self.publish_activation_division(operation, rejected_case, publication);
        }
        let merged = self
            .activation_storage
            .split_children
            .get(&lower_home)
            .copied()
            .and_then(|(lower_id, upper_id)| {
                self.activation_storage
                    .ledgers
                    .get_mut(&frame)
                    .and_then(|ledger| ledger.merge(lower_id, upper_id))
            });
        if let Some(merged) = merged {
            self.activation_storage.split_children.remove(&lower_home);
            if let Some(grant) = self.activation_storage.grants.get_mut(&lower_home) {
                grant.1 = merged;
            }
            let mut frontier = self.live_affine_frontier.clone();
            self.consume_affine_call_argument(&mut frontier, lower)?;
            self.consume_affine_call_argument(&mut frontier, upper)?;
            self.live_affine_frontier = frontier;
            self.live_claims.retain(|_, claim| {
                claim.place != Some(lower.place) && claim.place != Some(upper.place)
            });
            self.publish_activation_division(operation, covered_case, publication)
        } else {
            self.publish_activation_division(operation, rejected_case, publication)
        }
    }

    // Stage and lease-validate all result rows before mutating the ledger so a
    // storage-budget failure cannot leave the ledger split without descriptors.
    fn prepare_activation_division(
        &mut self,
        operation: &Operation,
        fallback_case: semantic_vocabulary::StructuralCaseId,
        home: &StructuralRuntimePlace,
        capacity: u64,
        referent: &TerminalStructuralValue,
        claim_type: semantic_vocabulary::StructuralTypeId,
    ) -> Result<PreparedActivationDivision, TerminalInterpretError> {
        let result = operation.result.structural().ok_or(malformed())?;
        let value = TerminalStructuralValue::minted(
            self.local_structural_identities.allocate()?,
            result.structural_type,
            Vec::new(),
        );
        let mut cases = RuntimeRows::new(self.account.as_ref());
        cases.insert(
            StructuralRuntimePlace::from(&value),
            crate::boundary::structural_inputs::case_membership::StructuralCaseContents {
                structural_type: result.structural_type,
                case: fallback_case,
            },
        )?;
        let mut descriptors = RuntimeRows::new(self.account.as_ref());
        for binding in &result.claims {
            let Some(StructuralPathSegment::Field(_)) = binding.path.last() else {
                continue;
            };
            let (place, descriptor_binding) = activation_descriptor_binding(
                value.opaque_identity,
                claim_type,
                binding.path.to_vec(),
                home.clone(),
                capacity,
                referent.clone(),
            );
            descriptors.insert(place, descriptor_binding)?;
        }
        let mut values =
            crate::storage::runtime_rows::DensePlaceRows::new_local(self.local_account.as_ref());
        values.insert(result.place, value)?;
        self.structural_cases.validate_append(&cases)?;
        self.structural_values.validate_append(&values)?;
        self.activation_storage
            .claim_descriptors
            .validate_append(&descriptors)?;
        Ok(PreparedActivationDivision {
            cases,
            values,
            descriptors,
        })
    }

    fn publish_activation_division(
        &mut self,
        operation: &Operation,
        case: semantic_vocabulary::StructuralCaseId,
        mut publication: PreparedActivationDivision,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let result = operation.result.structural().ok_or(malformed())?;
        let value = publication.values.get(&result.place).ok_or(malformed())?;
        let root = StructuralRuntimePlace::from(value);
        publication.cases.get_mut(&root).ok_or(malformed())?.case = case;
        let on_case = |binding: &terminal_psi::StructuralResultClaimBinding| {
            binding.path.iter().any(|segment| {
                matches!(segment, StructuralPathSegment::Case(selected) if *selected == case)
            })
        };
        publication.descriptors.retain(|descriptor, _| {
            result.claims.iter().any(|binding| {
                on_case(binding) && binding.path.as_ref() == descriptor.path.as_slice()
            })
        });
        for binding in &result.claims {
            if !matches!(binding.path.last(), Some(StructuralPathSegment::Field(_)))
                || !on_case(binding)
            {
                continue;
            }
            crate::engine::custody::bind_result_claim(&mut self.live_claims, binding, result)?;
        }
        let mut frontier = self.live_affine_frontier.clone();
        self.stage_result_affine_frontier(result, &mut frontier, &|current| {
            (current.place == result.place && current.path.is_empty()).then_some(case)
        })?;
        self.live_affine_frontier = frontier;
        self.activation_storage
            .claim_descriptors
            .append(&mut publication.descriptors)?;
        self.structural_cases.append(&mut publication.cases)?;
        self.structural_values.append(&mut publication.values)?;
        Ok(OperationFlow::Advance)
    }
}
