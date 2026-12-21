// Commits provider-storage initialization into a live resident slot and handles rejection transfers that return ownership of both extent and value inputs.

use super::initialization::{InitializationRejection, PreparedProviderImage};
use super::{ProviderStorageSlot, ResidentStorageSlot};
use crate::SortedIdSet;
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::{
    StructuralRuntimePlace, StructuralScalarRuntimeField, TerminalScalarValue,
};
use crate::engine::custody::{bind_result_claim, projected_ownership_claims};
use crate::engine::execution::{TerminalExecution, operation_kind};
use crate::storage::primitive_storage::PrimitiveStorageEndpoint;
use crate::storage::record::storage::{ConstructorStorage, ConstructorValue};
use semantic_vocabulary::{ClaimId, IntegerSign, IntegerValue};
use std::hash::BuildHasher;
use terminal_psi::{
    BoundaryMachineDeclaration, Operation, OperationKind, StructuralAccess,
    StructuralAffineDiscard, StructuralMultiplicity, StructuralOperationResult,
    StructuralPathSegment, StructuralResultClaimBinding, StructuralTypeShape,
    TerminalAccessLifecyclePlan, TerminalAccessOwner,
};
use terminal_semantics::{AccessResultContract, access_result_contract};

const TRANSPORTED_CLAIM_INLINE_LIMIT: usize = 16;
const EMPTY_SLOT: u32 = u32::MAX;

#[derive(Default)]
struct TransportedClaimTable {
    entries: Vec<(u64, Vec<StructuralPathSegment>, Option<ClaimId>)>, // `(hash, path, unconsumed_claim)`.
    slots: Option<Box<[u32]>>, // `None` for <= `TRANSPORTED_CLAIM_INLINE_LIMIT` entries (linear scan); power-of-two open-addressed index table above that.
    remaining: usize,          // Count of `Some` claims still unconsumed; keeps `is_empty()` O(1).
}

impl TransportedClaimTable {
    fn find_index_with_hash(
        &self,
        key_hash: u64,
        segments: &[StructuralPathSegment],
    ) -> Option<usize> {
        let Some(slots) = self.slots.as_deref() else {
            return self.entries.iter().position(|(entry_hash, existing, _)| {
                *entry_hash == key_hash && existing.as_slice() == segments
            });
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (key_hash as usize) & slot_mask;
        loop {
            let raw_index = slots[slot_position];
            if raw_index == EMPTY_SLOT {
                return None;
            }
            let entry_index = raw_index as usize;
            let (entry_hash, existing, _) = &self.entries[entry_index];
            if *entry_hash == key_hash && existing.as_slice() == segments {
                return Some(entry_index);
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn insert_unique(
        &mut self,
        segments: Vec<StructuralPathSegment>,
        claim: ClaimId,
    ) -> Result<(), TerminalInterpretError> {
        let key_hash = arena::BuildIndexHasher.hash_one(segments.as_slice());
        if self.find_index_with_hash(key_hash, &segments).is_some() {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }
        let entry_index = self.entries.len();
        self.entries.push((key_hash, segments, Some(claim)));
        self.remaining += 1;
        if self.slots.is_some() {
            if self.entries.len() * 2 > self.slots.as_ref().map_or(0, |slots| slots.len()) {
                self.rehash();
            } else {
                self.place_slot(entry_index);
            }
        } else if self.entries.len() > TRANSPORTED_CLAIM_INLINE_LIMIT {
            self.rehash();
        }
        Ok(())
    }

    fn take(&mut self, segments: &[StructuralPathSegment]) -> Option<ClaimId> {
        let key_hash = arena::BuildIndexHasher.hash_one(segments);
        let entry_index = self.find_index_with_hash(key_hash, segments)?;
        let claim = self.entries[entry_index].2.take()?;
        self.remaining -= 1;
        Some(claim)
    }

    fn is_empty(&self) -> bool {
        self.remaining == 0
    }

    fn rehash(&mut self) {
        let slot_count = (self.entries.len() * 2).next_power_of_two().max(32);
        let mut slots = vec![EMPTY_SLOT; slot_count].into_boxed_slice();
        let slot_mask = slot_count - 1;
        for (entry_index, (entry_hash, _, _)) in self.entries.iter().enumerate() {
            let slot_value =
                u32::try_from(entry_index).expect("transported claim table exceeds u32");
            let mut slot_position = (*entry_hash as usize) & slot_mask;
            while slots[slot_position] != EMPTY_SLOT {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = slot_value;
        }
        self.slots = Some(slots);
    }

    fn place_slot(&mut self, entry_index: usize) {
        let key_hash = self.entries[entry_index].0;
        let slot_value = u32::try_from(entry_index).expect("transported claim table exceeds u32");
        let Some(slots) = self.slots.as_deref_mut() else {
            return;
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (key_hash as usize) & slot_mask;
        while slots[slot_position] != EMPTY_SLOT {
            slot_position = (slot_position + 1) & slot_mask;
        }
        slots[slot_position] = slot_value;
    }
}

impl TerminalExecution<'_> {
    pub(crate) fn complete_access_initialization(
        &mut self,
        operation: &Operation,
        boundary: &BoundaryMachineDeclaration,
        plan: &TerminalAccessLifecyclePlan,
        prepared: PreparedProviderImage,
    ) -> Result<(), TerminalInterpretError> {
        let (vacant, resident_domain) = plan
            .storage
            .owned_content()
            .map_err(TerminalInterpretError::ContentTransformationMismatch)?;
        operation_kind!(operation => BoundaryCall {
            arguments, structural_arguments, completion_receipts, ..
        });
        let [extent, original, _profile] = structural_arguments.as_slice() else {
            return Err(malformed());
        };
        if !arguments.is_empty() {
            return Err(malformed());
        }
        let result = self.require_fresh_access_result(operation)?;
        if prepared.binding.resident != arena::Handle::default() {
            return Err(malformed());
        }
        let program = std::sync::Arc::clone(&self.program);
        let AccessResultContract::Initialize {
            result: declaration,
            ready,
            ..
        } = access_result_contract(&program.catalogs, plan)
            .map_err(TerminalInterpretError::ContentTransformationMismatch)?
        else {
            return Err(malformed());
        };
        super::validate_access_result_contract(
            result,
            declaration,
            Some("placement initialization result differs from its boundary contract"),
        )?;
        let [field] = ready.fields.as_slice() else {
            return Err(malformed());
        };
        let [extent_parameter, value_parameter, _] = boundary.structural_parameters.as_slice()
        else {
            return Err(malformed());
        };
        let mut identity_cursor = self.local_structural_identities.cursor();
        let mut retained_extent = self.stage_owned_value(
            extent,
            plan.storage.carrier,
            extent_parameter.multiplicity,
            &mut identity_cursor,
        )?;
        let custody = self.stage_owned_value(
            original,
            plan.schema,
            value_parameter.multiplicity,
            &mut identity_cursor,
        )?;
        if retained_extent.claim_paths.len() != 1
            || retained_extent.claim_paths.get(0) != Some(&[][..])
            || !retained_extent
                .value
                .qualifications
                .contains(&plan.storage.granted)
            || !retained_extent.value.qualifications.contains(&vacant)
            || retained_extent
                .value
                .qualifications
                .contains(&resident_domain)
            || crate::engine::custody::has_live_loan(
                self.reference_referents.as_map(),
                &retained_extent.value,
            )
            || crate::engine::custody::has_live_loan(
                self.reference_referents.as_map(),
                &custody.value,
            )
        {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }
        let expected_receipts = retained_extent.claim_paths.len() + custody.claim_paths.len();
        if completion_receipts.len() != expected_receipts {
            return Err(TerminalInterpretError::CompletionReceiptMismatch);
        }
        let mut claims = crate::engine::custody::complete_claims(
            &self.live_claims,
            structural_arguments,
            completion_receipts,
        )?;
        let mut frontier = self.live_affine_frontier.clone();
        let mut consumed = Vec::new();
        for (source, parameter) in [extent, original]
            .into_iter()
            .zip([extent_parameter, value_parameter])
        {
            let transfers = self.stage_constructor_operand(source, &mut frontier, &mut consumed)?;
            if parameter.multiplicity != StructuralMultiplicity::Unrestricted && !transfers {
                return Err(TerminalInterpretError::ClaimTransferMismatch);
            }
        }
        let mut value = self.mint_staged(&mut identity_cursor, result.structural_type)?;
        let destination_path = vec![
            StructuralPathSegment::Case(ready.id),
            StructuralPathSegment::Field(field.identity),
        ];
        let destination = StructuralRuntimePlace {
            opaque_identity: value.opaque_identity,
            path: destination_path.clone(),
        };
        let mut backing_destination = destination.clone();
        backing_destination.path.extend(
            plan.storage
                .owner_storage_path(&program.catalogs.types.structural_types)
                .ok_or(malformed())?,
        );
        let mut storage = ConstructorStorage::new(self.account.as_ref());
        storage.stage_case(
            StructuralRuntimePlace::from(&value),
            result.structural_type,
            ready.id,
        )?;
        let child = ConstructorValue::resolve(self, extent)?;
        storage.stage(self, extent, &child, &backing_destination, true)?;
        storage.take_provider_descriptor(&backing_destination, prepared.binding)?;
        retained_extent
            .value
            .qualifications
            .retain(|domain| *domain != vacant);
        match plan.storage.owner {
            TerminalAccessOwner::Extent => {
                retained_extent.value.qualifications.push(resident_domain)
            }
            TerminalAccessOwner::Run {
                carrier,
                count,
                singleton,
                ..
            } => {
                let StructuralTypeShape::Record { fields, .. } =
                    &terminal_psi::find_structural_type(
                        &program.catalogs.types.structural_types,
                        carrier,
                    )
                    .ok_or(malformed())?
                    .shape
                else {
                    return Err(malformed());
                };
                let count = fields
                    .iter()
                    .find(|field| field.id == count)
                    .ok_or(malformed())?;
                let count_scalar = count
                    .field_type
                    .scalar_type()
                    .and_then(|scalar| scalar.as_integer())
                    .ok_or(malformed())?;
                if count_scalar.sign() != IntegerSign::Unsigned || count_scalar.bits() == Some(0) {
                    return Err(malformed());
                }
                storage.stage_scalar_endpoint(
                    &PrimitiveStorageEndpoint::ScalarField(StructuralScalarRuntimeField::member(
                        destination,
                        count.id,
                    )),
                    TerminalScalarValue::Integer {
                        scalar_type: count_scalar,
                        value: IntegerValue::Unsigned(1),
                    },
                )?;
                terminal_psi::StructuralPathQualification::append_under(
                    &[resident_domain, singleton.ok_or(malformed())?],
                    &[],
                    &destination_path,
                    &mut value.projected_qualifications,
                );
            }
        }
        if !retained_extent.value.qualifications.is_sorted() {
            retained_extent.value.qualifications.sort();
        }
        terminal_psi::StructuralPathQualification::append_under(
            &retained_extent.value.qualifications,
            &retained_extent.value.projected_qualifications,
            &backing_destination.path,
            &mut value.projected_qualifications,
        );
        storage.validate_projected_memberships(self, &value, &result.projected_qualifications)?;
        let selected = |region: &StructuralAffineDiscard| {
            storage.case_at_projection(self, &value, &region.path)
        };
        let mut expected = match plan.storage.owner {
            TerminalAccessOwner::Extent => crate::SortedIdSet::from_iter([destination_path]),
            TerminalAccessOwner::Run { .. } => {
                crate::SortedIdSet::from_iter([backing_destination.path.clone()])
            }
        };
        self.bind_expected_access_claims(result, &mut expected, &selected, |binding| {
            crate::engine::custody::bind_result_claim(&mut claims, binding, result)
        })?;
        self.stage_result_affine_frontier(result, &mut frontier, &selected)?;
        let retirement = self.prepare_constructor_operands(frontier, &consumed, claims)?;
        let storage = storage.into_detached()?;
        let start = usize::try_from(prepared.binding.offset).map_err(|_| malformed())?;
        let end = start
            .checked_add(prepared.image.bytes().len())
            .ok_or(malformed())?;
        {
            let ProviderStorageSlot::Live { allocation, .. } = self
                .provider_storage
                .allocations
                .get(prepared.binding.allocation)
            else {
                return Err(malformed());
            };
            let backing = allocation
                .bytes
                .read()
                .map_err(TerminalInterpretError::ResidentStorage)?;
            if backing.get(start..end).is_none() {
                return Err(malformed());
            }
        }
        let lease = self
            .account
            .as_ref()
            .map(|account| account.reserve_storage(1, 0))
            .transpose()
            .map_err(TerminalInterpretError::Storage)?;
        storage.install(self)?;
        self.structural_values.insert(result.place, value)?;
        let descriptor = self
            .provider_storage
            .descriptors
            .insert_vacant(backing_destination, prepared.binding)?;
        let ProviderStorageSlot::Live { allocation, .. } = self
            .provider_storage
            .allocations
            .get_mut(prepared.binding.allocation)
        else {
            return Err(malformed());
        };
        let mut backing = allocation
            .bytes
            .write()
            .map_err(TerminalInterpretError::ResidentStorage)?;
        // Only copy the image bytes and allocate the resident slot after all
        // claim, frontier, lease, and descriptor checks have succeeded.
        let bytes = backing.get_mut(start..end).ok_or(malformed())?;

        bytes.copy_from_slice(prepared.image.bytes());
        drop(backing);
        let resident = self
            .provider_storage
            .residents
            .insert(ResidentStorageSlot::Live {
                window: prepared.binding,
                initialized_by: plan.boundary,
                cells: super::windowed_sequence::ResidentCellSequence::from_single(custody),
                compatibility: prepared.compatibility,
                _lease: lease,
            });
        descriptor.resident = resident;
        retirement.commit(self)?;
        self.local_structural_identities
            .commit_cursor(identity_cursor);
        Ok(())
    }

    pub(crate) fn reject_access_transfer(
        &mut self,
        operation: &Operation,
        boundary: &BoundaryMachineDeclaration,
        plan: &TerminalAccessLifecyclePlan,
        rejection: InitializationRejection,
    ) -> Result<(), TerminalInterpretError> {
        operation_kind!(operation => BoundaryCall {
            arguments, structural_arguments, completion_receipts, ..
        });
        let [extent, original, ..] = structural_arguments.as_slice() else {
            return Err(malformed());
        };
        if !arguments.is_empty() {
            return Err(malformed());
        }
        let result = operation.result.structural().ok_or(malformed())?;
        if !self
            .loan_completions_for_operation(operation.id)?
            .is_empty()
        {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "owned storage transfer has no mutable borrowed input to restore",
            ));
        }
        if self.result_place_in_use(result.place) || !result.qualification_establishments.is_empty()
        {
            return Err(malformed());
        }
        let program = std::sync::Arc::clone(&self.program);
        let (declaration, rejected, returned, failures) =
            match access_result_contract(&program.catalogs, plan)
                .map_err(TerminalInterpretError::ContentTransformationMismatch)?
            {
                AccessResultContract::Initialize {
                    result,
                    rejected,
                    returned,
                    failures,
                    ..
                }
                | AccessResultContract::Relocate {
                    result,
                    rejected,
                    returned,
                    failures,
                    ..
                } => (result, rejected, returned, failures),
                AccessResultContract::View { .. } | AccessResultContract::MoveOut { .. } => {
                    return Err(malformed());
                }
            };
        super::validate_access_result_contract(
            result,
            declaration,
            Some("placement rejection result differs from its boundary contract"),
        )?;
        let [returned_field, reason_field] = rejected.fields.as_slice() else {
            return Err(malformed());
        };
        let mut identity_cursor = self.local_structural_identities.cursor();
        let mut value = self.mint_staged(&mut identity_cursor, result.structural_type)?;
        let root = StructuralRuntimePlace::from(&value);
        let mut storage = ConstructorStorage::new(self.account.as_ref());
        storage.stage_case(root, result.structural_type, rejected.id)?;
        let mut frontier = self.live_affine_frontier.clone();
        let mut consumed = Vec::new();
        let mut transported = TransportedClaimTable::default();
        for (position, (source, field)) in [extent, original].into_iter().zip(returned).enumerate()
        {
            let parameter = boundary
                .structural_parameters
                .get(position)
                .ok_or(malformed())?;
            if source.access != StructuralAccess::Owned
                || parameter.access != StructuralAccess::Owned
            {
                return Err(malformed());
            }
            let child = ConstructorValue::resolve(self, source)?;
            if child.structural_type() != parameter.structural_type {
                return Err(malformed());
            }
            if let ConstructorValue::Access(placed) = &child
                && crate::engine::custody::has_live_loan(self.reference_referents.as_map(), placed)
            {
                return Err(TerminalInterpretError::ContentTransformationMismatch(
                    "placement rejection cannot transfer a borrowed input",
                ));
            }
            let destination_path = vec![
                StructuralPathSegment::Case(rejected.id),
                StructuralPathSegment::Field(returned_field.identity),
                StructuralPathSegment::Field(field.identity),
            ];
            let destination = StructuralRuntimePlace {
                opaque_identity: value.opaque_identity,
                path: destination_path.clone(),
            };
            let transfers = self.stage_constructor_operand(source, &mut frontier, &mut consumed)?;
            if parameter.multiplicity != StructuralMultiplicity::Unrestricted && !transfers {
                return Err(TerminalInterpretError::ClaimTransferMismatch);
            }
            storage.stage(self, source, &child, &destination, transfers)?;
            child.append_memberships(&destination_path, &mut value.projected_qualifications);

            let source_claims = projected_ownership_claims(&self.live_claims, source)?;
            for (identity, claim) in &source_claims {
                let mut path = destination_path.clone();
                path.extend_from_slice(&claim.path);
                transported.insert_unique(path, *identity)?;
            }
            let (whole, projected) = child.memberships();
            let expected = StructuralOperationResult {
                place: source.place,
                structural_type: parameter.structural_type,
                multiplicity: parameter.multiplicity,
                qualifications: whole.to_vec(),
                projected_qualifications: projected.to_vec(),
                additional_input_qualifications: Vec::new(),
                qualification_establishments: Vec::new(),
                claims: source_claims
                    .iter()
                    .map(|(claim, held)| StructuralResultClaimBinding {
                        claim: *claim,
                        path: held.path.clone(),
                    })
                    .collect(),
            };
            let selected = |region: &StructuralAffineDiscard| {
                let mut path = destination_path.clone();
                path.extend_from_slice(&region.path);
                storage.case_at_projection(self, &value, &path)
            };
            let mut expected_frontier = SortedIdSet::new();
            self.stage_result_affine_frontier(&expected, &mut expected_frontier, &selected)?;
            self.validate_transferred_affine_complement(
                source,
                &expected,
                &expected_frontier,
                &selected,
            )?;
        }
        super::initialization::stage_rejection_failure(
            &mut storage,
            rejection,
            failures,
            reason_field,
            value.opaque_identity,
            rejected.id,
        )?;
        if value.projected_qualifications.len() > 1
            && !value
                .projected_qualifications
                .windows(2)
                .all(|pair| pair[0] < pair[1])
        {
            if !value.projected_qualifications.is_sorted() {
                value.projected_qualifications.sort();
            }
            value.projected_qualifications.dedup();
        }
        storage.validate_projected_memberships(self, &value, &result.projected_qualifications)?;
        let selected = |region: &StructuralAffineDiscard| {
            storage.case_at_projection(self, &value, &region.path)
        };
        let mut claims = crate::engine::custody::complete_claims(
            &self.live_claims,
            structural_arguments,
            completion_receipts,
        )?;
        let mut received: arena::IdSet<ClaimId> = arena::IdSet::new();
        let mut received_count = 0usize;
        for binding in &result.claims {
            if !self.constructor_claim_is_active(result, &binding.path, &selected)? {
                continue;
            }
            let original_identity = transported
                .take(&binding.path)
                .ok_or(TerminalInterpretError::ClaimTransferMismatch)?;
            if !received.insert(original_identity) {
                return Err(TerminalInterpretError::ClaimTransferMismatch);
            }
            received_count += 1;
            bind_result_claim(&mut claims, binding, result)?;
        }
        if !transported.is_empty() || received_count != completion_receipts.len() {
            return Err(TerminalInterpretError::CompletionReceiptMismatch);
        }
        self.stage_result_affine_frontier(result, &mut frontier, &selected)?;
        let retirement = self.prepare_constructor_operands(frontier, &consumed, claims)?;
        storage.publish(self)?;
        self.structural_values.insert(result.place, value)?;
        retirement.commit(self)?;
        self.local_structural_identities
            .commit_cursor(identity_cursor);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn transported_claim_table_rehashes_rejects_duplicates_and_drains() {
        let mut table = TransportedClaimTable::default();
        for step in (1u64..=36).rev() {
            let claim = ClaimId::new(step).unwrap();
            let segments = vec![StructuralPathSegment::FixedIndex(step)];
            table.insert_unique(segments.clone(), claim).unwrap();
            assert!(table.insert_unique(segments, claim).is_err());
        }
        assert!(table.slots.is_some());
        assert!(!table.is_empty());
        for step in 1u64..=36 {
            let segments = vec![StructuralPathSegment::FixedIndex(step)];
            assert_eq!(table.take(&segments), ClaimId::new(step));
            assert_eq!(table.take(&segments), None);
        }
        assert!(table.is_empty());
    }
}
