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
use semantic_vocabulary::IntegerValue;
use terminal_psi::{
    BoundaryMachineDeclaration, Operation, OperationKind, StructuralAccess,
    StructuralAffineDiscard, StructuralMultiplicity, StructuralOperationResult,
    StructuralPathSegment, StructuralResultClaimBinding, StructuralTypeShape,
    TerminalAccessLifecyclePlan, TerminalAccessOwner,
};
use terminal_semantics::{AccessResultContract, access_result_contract};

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
            structural_arguments, completion_receipts, ..
        });
        let [extent, original, _profile] = structural_arguments.as_slice() else {
            return Err(malformed());
        };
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
        if retained_extent.claim_paths.as_slice() != [Vec::<StructuralPathSegment>::new()]
            || !retained_extent
                .value
                .qualifications
                .contains(&plan.storage.granted)
            || !retained_extent.value.qualifications.contains(&vacant)
            || retained_extent
                .value
                .qualifications
                .contains(&resident_domain)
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
                storage.stage_scalar_endpoint(
                    &PrimitiveStorageEndpoint::ScalarField(StructuralScalarRuntimeField::member(
                        destination,
                        count.id,
                    )),
                    TerminalScalarValue::Integer {
                        scalar_type: count
                            .field_type
                            .scalar_type()
                            .and_then(|scalar| scalar.as_integer())
                            .ok_or(malformed())?,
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
        storage.install(self)?;
        self.structural_values.insert(result.place, value)?;
        let lease = self
            .account
            .as_ref()
            .map(|account| account.reserve_storage(1, 0))
            .transpose()
            .map_err(TerminalInterpretError::Storage)?;
        let descriptor = self
            .provider_storage
            .descriptors
            .insert_vacant(backing_destination, prepared.binding)?;
        let start = usize::try_from(prepared.binding.offset).map_err(|_| malformed())?;
        let end = start
            .checked_add(prepared.image.bytes().len())
            .ok_or(malformed())?;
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
        let bytes = backing.get_mut(start..end).ok_or(malformed())?;

        bytes.copy_from_slice(prepared.image.bytes());
        drop(backing);
        let resident = self
            .provider_storage
            .residents
            .insert(ResidentStorageSlot::Live {
                window: prepared.binding,
                initialized_by: plan.boundary,
                cells: vec![custody],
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
            structural_arguments, completion_receipts, ..
        });
        let [extent, original, ..] = structural_arguments.as_slice() else {
            return Err(malformed());
        };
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
                _ => return Err(malformed()),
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
        let mut transported: Vec<(Vec<StructuralPathSegment>, semantic_vocabulary::ClaimId)> =
            Vec::new();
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
                if let Some((last_path, _)) = transported.last() {
                    let last_index = transported.len() - 1;
                    match path.cmp(last_path) {
                        std::cmp::Ordering::Greater => transported.push((path, *identity)),
                        std::cmp::Ordering::Equal => {
                            return Err(TerminalInterpretError::ClaimTransferMismatch);
                        }
                        std::cmp::Ordering::Less => {
                            let insert_at = if last_index == 0 {
                                0
                            } else {
                                match path.cmp(&transported[0].0) {
                                    std::cmp::Ordering::Less => 0,
                                    std::cmp::Ordering::Equal => {
                                        return Err(TerminalInterpretError::ClaimTransferMismatch);
                                    }
                                    std::cmp::Ordering::Greater => {
                                        if last_index <= 1 {
                                            1
                                        } else {
                                            match transported[1..last_index].binary_search_by(
                                                |(existing, _)| existing.cmp(&path),
                                            ) {
                                                Ok(_) => {
                                                    return Err(
                                                        TerminalInterpretError::ClaimTransferMismatch,
                                                    );
                                                }
                                                Err(offset) => offset + 1,
                                            }
                                        }
                                    }
                                }
                            };
                            transported.insert(insert_at, (path, *identity));
                        }
                    }
                } else {
                    transported.push((path, *identity));
                }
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
        let mut received = Vec::new();
        for binding in &result.claims {
            if !self.constructor_claim_is_active(result, &binding.path, &selected)? {
                continue;
            }
            let pos = {
                let first = transported
                    .first()
                    .ok_or(TerminalInterpretError::ClaimTransferMismatch)?;
                match first.0.cmp(&binding.path) {
                    std::cmp::Ordering::Equal => 0,
                    std::cmp::Ordering::Greater => {
                        return Err(TerminalInterpretError::ClaimTransferMismatch);
                    }
                    std::cmp::Ordering::Less => {
                        let last_index = transported.len() - 1;
                        if last_index == 0 {
                            return Err(TerminalInterpretError::ClaimTransferMismatch);
                        }
                        match transported[last_index].0.cmp(&binding.path) {
                            std::cmp::Ordering::Equal => last_index,
                            std::cmp::Ordering::Less => {
                                return Err(TerminalInterpretError::ClaimTransferMismatch);
                            }
                            std::cmp::Ordering::Greater => {
                                if last_index <= 1 {
                                    return Err(TerminalInterpretError::ClaimTransferMismatch);
                                }
                                1 + transported[1..last_index]
                                    .binary_search_by(|(existing, _)| existing.cmp(&binding.path))
                                    .map_err(|_| TerminalInterpretError::ClaimTransferMismatch)?
                            }
                        }
                    }
                }
            };
            let original_identity = transported.remove(pos).1;
            if let Some(&last_identity) = received.last() {
                let last_index = received.len() - 1;
                match original_identity.cmp(&last_identity) {
                    std::cmp::Ordering::Greater => received.push(original_identity),
                    std::cmp::Ordering::Equal => {
                        return Err(TerminalInterpretError::ClaimTransferMismatch);
                    }
                    std::cmp::Ordering::Less => {
                        let insert_at = if last_index == 0 {
                            0
                        } else {
                            match original_identity.cmp(&received[0]) {
                                std::cmp::Ordering::Less => 0,
                                std::cmp::Ordering::Equal => {
                                    return Err(TerminalInterpretError::ClaimTransferMismatch);
                                }
                                std::cmp::Ordering::Greater => {
                                    if last_index <= 1 {
                                        1
                                    } else {
                                        match received[1..last_index]
                                            .binary_search(&original_identity)
                                        {
                                            Ok(_) => {
                                                return Err(
                                                    TerminalInterpretError::ClaimTransferMismatch,
                                                );
                                            }
                                            Err(offset) => offset + 1,
                                        }
                                    }
                                }
                            }
                        };
                        received.insert(insert_at, original_identity);
                    }
                }
            } else {
                received.push(original_identity);
            }
            bind_result_claim(&mut claims, binding, result)?;
        }
        if !transported.is_empty() || received.len() != completion_receipts.len() {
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
