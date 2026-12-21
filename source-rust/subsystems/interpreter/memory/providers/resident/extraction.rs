// Extracts a live resident value out of provider storage back into guest structural ownership, verifying stable read coverage, decoding the value image, and freeing the resident slot.

use super::ProviderStorageBinding;
use crate::boundary::errors::{TerminalInterpretError, malformed};
use crate::boundary::values::StructuralRuntimePlace;
use crate::engine::execution::{TerminalExecution, operation_kind};
use crate::storage::record::storage::{ConstructorStorage, ConstructorValue};
use access_admission::ValidatedResourceProfile;
use access_vocabulary::StableCapability;
use terminal_psi::{
    BoundaryMachineDeclaration, Operation, OperationKind, StructuralAccess,
    StructuralAffineDiscard, StructuralPathQualification, StructuralPathSegment,
    TerminalAccessLifecyclePlan,
};
use terminal_semantics::{AccessResultContract, access_result_contract};

impl TerminalExecution<'_> {
    pub(crate) fn extract_access_resident(
        &mut self,
        operation: &Operation,
        boundary: &BoundaryMachineDeclaration,
        plan: &TerminalAccessLifecyclePlan,
    ) -> Result<(), TerminalInterpretError> {
        let (vacant, resident_domain) = plan
            .storage
            .owned_content()
            .map_err(TerminalInterpretError::ContentTransformationMismatch)?;
        operation_kind!(operation => BoundaryCall {
            arguments, structural_arguments, completion_receipts, ..
        });
        let [source, profile_argument] = structural_arguments.as_slice() else {
            return Err(malformed());
        };
        if !arguments.is_empty() || profile_argument.access != StructuralAccess::SharedBorrow {
            return Err(malformed());
        }
        let [parameter, _] = boundary.structural_parameters.as_slice() else {
            return Err(malformed());
        };
        let result = self.require_fresh_access_result(operation)?;
        let program = std::sync::Arc::clone(&self.program);
        let AccessResultContract::MoveOut {
            result: declaration,
            moved,
        } = access_result_contract(&program.catalogs, plan)
            .map_err(TerminalInterpretError::ContentTransformationMismatch)?
        else {
            return Err(malformed());
        };
        super::validate_access_result_contract(
            result,
            declaration,
            Some("extraction result differs from its boundary contract"),
        )?;
        let [extent_field, value_field] = moved.fields.as_slice() else {
            return Err(malformed());
        };
        let mut identity_cursor = self.local_structural_identities.cursor();
        let owner = self.stage_owned_value(
            source,
            plan.storage.owner_carrier(),
            parameter.multiplicity,
            &mut identity_cursor,
        )?;
        let backing_path = plan
            .storage
            .owner_storage_path(&program.catalogs.types.structural_types)
            .ok_or(malformed())?;
        let expected_owner_claim: &[StructuralPathSegment] = match plan.storage.owner {
            terminal_psi::TerminalAccessOwner::Extent => &[],
            terminal_psi::TerminalAccessOwner::Run { .. } => backing_path.as_slice(),
        };
        if owner.claim_paths.is_empty()
            || owner
                .claim_paths
                .iter()
                .any(|path| path != expected_owner_claim)
            || !owner.value.qualifications.contains(&resident_domain)
            || crate::engine::custody::has_live_loan(
                self.reference_referents.as_map(),
                &owner.value,
            )
        {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }
        let mut backing_source = source.clone();
        backing_source.path.extend(backing_path);
        let child = ConstructorValue::resolve(self, &backing_source)?;
        let ConstructorValue::Access(original_extent) = &child else {
            return Err(malformed());
        };
        if !original_extent
            .qualifications
            .contains(&plan.storage.granted)
            || original_extent.qualifications.contains(&vacant)
            || crate::engine::custody::has_live_loan(
                self.reference_referents.as_map(),
                original_extent,
            )
        {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }
        let observed = self.resolve_live_projection(
            profile_argument.place,
            &profile_argument.path,
            profile_argument.access,
        )?;
        let (observed_binding, observed_profile) =
            self.lifecycle_profile(plan, 0, original_extent, &observed)?;
        let home = StructuralRuntimePlace::from(original_extent);
        let binding = self
            .provider_storage
            .descriptors
            .get(&home)
            .copied()
            .ok_or(TerminalInterpretError::ContentTransformationMismatch(
                "extraction has no actual provider allocation",
            ))?;
        if binding.resident == arena::Handle::default()
            || binding != observed_binding
            || !self.is_live_provider_descriptor(&home, &binding)
        {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "extraction has no live resident custody",
            ));
        }
        self.provider_storage.require_complete_resident(binding)?;
        let (initialized, custody, compatibility) = self.live_resident_custody(binding.resident)?;
        if custody.value.structural_type != plan.schema {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "extraction changed the original resident policy or schema",
            ));
        }
        super::validate_resident_plan_matches(
            initialized,
            plan,
            "extraction changed the original resident policy or schema",
        )?;
        let (allocation, profile, base) =
            self.provider_storage.live_provider_allocation(&binding)?;
        if !self.provider_storage_geometry_matches(&home, &plan.storage, base, binding.length)? {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "extraction changed the original allocation geometry",
            ));
        }
        let required = compatibility.byte_length();
        if plan.placement.layout().size != Some(required) || required > binding.length {
            return Err(malformed());
        }
        let supplied = super::restrict_allocation_profile(
            allocation,
            profile,
            &binding,
            plan.boundary,
            "extraction extent loan",
        )?;
        if supplied.identity() != observed_profile.identity() {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "extraction profile differs from the original admitted allocation supply",
            ));
        }
        // Verify contiguous `StableCapability::Read | ReadWrite` regions cover
        // `[0, required)` in both the caller-supplied profile and the admitted
        // allocation profile before reading any bytes from the backing allocation.
        require_stable_read_coverage(&observed_profile, required)?;
        require_stable_read_coverage(&supplied, required)?;
        let start = usize::try_from(binding.offset).map_err(|_| malformed())?;
        let end = binding
            .offset
            .checked_add(required)
            .and_then(|end| usize::try_from(end).ok())
            .ok_or(malformed())?;
        let backing = allocation
            .bytes
            .read()
            .map_err(TerminalInterpretError::ResidentStorage)?;
        let image = backing.get(start..end).ok_or(malformed())?;
        let mut value = self.mint_staged(&mut identity_cursor, result.structural_type)?;
        let extent_path = vec![
            StructuralPathSegment::Case(moved.id),
            StructuralPathSegment::Field(extent_field.identity),
        ];
        let value_path = vec![
            StructuralPathSegment::Case(moved.id),
            StructuralPathSegment::Field(value_field.identity),
        ];
        let extent_home = StructuralRuntimePlace {
            opaque_identity: value.opaque_identity,
            path: extent_path.clone(),
        };
        let value_home = StructuralRuntimePlace {
            opaque_identity: value.opaque_identity,
            path: value_path.clone(),
        };
        let decoded = super::value_image::restore(self, plan, image, &value_home)?;
        drop(backing);
        let mut storage = ConstructorStorage::new(self.account.as_ref());
        storage.stage_case(
            StructuralRuntimePlace::from(&value),
            result.structural_type,
            moved.id,
        )?;
        storage.stage(self, &backing_source, &child, &extent_home, true)?;
        storage.take_provider_descriptor(&extent_home, binding)?;
        storage.stage_resident_image(self, custody, &value_home, decoded)?;
        let mut qualifications = original_extent.qualifications.clone();
        qualifications.retain(|domain| *domain != resident_domain);
        qualifications.push(vacant);
        if !qualifications.is_sorted() {
            qualifications.sort();
        }
        StructuralPathQualification::append_under(
            &qualifications,
            &original_extent.projected_qualifications,
            &extent_path,
            &mut value.projected_qualifications,
        );
        StructuralPathQualification::append_under(
            &custody.value.qualifications,
            &custody.value.projected_qualifications,
            &value_path,
            &mut value.projected_qualifications,
        );
        storage.validate_projected_memberships(self, &value, &result.projected_qualifications)?;
        let selected = |region: &StructuralAffineDiscard| {
            storage.case_at_projection(self, &value, &region.path)
        };
        let mut expected_claims = crate::SortedIdSet::from_iter([extent_path.clone()]);
        for path in custody.claim_paths.iter() {
            let mut destination = value_path.clone();
            destination.extend_from_slice(path);
            if !expected_claims.insert(destination) {
                return Err(TerminalInterpretError::ClaimTransferMismatch);
            }
        }
        let mut claims = crate::engine::custody::complete_claims(
            &self.live_claims,
            structural_arguments,
            completion_receipts,
        )?;
        self.bind_expected_access_claims(result, &mut expected_claims, &selected, |binding| {
            crate::engine::custody::bind_result_claim(&mut claims, binding, result)
        })?;
        let mut frontier = self.live_affine_frontier.clone();
        let mut consumed = Vec::new();
        if !self.stage_constructor_operand(source, &mut frontier, &mut consumed)? {
            return Err(TerminalInterpretError::ClaimTransferMismatch);
        }
        self.stage_result_affine_frontier(result, &mut frontier, &selected)?;
        let mut actual_affine = frontier
            .range(crate::engine::custody::frontier_place_start(result.place)..)
            .take_while(|region| region.place == result.place)
            .filter_map(|region| {
                region
                    .path
                    .strip_prefix(value_path.as_slice())
                    .map(|path| (path.to_vec(), region.structural_type))
            })
            .collect::<Vec<_>>();
        if !actual_affine.is_sorted() {
            actual_affine.sort();
        }
        actual_affine.dedup();
        let mut expected_affine = custody
            .affine_regions
            .iter()
            .map(|region| (region.path.clone(), region.structural_type))
            .collect::<Vec<_>>();
        if !expected_affine.is_sorted() {
            expected_affine.sort();
        }
        expected_affine.dedup();
        if actual_affine != expected_affine {
            return Err(TerminalInterpretError::AffineFrontierMismatch);
        }
        let retirement = self.prepare_constructor_operands(frontier, &consumed, claims)?;
        let storage = storage.into_detached()?;
        storage.install(self)?;
        self.structural_values.insert(result.place, value)?;
        self.provider_storage.descriptors.insert_vacant(
            extent_home,
            ProviderStorageBinding {
                resident: arena::Handle::default(),
                ..binding
            },
        )?;
        let _original = std::mem::take(self.provider_storage.residents.get_mut(binding.resident));
        self.provider_storage.residents.free(binding.resident);
        retirement.commit(self)?;
        self.local_structural_identities
            .commit_cursor(identity_cursor);
        Ok(())
    }
}

fn require_stable_read_coverage(
    profile: &ValidatedResourceProfile,
    required: u64,
) -> Result<(), TerminalInterpretError> {
    let mut covered = 0;
    for region in profile.regions() {
        if covered == required {
            break;
        }
        if region.offset != covered
            || !matches!(
                region.stable,
                StableCapability::Read | StableCapability::ReadWrite
            )
        {
            return Err(TerminalInterpretError::ContentTransformationMismatch(
                "whole resident extraction requires complete Stable read supply",
            ));
        }
        covered = region
            .offset
            .checked_add(region.length)
            .ok_or(malformed())?
            .min(required);
    }
    if covered != required {
        return Err(TerminalInterpretError::ContentTransformationMismatch(
            "resident extraction image has incomplete read supply",
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::require_stable_read_coverage;
    use access_admission::validate_resource_profile;
    use access_vocabulary::{
        AtomicCapability, BoundaryReach, ExternalCapability, PeerWritability, ResourceProfile,
        ResourceRegion, StableCapability,
    };

    fn region(offset: u64, length: u64, stable: StableCapability) -> ResourceRegion {
        ResourceRegion {
            offset,
            length,
            peer: PeerWritability::Exclusive,
            stable,
            external: ExternalCapability::None,
            atomic: AtomicCapability::None,
            reach: BoundaryReach::default(),
        }
    }

    fn profile(
        length: u64,
        regions: Vec<ResourceRegion>,
    ) -> access_admission::ValidatedResourceProfile {
        validate_resource_profile(ResourceProfile { regions }, length).unwrap()
    }

    #[test]
    fn stable_read_coverage_accepts_contiguous_reads_and_rejects_gaps_or_write_only() {
        let contiguous = profile(
            16,
            vec![
                region(0, 8, StableCapability::Read),
                region(8, 8, StableCapability::ReadWrite),
            ],
        );
        assert!(require_stable_read_coverage(&contiguous, 0).is_ok());
        assert!(require_stable_read_coverage(&contiguous, 12).is_ok());
        assert!(require_stable_read_coverage(&contiguous, 16).is_ok());
        assert!(require_stable_read_coverage(&contiguous, 17).is_err());

        let write_only_tail = profile(
            16,
            vec![
                region(0, 8, StableCapability::ReadWrite),
                region(8, 8, StableCapability::Write),
            ],
        );
        assert!(require_stable_read_coverage(&write_only_tail, 8).is_ok());
        assert!(require_stable_read_coverage(&write_only_tail, 9).is_err());

        let gapped = profile(
            16,
            vec![
                region(0, 4, StableCapability::Read),
                region(8, 8, StableCapability::Read),
            ],
        );
        assert!(require_stable_read_coverage(&gapped, 4).is_ok());
        assert!(require_stable_read_coverage(&gapped, 8).is_err());
    }
}
