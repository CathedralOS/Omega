// Executes structural moves, decompositions, scalar and structural field stores, and subtree transplants while repairing enclosing memberships and custody.

use super::*;

fn validate_move_field_projections(
    required: &[StructuralPathQualification],
    available: &[StructuralPathQualification],
    mut is_active: impl FnMut(&[StructuralPathSegment]) -> Result<bool, TerminalInterpretError>,
) -> Result<(), TerminalInterpretError> {
    // Both sets describe the same value, so an exact match for an active
    // requirement is active too. Walk ordered rows together without copying paths.
    let mut remaining = available;
    let mut any_active = false;
    let mut ordered = false;
    let mut missing = false;
    for row in required {
        if !is_active(&row.path)? || missing {
            continue;
        }
        if !any_active {
            any_active = true;
            ordered = required.is_sorted() && available.is_sorted();
        }
        if ordered {
            while remaining.first().is_some_and(|candidate| candidate < row) {
                remaining = &remaining[1..];
            }
            missing = remaining.first() != Some(row);
        } else {
            missing = !available.contains(row);
        }
    }
    // Check available case metadata only for an active requirement. A bad
    // case must still be reported before a missing membership.
    if any_active {
        for row in available {
            is_active(&row.path)?;
        }
    }
    if missing {
        return Err(malformed());
    }
    Ok(())
}

fn repaired_field_owner(
    owner: &TerminalStructuralValue,
    relative: &[StructuralPathSegment],
    whole: &[StructuralDomainId],
    projected: &[StructuralPathQualification],
) -> Option<TerminalStructuralValue> {
    if !StructuralPathQualification::is_selection_restorable(
        &owner.qualifications,
        &owner.projected_qualifications,
        relative,
    ) {
        return None;
    }

    // Stage the new descriptor without cloning paths that the store replaces.
    let (qualifications, projected_qualifications) = if relative.is_empty() {
        (whole.to_vec(), projected.to_vec())
    } else {
        let retained = owner
            .projected_qualifications
            .iter()
            .filter(|row| !row.path.starts_with(relative));
        let mut rows = Vec::with_capacity(retained.clone().count() + whole.len() + projected.len());
        rows.extend(retained.cloned());
        StructuralPathQualification::append_under(whole, projected, relative, &mut rows);
        if !rows.is_sorted() {
            rows.sort_unstable();
        }
        rows.dedup();
        // A restorable descendant has no whole-owner memberships.
        (Vec::new(), rows)
    };
    Some(TerminalStructuralValue {
        opaque_identity: owner.opaque_identity,
        structural_type: owner.structural_type,
        path: owner.path.clone(),
        qualifications,
        projected_qualifications,
    })
}

impl TerminalExecution<'_> {
    pub(crate) fn execute_structural_scalar_field_store(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => StructuralScalarFieldStore {
            destination, ref path, field, value, ..
        });
        if !matches!(operation.result, terminal_psi::OperationResult::Unit) {
            return Err(malformed());
        }
        let (machine, body) = self
            .program
            .verified_machine_with_body(self.current_machine)?;
        let module = &self.program.catalogs;
        let preserves = |root, whole: &[_], projected: &[_]| {
            (whole.is_empty() && projected.is_empty()
                || terminal_semantics::scalar_field_store_preserves_domain_content(
                    self.structural_types(),
                    module.types.structural_domains.iter(),
                    &module.identities,
                    root,
                    whole,
                    projected,
                    path,
                    field,
                ))
                && (machine.content_entry_claims.is_empty()
                    || terminal_semantics::scalar_field_store_preserves_content(
                        self.structural_types(),
                        module.types.structural_domains.iter(),
                        &module.identities,
                        root,
                        destination,
                        machine.content_entry_claims.iter(),
                        path,
                        field,
                    ))
        };
        let access = body
            .structural_parameter(machine, destination)
            .filter(|parameter| {
                matches!(
                    parameter.access,
                    StructuralAccess::Owned
                        | StructuralAccess::MutableBorrow
                        | StructuralAccess::WriteOnlyBorrow
                ) && preserves(
                    parameter.structural_type,
                    &parameter.qualifications,
                    &parameter.projected_qualifications,
                )
            })
            .map(|parameter| parameter.access)
            .or_else(|| {
                let declaration = machine.structural_place(destination)?;
                let semantic_vocabulary::StructuralPlaceKind::OperationResult {
                    producer,
                    structural_type,
                } = declaration.kind
                else {
                    return None;
                };
                let producer_op = body.operation_by_id(producer)?;
                let result = producer_op.result.structural()?;
                (result.place == destination
                    && result.structural_type == structural_type
                    && self
                        .structural_values
                        .get(&destination)
                        .is_some_and(|value| {
                            value.structural_type == structural_type
                                && preserves(
                                    value.structural_type,
                                    &value.qualifications,
                                    &value.projected_qualifications,
                                )
                        })
                    && preserves(
                        result.structural_type,
                        &result.qualifications,
                        &result.projected_qualifications,
                    ))
                .then_some(StructuralAccess::Owned)
            })
            .ok_or(malformed())?;
        let source = self.scalar_value(value)?;
        let projection_access = match access {
            StructuralAccess::Owned => StructuralAccess::WriteOnlyBorrow,
            access @ StructuralAccess::SharedBorrow
            | access @ StructuralAccess::MutableBorrow
            | access @ StructuralAccess::WriteOnlyBorrow => access,
        };
        let case_namespace;
        let (carrier_path, namespace): (
            &[StructuralPathSegment],
            &[CanonicalStructuralPathSegment],
        ) = match path.split_last() {
            Some((StructuralPathSegment::Case(case), prefix)) => {
                case_namespace = [CanonicalStructuralPathSegment::Case(*case)];
                (prefix, &case_namespace)
            }
            _ => (path.as_slice(), &[]),
        };
        let projection =
            self.resolve_live_storage_projection(destination, carrier_path, projection_access)?;
        let (parent, view) = (projection.value, projection.view_tip);
        let declared_parent = match view {
            None => parent.structural_type,
            Some(AggregateViewTip::Aggregate { view, backing })
                if backing == parent.structural_type =>
            {
                view.structural_type
            }
            Some(_) => return Err(malformed()),
        };
        let types = self.structural_types();
        let member = observed_field_declaration(types, declared_parent, namespace, field)
            .ok_or(malformed())?;
        let sites = self.program.package_sites()?;
        let matches_field = if sites
            .stored_field_type(self.current_machine, operation.id)
            .is_some()
        {
            matches!((member.field_type.scalar_type(), &source),
                (Some(ScalarType::Callable(_)), TerminalScalarValue::Callable { contract, descriptor })
                    if (source.selected_machine(&module.execution.callables, *contract).is_some()
                        || self.is_registered_runtime_callable(*contract, *descriptor))
                        && sites.admits_descriptor(module, self.current_machine, operation.id, *contract))
        } else {
            member.field_type.scalar_type() == Some(source.scalar_type())
                || matches!(
                    (member.field_type.scalar_type(), source.scalar_type()),
                    (Some(ScalarType::Callable(dst)), ScalarType::Callable(src))
                        if module.execution.callables.structural_widens_from(dst, src)
                )
        };
        if member.relevance.is_erased()
            || !matches_field
            || !terminal_scalar_belongs_to_type(&source)
        {
            return Err(malformed());
        }
        if let Some(view) = view {
            let carrier =
                record_field_carrier(types, declared_parent, namespace).ok_or(malformed())?;
            let mut logical = carrier.path;
            logical.push(StructuralPathSegment::Field(member.identity));
            let (storage, scalar_type, _) = self.aggregate_view_primitive_access(
                &parent,
                view,
                &logical,
                projection.collection_home.as_ref().or_else(|| {
                    self.aggregate_argument_backings
                        .get(&destination)
                        .and_then(|backing| backing.collection_home.as_ref())
                }),
                true,
            )?;
            self.store_primitive_storage(destination, storage, scalar_type, source)?;
            return Ok(OperationFlow::Advance);
        }
        let cell = self.observed_field_cell_in(&parent, None, namespace, field)?;
        if let Some(region) = &projection.byte_region {
            let mut leaf_path = Vec::with_capacity(cell.parent.path.len() + 1);
            leaf_path.extend_from_slice(&cell.parent.path);
            leaf_path.push(StructuralPathSegment::Field(member.identity));
            let relative = leaf_path
                .strip_prefix(parent.path.as_slice())
                .ok_or(malformed())?;
            let (storage, scalar_type) =
                self.captured_byte_region_access(&parent, region, relative)?;
            self.store_primitive_storage(destination, storage, scalar_type, source)?;
            return Ok(OperationFlow::Advance);
        }
        if self.has_reference_byte_region_for(parent.opaque_identity) {
            let mut leaf_path = Vec::with_capacity(cell.parent.path.len() + 1);
            leaf_path.extend_from_slice(&cell.parent.path);
            leaf_path.push(StructuralPathSegment::Field(member.identity));
            if let Some((storage, scalar_type)) =
                self.reference_byte_region_access_at_path(&parent, &leaf_path)?
            {
                self.store_primitive_storage(destination, storage, scalar_type, source)?;
                return Ok(OperationFlow::Advance);
            }
        }
        self.require_guest_storage_mutation(&cell.parent)?;
        self.invalidate_stored_provenance(&cell.parent);
        self.materialize_zeroed_overlay(&cell)?;
        self.structural_scalar_fields.insert(cell, source)?;
        Ok(OperationFlow::Advance)
    }

    fn try_move_whole_structural_value_in_place(
        &mut self,
        operation: &terminal_psi::Operation,
        source: &StructuralArgument,
        parents: &[StructuralArgument],
        derivations: &[terminal_psi::ContentTransformationDerivation],
        retired: &[semantic_vocabulary::ClaimId],
        result: &terminal_psi::StructuralOperationResult,
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        if !source.path.is_empty()
            || !parents.is_empty()
            || self.scalar_array_values.contains_key(&source.place)
        {
            return Ok(None);
        }
        let Some(child) = self.structural_values.get(&source.place) else {
            return Ok(None);
        };
        if !child.path.is_empty() || child.structural_type != result.structural_type {
            return Ok(None);
        }
        let identity = child.opaque_identity;
        let types = self.structural_types();
        let declaration = types.get(&child.structural_type);
        if declaration.is_some_and(|row| {
            (row.owns_linear_claim && row.shape.is_borrowed_byte_view())
                || row.shape.is_borrowed_byte_carrier()
                || matches!(row.shape, StructuralTypeShape::ElementView { .. })
                || row.shape.is_bounded_owned_byte_sequence()
        }) {
            return Ok(None);
        }
        if crate::engine::custody::has_live_loan(self.reference_referents.as_map(), child) {
            return Ok(None);
        }
        if self
            .structural_values
            .iter()
            .any(|(place, value)| *place != source.place && value.opaque_identity == identity)
            || self
                .linear_homes
                .values()
                .any(|value| value.opaque_identity == identity)
            || self.call_stack.values().any(|frame| {
                frame
                    .structural_values
                    .values()
                    .any(|value| value.opaque_identity == identity)
                    || frame
                        .linear_homes
                        .values()
                        .any(|value| value.opaque_identity == identity)
            })
        {
            return Ok(None);
        }
        use crate::storage::structural_storage::{identity_cells, identity_has_cells};
        if identity_has_cells(&self.original_storage_roots, identity)
            || identity_has_cells(&self.provider_storage.completed_profiles, identity)
            || identity_has_cells(&self.provider_storage.descriptors, identity)
            || identity_has_cells(&self.activation_storage.claim_descriptors, identity)
            || identity_has_cells(&self.reference_referents, identity)
            || identity_has_cells(&self.structural_host_atoms, identity)
            || identity_has_cells(&self.component_lent_host_atoms, identity)
        {
            return Ok(None);
        }
        if !self.structural_byte_descriptors.is_empty()
            && !identity_cells(&self.structural_byte_descriptors, identity).all(
                |(home, binding)| {
                    use crate::storage::byte_sequences::binding::ByteSequenceBinding;
                    let recorded = match binding {
                        ByteSequenceBinding::Immutable(bytes) => bytes.descriptor_home(),
                        ByteSequenceBinding::Representation(_)
                        | ByteSequenceBinding::MutableArray { .. }
                        | ByteSequenceBinding::MutableField { .. }
                        | ByteSequenceBinding::MutableOwner { .. } => binding.descriptor_home(),
                    };
                    recorded.is_some_and(|recorded| {
                        recorded.opaque_identity == home.opaque_identity
                            && recorded.path == home.path
                    })
                },
            )
        {
            return Ok(None);
        }
        if !self.structural_element_view_fields.is_empty()
            && !identity_cells(&self.structural_element_view_fields, identity).all(
                |(home, view)| {
                    view.descriptor_home().is_some_and(|recorded| {
                        recorded.opaque_identity == home.opaque_identity
                            && recorded.path == home.path
                    })
                },
            )
        {
            return Ok(None);
        }

        let mut value = child.clone();
        let owned_claims =
            crate::engine::custody::projected_ownership_claims(&self.live_claims, source)?;
        let mut frontier = self.live_affine_frontier.clone();
        let mut consumed = Vec::new();
        let transfers_custody =
            self.stage_constructor_operand(source, &mut frontier, &mut consumed)?;
        if !transfers_custody {
            return Err(TerminalInterpretError::AffineFrontierMismatch);
        }
        let expected = terminal_psi::StructuralOperationResult {
            place: source.place,
            structural_type: result.structural_type,
            multiplicity: result.multiplicity,
            qualifications: (value.qualifications.clone()).into(),
            projected_qualifications: (value.projected_qualifications.clone()).into(),
            additional_input_qualifications: terminal_psi::ThinList::new(),
            qualification_establishments: terminal_psi::ThinList::new(),
            claims: owned_claims
                .into_iter()
                .map(
                    |(identity, claim)| terminal_psi::StructuralResultClaimBinding {
                        claim: identity,
                        path: claim.path.into(),
                    },
                )
                .collect(),
        };
        let membership = |region: &terminal_psi::StructuralAffineDiscard| {
            self.stored_case_at_value(&value, &region.path)
        };
        let mut check_frontier = crate::SortedIdSet::new();
        self.stage_result_affine_frontier(&expected, &mut check_frontier, &membership)?;
        self.validate_transferred_affine_complement(
            source,
            &expected,
            &check_frontier,
            &membership,
        )?;
        let sites = self.program.package_sites()?;
        if let Some(field) = sites.projected_field(self.current_machine, operation.id) {
            if !sites.field_memberships(
                &self.program.catalogs,
                self.current_machine,
                operation,
                field,
                &terminal_semantics::structural_qualifications::Memberships {
                    whole: value.qualifications.clone(),
                    projected: value.projected_qualifications.clone(),
                },
                &terminal_semantics::structural_qualifications::Memberships {
                    whole: result.qualifications.to_vec(),
                    projected: result.projected_qualifications.to_vec(),
                },
            ) {
                return Err(malformed());
            }
            value.qualifications = result.qualifications.to_vec();
            value.projected_qualifications = result.projected_qualifications.to_vec();
        }
        if matches!(operation.kind, OperationKind::TransformContent { .. }) {
            terminal_semantics::content_transformations::validate_memberships(
                &self.program.catalogs.types.structural_types,
                &self.program.catalogs.types.structural_domains,
                &self.program.catalogs.identities,
                result,
                derivations,
                &value.qualifications,
                &value.projected_qualifications,
            )
            .map_err(TerminalInterpretError::ContentTransformationMismatch)?;
            value.qualifications = result.qualifications.to_vec();
            value.projected_qualifications = result.projected_qualifications.to_vec();
        } else {
            if result
                .qualifications
                .iter()
                .any(|domain| !value.qualifications.contains(domain))
            {
                return Err(malformed());
            }
            for row in &result.projected_qualifications {
                let active = self.live_membership_is_active(&value, &row.path)?;
                if active && !value.projected_qualifications.contains(row) {
                    return Err(malformed());
                }
            }
        }
        let mut claims = self.stage_constructor_claims(
            crate::storage::record::ResultClaimOrigin::Transfer,
            result,
            &[(source, Vec::new())],
            &mut frontier,
            &|current| self.stored_case_at_value(&value, &current.path),
        )?;
        for identity in retired {
            if claims.remove(identity).is_none() {
                return Err(TerminalInterpretError::ClaimTransferMismatch);
            }
        }
        self.structural_values.remove(&source.place);
        self.live_affine_frontier = frontier;
        self.live_claims = claims;
        self.structural_values.insert(result.place, value)?;
        Ok(Some(OperationFlow::Advance))
    }

    pub(crate) fn execute_move_structural_value(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let (source, parents, derivations) = match &operation.kind {
            OperationKind::MoveStructuralValue { source } => (source, &[][..], &[][..]),
            OperationKind::TransformContent {
                source,
                parents,
                derivations,
            } => (source, parents.as_slice(), derivations.as_slice()),
            OperationKind::CpuSupports { .. }
            | OperationKind::ActivateTaskRegister { .. }
            | OperationKind::PackedIntegerUnary { .. }
            | OperationKind::PackedIntegerBinary { .. }
            | OperationKind::PackedIntegerTernary { .. }
            | OperationKind::PackedFloatUnary { .. }
            | OperationKind::PackedFloatBinary { .. }
            | OperationKind::PackedFloatTernary { .. }
            | OperationKind::ReadTaskRegister { .. }
            | OperationKind::ReloadSegmentDescriptors { .. }
            | OperationKind::ReadSegmentSelector { .. }
            | OperationKind::ReadScalarApplication { .. }
            | OperationKind::EstablishNativeCodeLayout { .. }
            | OperationKind::MachineAddress { .. }
            | OperationKind::BorrowAt { .. }
            | OperationKind::UpgradeMutability { .. }
            | OperationKind::StorageAddress { .. }
            | OperationKind::StorageAlignment { .. }
            | OperationKind::FixedArrayLength { .. }
            | OperationKind::GlobalDescriptorTable { .. }
            | OperationKind::FxState { .. }
            | OperationKind::EstablishAccessReference { .. }
            | OperationKind::EstablishReference { .. }
            | OperationKind::ReleaseReference { .. }
            | OperationKind::EstablishScalarArray { .. }
            | OperationKind::EstablishActivationClaim { .. }
            | OperationKind::ReleaseActivationClaim { .. }
            | OperationKind::SplitActivationClaim { .. }
            | OperationKind::MergeActivationClaim { .. }
            | OperationKind::EstablishStructuralArray { .. }
            | OperationKind::EstablishZeroedStructural { .. }
            | OperationKind::EstablishStructuralLocal { .. }
            | OperationKind::EstablishPrimitiveLocal { .. }
            | OperationKind::PrimitiveScalarRead { .. }
            | OperationKind::StructuralByteSequenceFieldLength { .. }
            | OperationKind::StructuralByteSequenceFieldByteStore { .. }
            | OperationKind::WriteOnlyPrimitiveStore { .. }
            | OperationKind::ByteSequenceStore { .. }
            | OperationKind::StructuralByteSequenceFieldStore { .. }
            | OperationKind::StructuralByteViewFieldStore { .. }
            | OperationKind::StructuralByteSequenceFieldRead { .. }
            | OperationKind::StructuralScalarFieldStore { .. }
            | OperationKind::MoveStructuralField { .. }
            | OperationKind::StoreStructuralField { .. }
            | OperationKind::EstablishScalarCase { .. }
            | OperationKind::EstablishStructuralCase { .. }
            | OperationKind::StructuralCaseMembership { .. }
            | OperationKind::DecomposeStructuralValue { .. }
            | OperationKind::StructuralLeafCopy { .. }
            | OperationKind::StructuralCaseLeafCopy { .. }
            | OperationKind::EstablishByteSequenceConcatenation { .. }
            | OperationKind::EstablishByteSequenceLiteral { .. }
            | OperationKind::ByteSequenceLength { .. }
            | OperationKind::ByteSequenceRead { .. }
            | OperationKind::ByteSequenceWrite { .. }
            | OperationKind::ByteSequenceSubslice { .. }
            | OperationKind::ByteSequencePredicate { .. }
            | OperationKind::ByteSequenceEqual { .. }
            | OperationKind::EstablishElementView { .. }
            | OperationKind::EstablishMutableElementView { .. }
            | OperationKind::ElementViewLength { .. }
            | OperationKind::ElementViewRead { .. }
            | OperationKind::ElementViewSubslice { .. }
            | OperationKind::ElementViewFixedArray { .. }
            | OperationKind::ElementViewWrite { .. }
            | OperationKind::EstablishTrivialAffineLocal { .. }
            | OperationKind::EstablishRecord { .. }
            | OperationKind::SelectMachine { .. }
            | OperationKind::CallMachine { .. }
            | OperationKind::Call { .. }
            | OperationKind::CallUnit { .. }
            | OperationKind::CallStructuralScalar { .. }
            | OperationKind::CallStructural { .. }
            | OperationKind::CallStructuralWithScalarArguments { .. }
            | OperationKind::BoundaryCall { .. }
            | OperationKind::PortWrite { .. }
            | OperationKind::RegisterAccess { .. }
            | OperationKind::IntegerConstant { .. }
            | OperationKind::BooleanConstant { .. }
            | OperationKind::IeeeFloatConstant { .. }
            | OperationKind::FloatResultPolicy { .. }
            | OperationKind::IeeeFloatCompare { .. }
            | OperationKind::ScalarRepresentationView { .. }
            | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
            | OperationKind::ScalarStructuralField { .. }
            | OperationKind::BooleanNot { .. }
            | OperationKind::BooleanEqual { .. }
            | OperationKind::IntegerEqual { .. }
            | OperationKind::IntegerLessThan { .. }
            | OperationKind::IntegerLessOrEqual { .. }
            | OperationKind::IntegerBitwiseNot { .. }
            | OperationKind::IntegerBitOp { .. }
            | OperationKind::IntegerWiden { .. }
            | OperationKind::IntegerExactCast { .. }
            | OperationKind::IntegerBitwiseAnd { .. }
            | OperationKind::IntegerBitwiseOr { .. }
            | OperationKind::IntegerBitwiseXor { .. }
            | OperationKind::WrappingIntegerShiftLeft { .. }
            | OperationKind::WrappingIntegerShiftRight { .. }
            | OperationKind::ExactIntegerShiftLeft { .. }
            | OperationKind::ExactIntegerShiftRight { .. }
            | OperationKind::ExactIntegerAdd { .. }
            | OperationKind::ExactIntegerSubtract { .. }
            | OperationKind::ExactIntegerMultiply { .. }
            | OperationKind::ExactIntegerDivide { .. }
            | OperationKind::ExactIntegerRemainder { .. }
            | OperationKind::WrappingIntegerDivide { .. }
            | OperationKind::WrappingIntegerRemainder { .. }
            | OperationKind::SaturatingIntegerDivide { .. }
            | OperationKind::SaturatingIntegerRemainder { .. }
            | OperationKind::WrappingIntegerAdd { .. }
            | OperationKind::SaturatingIntegerAdd { .. }
            | OperationKind::WrappingIntegerSubtract { .. }
            | OperationKind::SaturatingIntegerSubtract { .. }
            | OperationKind::WrappingIntegerMultiply { .. }
            | OperationKind::SaturatingIntegerMultiply { .. }
            | OperationKind::TrappingInteger { .. }
            | OperationKind::AtomicAccess { .. }
            | OperationKind::ScalarSelect { .. }
            | OperationKind::ScalarClassify { .. }
            | OperationKind::ScalarDeclassify { .. }
            | OperationKind::ReclassifyStorage { .. }
            | OperationKind::AtomicFence { .. } => return Err(malformed()),
        };
        let retired = self.content_parent_claims(parents, derivations)?;
        let result = operation.result.structural().ok_or(malformed())?;
        let (machine, body) = self
            .program
            .verified_machine_with_body(self.current_machine)?;
        let source_parameter = body.structural_parameter(machine, source.place);
        let whole_multiplicity = source_parameter
            .map(|parameter| parameter.multiplicity)
            .or_else(|| {
                body.producing_operation(machine, source.place)
                    .and_then(|(producer, _)| {
                        producer
                            .result
                            .structural()
                            .map(|result| result.multiplicity)
                    })
            });
        if source.access != StructuralAccess::Owned
            || self.result_place_in_use(result.place)
            || result.multiplicity == StructuralMultiplicity::Unrestricted
            || whole_multiplicity == Some(StructuralMultiplicity::Unrestricted)
            || (!source.path.is_empty()
                && result.multiplicity != StructuralMultiplicity::Linear
                && result.claims.iter().any(|claim| claim.path.is_empty()))
            || !result.qualification_establishments.is_empty()
            || source_parameter.is_some_and(|parameter| parameter.access != StructuralAccess::Owned)
            || (source.path.is_empty() && whole_multiplicity != Some(result.multiplicity))
        {
            return Err(malformed());
        }
        if let Some(flow) = self.try_move_whole_structural_value_in_place(
            operation,
            source,
            parents,
            derivations,
            &retired,
            result,
        )? {
            return Ok(flow);
        }
        let mut identity_cursor = self.local_structural_identities.cursor();
        let crate::storage::record::owned_value::StagedOwnedValue { mut value, storage } = self
            .stage_owned_value_for_move(
                source,
                result.structural_type,
                result.multiplicity,
                &mut identity_cursor,
                Some(operation),
            )?;
        let sites = self.program.package_sites()?;
        if let Some(field) = sites.projected_field(self.current_machine, operation.id) {
            if !sites.field_memberships(
                &self.program.catalogs,
                self.current_machine,
                operation,
                field,
                &terminal_semantics::structural_qualifications::Memberships {
                    whole: value.qualifications.clone(),
                    projected: value.projected_qualifications.clone(),
                },
                &terminal_semantics::structural_qualifications::Memberships {
                    whole: result.qualifications.to_vec(),
                    projected: result.projected_qualifications.to_vec(),
                },
            ) {
                return Err(malformed());
            }
            value.qualifications = result.qualifications.to_vec();
            value.projected_qualifications = result.projected_qualifications.to_vec();
        }
        if matches!(operation.kind, OperationKind::TransformContent { .. }) {
            terminal_semantics::content_transformations::validate_memberships(
                &self.program.catalogs.types.structural_types,
                &self.program.catalogs.types.structural_domains,
                &self.program.catalogs.identities,
                result,
                derivations,
                &value.qualifications,
                &value.projected_qualifications,
            )
            .map_err(TerminalInterpretError::ContentTransformationMismatch)?;
            value.qualifications = result.qualifications.to_vec();
            value.projected_qualifications = result.projected_qualifications.to_vec();
        } else {
            // A base-typed parameter can hold a more qualified value. An intact
            // move carries its memberships along with its storage and claims.
            if result
                .qualifications
                .iter()
                .any(|domain| !value.qualifications.contains(domain))
            {
                return Err(malformed());
            }
            storage.validate_projected_memberships(
                self,
                &value,
                &result.projected_qualifications,
            )?;
        }
        let mut frontier = self.live_affine_frontier.clone();
        let mut consumed = Vec::new();
        let transfers_custody =
            self.stage_constructor_operand(source, &mut frontier, &mut consumed)?;
        if !transfers_custody {
            return Err(TerminalInterpretError::AffineFrontierMismatch);
        }
        let mut claims = self.stage_constructor_claims(
            crate::storage::record::ResultClaimOrigin::Transfer,
            result,
            &[(source, Vec::new())],
            &mut frontier,
            &|current| storage.case_at_projection(self, &value, &current.path),
        )?;
        for parent in parents {
            if !self.stage_constructor_operand(parent, &mut frontier, &mut consumed)? {
                return Err(TerminalInterpretError::ClaimTransferMismatch);
            }
        }
        for identity in retired {
            if claims.remove(&identity).is_none() {
                return Err(TerminalInterpretError::ClaimTransferMismatch);
            }
        }
        let retirement = self.prepare_constructor_operands(frontier, &consumed, claims)?;
        let mut budget = self.reserve_cell_budget(1)?;
        storage.publish(self)?;
        self.structural_values
            .insert_funded(result.place, value, &mut budget)?;
        retirement.commit(self)?;
        self.local_structural_identities
            .commit_cursor(identity_cursor);
        Ok(OperationFlow::Advance)
    }

    pub(crate) fn execute_decompose_structural_value(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let OperationKind::DecomposeStructuralValue { subject } = &operation.kind else {
            return Err(malformed());
        };
        if operation.result != terminal_psi::OperationResult::Unit {
            return Err(malformed());
        }
        let structural_type = terminal_semantics::nominal_cleanup::decomposition(
            &self.program.catalogs,
            self.current_machine,
            subject,
        )
        .map_err(|_| malformed())?;
        self.require_owned_value_claims(subject)?;
        let root = self.structural_value(subject.place)?;
        self.validate_complete_owned_value_claims(
            subject.place,
            root.structural_type,
            &subject.path,
        )?;
        crate::engine::custody::decompose_owned_subject(
            &self.program.structural_types(),
            &self.structural_values,
            self.reference_referents.as_map(),
            &self.array_initialization.cases(&self.structural_cases),
            &mut self.live_affine_frontier,
            &mut self.live_claims,
            subject,
            structural_type,
        )?;
        Ok(OperationFlow::Advance)
    }

    pub(crate) fn execute_move_structural_field(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => MoveStructuralField { source, ref path, field });
        let result = operation.result.structural().ok_or(malformed())?;
        if self.structural_values.contains_key(&result.place) {
            return Err(malformed());
        }
        let storage = self.structural_value(source)?;
        let window = self.structural_window_hole(
            operation,
            source,
            storage,
            path,
            field,
            StructuralAccess::MutableBorrow,
        )?;
        if window.aggregate_view.is_some() {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "moving an aggregate storage interpretation",
            ));
        }
        let selected = window.backing;
        if selected.structural_type != result.structural_type {
            return Err(malformed());
        }
        if result
            .qualifications
            .iter()
            .any(|domain| !selected.qualifications.contains(domain))
        {
            return Err(malformed());
        }
        if !result.projected_qualifications.is_empty() {
            validate_move_field_projections(
                &result.projected_qualifications,
                &selected.projected_qualifications,
                |path| self.live_membership_is_active(&selected, path),
            )?;
        }
        let hole = StructuralRuntimePlace::from(&selected);
        let mut frontier = self.live_affine_frontier.clone();
        let claims = self.stage_window_move_custody(source, path, &hole, result, &mut frontier)?;
        let mut cursor = self.local_structural_identities.cursor();
        let moved = TerminalStructuralValue {
            opaque_identity: self
                .local_structural_identities
                .allocate_staged(&mut cursor)?,
            structural_type: result.structural_type,
            qualifications: selected.qualifications,
            projected_qualifications: selected.projected_qualifications,
            path: Vec::new(),
        };
        let mut moved_row = crate::storage::runtime_rows::DensePlaceRows::from_rows_local(
            self.local_account.as_ref(),
            [(result.place, moved.clone())],
        )?;
        self.structural_values.validate_append(&moved_row)?;
        self.transplant_subtree(&hole, &StructuralRuntimePlace::from(&moved), true)?;
        self.structural_values.append(&mut moved_row)?;
        self.local_structural_identities.commit_cursor(cursor);
        self.live_affine_frontier = frontier;
        self.live_claims = claims;
        Ok(OperationFlow::Advance)
    }

    pub(crate) fn execute_store_structural_field(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => StoreStructuralField {
            disposition, destination, ref path, field, ref value,
            ..
        });
        if !matches!(operation.result, terminal_psi::OperationResult::Unit)
            || value.access != StructuralAccess::Owned
            || !value.path.is_empty()
        {
            return Err(malformed());
        }
        let (machine, body) = self
            .program
            .verified_machine_with_body(self.current_machine)?;
        if !terminal_semantics::structural_store_value_admitted(
            machine,
            self.structural_types(),
            disposition,
            value.place,
        ) {
            return Err(malformed());
        }
        // The fresh partial home transfers all the members it has. Copy
        // permission becomes usable only after the destination is complete.
        let partial = body.direct_partial_initializer(self.current, self.next_operation, value);
        let copies_storage = partial.is_none()
            && body
                .structural_parameter(machine, value.place)
                .map(|parameter| parameter.multiplicity)
                .or_else(|| {
                    body.producing_operation(machine, value.place)
                        .and_then(|(operation, _)| {
                            operation
                                .result
                                .structural()
                                .map(|result| result.multiplicity)
                        })
                })
                .ok_or(malformed())?
                == StructuralMultiplicity::Unrestricted;
        // A fixed array borrowed from a slice can name only part of the
        // backing array. Its cells have storage, but the window itself has
        // no separate structural home. Use the view's checked indexed writes
        // for both these windows and arrays presented by byte storage.
        if path.is_empty()
            && field.is_none()
            && let Some(view) = self.element_view_values.get(&destination)
            && view
                .whole_structural_backing(&self.structural_types())?
                .is_none()
        {
            if !copies_storage
                || disposition != terminal_psi::StructuralStoreDisposition::ReplaceDiscardable
                || view.access() != StructuralAccess::MutableBorrow
            {
                return Err(malformed());
            }
            let view = view.clone();
            let types = self.structural_types();
            let value_type = self.live_structural_type(value.place)?;
            let target = self.structural_value(destination)?;
            if !view.matches_descriptor_home(target) || target.structural_type != value_type {
                return Err(malformed());
            }
            let Some(StructuralTypeShape::FixedArray { element, length }) =
                types.get(&value_type).map(|row| &row.shape)
            else {
                return Err(malformed());
            };
            let Some(StructuralTypeShape::PrimitiveScalar(scalar_type)) =
                types.get(element).map(|row| &row.shape)
            else {
                return Err(malformed());
            };
            let scalar_type = *scalar_type;
            if length
                .literal()
                .and_then(|length| usize::try_from(length).ok())
                != Some(view.len())
            {
                return Err(malformed());
            }
            for index in 0..view.len() {
                let scalar = self.read_primitive_place(
                    value.place,
                    &[StructuralPathSegment::FixedIndex(
                        u64::try_from(index).map_err(|_| malformed())?,
                    )],
                    scalar_type,
                )?;
                self.write_element_view_scalar(&view, index, &[], scalar)?;
            }
            return Ok(OperationFlow::Advance);
        }
        if (!path.is_empty() || field.is_some())
            && let Some(view) = self.element_view_values.get(&destination)
            && view.is_representation()
        {
            if !copies_storage
                || disposition != terminal_psi::StructuralStoreDisposition::ReplaceDiscardable
                || view.access() != StructuralAccess::MutableBorrow
            {
                return Err(malformed());
            }
            let view = view.clone();
            let target = self.structural_value(destination)?;
            if !view.matches_descriptor_home(target) {
                return Err(malformed());
            }
            let Some((StructuralPathSegment::FixedIndex(raw_index), tail)) = path.split_first()
            else {
                return Err(malformed());
            };
            let index = usize::try_from(*raw_index).map_err(|_| malformed())?;
            if index >= view.len() {
                return Err(malformed());
            }
            let resolved_prefix;
            let prefix: &[StructuralPathSegment] = if let Some(field) = field {
                let element_type = match self
                    .structural_types()
                    .get(&target.structural_type)
                    .map(|row| &row.shape)
                {
                    Some(
                        StructuralTypeShape::ElementView { element, .. }
                        | StructuralTypeShape::FixedArray { element, .. },
                    ) => *element,
                    _ => return Err(malformed()),
                };
                resolved_prefix = terminal_semantics::structural_window_projection(
                    self.structural_types(),
                    element_type,
                    tail,
                    Some(field),
                )
                .ok_or(malformed())?
                .path;
                &resolved_prefix
            } else {
                tail
            };
            self.write_representation_structural_value(&view, index, prefix, value.place)?;
            return Ok(OperationFlow::Advance);
        }
        let failure = |phase, cause| TerminalInterpretError::StructuralReplacement {
            operation: operation.id,
            phase,
            cause: std::sync::Arc::new(cause),
        };
        // A whole move retired this owned root's home. A whole assignment
        // stores into the same home, so it re-establishes it vacant first,
        // with the root's own declaration; the checker settles the store as
        // `Vacant` only there.
        if disposition == terminal_psi::StructuralStoreDisposition::Vacant
            && path.is_empty()
            && field.is_none()
            && !self.result_place_in_use(destination)
        {
            let declared = match body.producing_operation(machine, destination) {
                Some((producer, _)) => producer.result.structural().map(|result| {
                    (
                        result.structural_type,
                        result.qualifications.clone(),
                        result.multiplicity,
                        matches!(producer.kind, OperationKind::EstablishStructuralLocal {}),
                    )
                }),
                None => body
                    .structural_parameter(machine, destination)
                    .map(|parameter| {
                        (
                            parameter.structural_type,
                            parameter.qualifications.clone(),
                            parameter.multiplicity,
                            false,
                        )
                    }),
            };
            let (structural_type, qualifications, multiplicity, reserved) =
                declared.ok_or(malformed())?;
            let home = TerminalStructuralValue::minted(
                self.local_structural_identities.allocate()?,
                structural_type,
                qualifications.into_vec(),
            );
            if reserved && multiplicity == StructuralMultiplicity::Linear {
                self.linear_homes.insert(destination, home)?;
            } else {
                self.structural_values.insert(destination, home)?;
            }
            if multiplicity == StructuralMultiplicity::Affine {
                self.live_affine_frontier
                    .insert(whole_path_discard(destination, structural_type));
            }
        }
        let (machine, body) = self
            .program
            .verified_machine_with_body(self.current_machine)?;
        let mut identity_cursor = self.local_structural_identities.cursor();
        let reserved = self.linear_homes.get(&destination).cloned();
        let (storage, window) = if let Some(home) = &reserved {
            let (producer, declared_type) = body
                .producing_operation(machine, destination)
                .ok_or(malformed())?;
            let result = producer.result.structural().ok_or(malformed())?;
            if !matches!(producer.kind, OperationKind::EstablishStructuralLocal {})
                || result.place != destination
                || result.structural_type != declared_type
                || home.structural_type != declared_type
                || result.multiplicity != StructuralMultiplicity::Linear
                || !result.claims.is_empty()
            {
                return Err(malformed());
            }
            let types = self.structural_types();
            let projection =
                terminal_semantics::structural_window_projection(types, declared_type, path, field)
                    .ok_or(malformed())?;
            if !terminal_semantics::projection_stays_in_inline_storage(
                types,
                declared_type,
                &projection.path,
            ) {
                return Err(malformed());
            }
            let selected =
                crate::engine::custody::project_structural_value(&types, home, &projection.path)?;
            (
                home.clone(),
                ResolvedStructuralWindow {
                    backing: selected,
                    structural_type: projection.structural_type,
                    path: projection.path,
                    aggregate_view: None,
                    collection_home: None,
                },
            )
        } else {
            let (storage, _) = self
                .array_storage_root_staged(
                    destination,
                    &mut identity_cursor,
                    &mut crate::storage::runtime_rows::DensePlaceRows::new_local(
                        self.local_account.as_ref(),
                    ),
                )
                .map_err(|error| failure("destination home", error))?;
            let window = self
                .structural_window_hole(
                    operation,
                    destination,
                    &storage,
                    path,
                    field,
                    disposition.required_access(),
                )
                .map_err(|error| failure("destination storage", error))?;
            (storage, window)
        };
        let field_type = window.structural_type;
        let hole = StructuralRuntimePlace::from(&window.backing);
        let record = matches!(
            self.structural_declaration(field_type)?.shape,
            StructuralTypeShape::Record { .. }
        );
        let bytes = if record
            && window.aggregate_view.is_none()
            && self.has_reference_byte_region_for(window.backing.opaque_identity)
        {
            self.reference_byte_region(&window.backing)?
        } else {
            None
        };
        let storage_view = window.aggregate_view.is_some() || bytes.is_some();
        if storage_view
            && (disposition != terminal_psi::StructuralStoreDisposition::ReplaceDiscardable
                || partial.is_some()
                || (!record && !copies_storage))
        {
            return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "incomplete replacement of an aggregate storage interpretation",
            ));
        }
        let (required, projected_required) = if let Some(home) = &reserved {
            StructuralPathQualification::select_restorable(
                &home.qualifications,
                &home.projected_qualifications,
                &window.path,
            )
            .ok_or(malformed())?
        } else {
            self.structural_window_requirements(operation, destination, path, field)
                .map_err(|error| failure("receiving memberships", error))?
        };
        let mut frontier = self.live_affine_frontier.clone();
        crate::engine::custody::remove_frontier_entries_for_place(
            &mut frontier,
            value.place,
            |_| true,
        );
        self.restore_store_frontier(&mut frontier, destination, path, &hole, field_type)
            .map_err(|error| failure("restoration frontier", error))?;
        let mut claims = self.live_claims.clone();
        // The preceding constructor checked every supplied claim. Its omitted
        // fields acquire their first claim at a later store.
        if partial.is_none() {
            self.require_owned_value_claims(value)
                .map_err(|error| failure("replacement custody", error))?;
        }
        self.stage_window_store_claims(
            &mut claims,
            destination,
            &storage,
            path,
            &hole,
            value,
            &mut frontier,
        )
        .map_err(|error| failure("restored claims", error))?;
        if let Some((case, fields)) = partial.as_ref()
            && let Some(owner) = self.owned_window_projection(destination, &storage, path, &hole)?
        {
            let source = self.structural_value(value.place)?;
            crate::engine::custody::exclude_uninitialized_fields(
                &self.structural_types(),
                &mut frontier,
                &terminal_psi::StructuralAffineDiscard {
                    place: owner.place,
                    path: owner.path.to_vec(),
                    structural_type: field_type,
                },
                (*case, fields.as_slice()),
                &|entry| match entry.path.strip_prefix(owner.path.as_slice()) {
                    Some(relative) => self.stored_case_at_value(source, relative),
                    None => self.stored_case_at_value(&storage, &entry.path),
                },
            )?;
        }
        let initializes_home = disposition == terminal_psi::StructuralStoreDisposition::Vacant
            && path.is_empty()
            && field.is_none()
            && body
                .producing_operation(machine, destination)
                .is_some_and(|(producer, ty)| {
                    matches!(producer.kind, OperationKind::EstablishStructuralLocal {})
                        && producer.result.structural().is_some_and(|result| {
                            result.place == destination && result.structural_type == ty
                        })
                });
        let publishes_value = reserved.is_none() || initializes_home;
        let child = ConstructorValue::resolve(self, value)
            .map_err(|error| failure("completed source", error))?;
        // The destination keeps its declared layout. A checked package store
        // expects the replacement reference at this opening's type.
        let expected_type = self
            .program
            .package_sites()?
            .stored_type(self.current_machine, operation.id)
            .unwrap_or(field_type);
        let (qualifications, projected_qualifications) = child.memberships();
        let missing_projected = match &child {
            ConstructorValue::Access(access_value) => {
                let types = self.structural_types();
                let mut missing = false;
                for row in &projected_required {
                    if let Some((case, fields)) = partial.as_ref()
                        && terminal_psi::uninitialized_constructor_member(
                            &types.declaration(&access_value.structural_type)?.shape,
                            *case,
                            fields.as_slice(),
                            &row.path,
                        )
                    {
                        continue;
                    }
                    let active = self
                        .live_membership_is_active(access_value, &row.path)
                        .map_err(|error| failure("replacement memberships", error))?;
                    if active && !projected_qualifications.contains(row) {
                        missing = true;
                        break;
                    }
                }
                missing
            }
            ConstructorValue::PackedScalars { .. } => projected_required
                .iter()
                .any(|row| !projected_qualifications.contains(row)),
        };
        if child.structural_type() != expected_type
            || required
                .iter()
                .any(|domain| !qualifications.contains(domain))
            || missing_projected
        {
            return Err(TerminalInterpretError::StructuralStorePreparation {
                stage: "replacement memberships",
                detail: format!(
                    "expected_type={expected_type:?}, actual_type={:?}, required={required:?}, projected_required={projected_required:?}, actual={qualifications:?}, projected_actual={projected_qualifications:?}",
                    child.structural_type()
                )
                .into(),
            });
        }
        let mut memberships = Vec::new();
        if !storage_view {
            for (frame_index, place, owner) in self
                .call_stack
                .stored()
                .flat_map(|(frame_index, frame)| {
                    frame
                        .structural_values
                        .iter()
                        .map(move |(place, owner)| (frame_index, place, owner))
                })
                .chain(
                    self.structural_values
                        .iter()
                        .map(|(place, owner)| (self.call_stack.current(), place, owner)),
                )
                .chain(
                    self.linear_homes
                        .iter()
                        .map(|(place, owner)| (self.call_stack.current(), place, owner)),
                )
            {
                if owner.opaque_identity != hole.opaque_identity {
                    continue;
                }
                let Some(relative) = hole.path.strip_prefix(owner.path.as_slice()) else {
                    continue;
                };
                let Some(repaired) =
                    repaired_field_owner(owner, relative, qualifications, projected_qualifications)
                else {
                    return Err(TerminalInterpretError::StructuralStorePreparation {
                        stage: "preserve enclosing memberships",
                        detail: format!("owner={owner:?}, hole={hole:?}, relative={relative:?}")
                            .into(),
                    });
                };
                memberships.push((frame_index, *place, repaired));
            }
        }
        let writes = if initializes_home || reserved.is_some() {
            None
        } else if storage_view && record {
            let ConstructorValue::Access(completed) = &child else {
                return Err(malformed());
            };
            Some(
                self.record_view_writes(
                    destination,
                    &window,
                    bytes.as_ref(),
                    value.place,
                    completed,
                )
                .map_err(|error| failure("record storage preparation", error))?,
            )
        } else {
            child
                .replacement_writes(self, value, destination, &window.path)
                .map_err(|error| failure("scalar storage preparation", error))?
        };
        let mut direct_whole_transfer: Option<TerminalStructuralValue> = None;
        if let Some(writes) = writes {
            writes.commit(self)?;
        } else if storage_view {
            if !self
                .structural_types()
                .scalar_array_leaf_shape(field_type)
                .is_some_and(|(_, count)| count == 0)
            {
                return Err(malformed());
            }
        } else if path.is_empty()
            && field.is_none()
            && !copies_storage
            && value.path.is_empty()
            && value.place != destination
            && let ConstructorValue::Access(source_value) = &child
            && source_value.path.is_empty()
            && hole.path.is_empty()
            && memberships.len() == 1
            && memberships[0].0 == self.call_stack.current()
            && memberships[0].1 == destination
            && !self.may_have_descriptor_cells()
            && self.original_storage_roots.is_empty()
            && self.structural_primitive_entry_places.is_empty()
            && self.borrowed_entry_storage.is_empty()
            && self.provider_storage.descriptors.is_empty()
            && self.structural_host_atoms.is_empty()
            && self.package_owner_storage.is_empty()
            && self.component_byte_arrays.is_empty()
            && self.component_lent_host_atoms.is_empty()
            && self.access_view_occurrences.is_empty()
            && self.aggregate_argument_backings.is_empty()
            && self.structural_byte_descriptors.is_empty()
            && !self.scalar_array_values.contains_key(&destination)
            && !self.scalar_array_values.contains_key(&value.place)
            && !self.byte_sequence_values.contains_key(&destination)
            && !self.byte_sequence_values.contains_key(&value.place)
            && !self.element_view_values.contains_key(&destination)
            && !self.element_view_values.contains_key(&value.place)
            && self
                .structural_values
                .iter()
                .all(|(&other_place, other_value)| {
                    other_place == value.place
                        || other_value.opaque_identity != source_value.opaque_identity
                })
            && self.linear_homes.iter().all(|(&other_place, other_value)| {
                other_place == value.place
                    || other_value.opaque_identity != source_value.opaque_identity
            })
            && self.call_stack.values().all(|frame| {
                frame
                    .structural_values
                    .values()
                    .chain(frame.linear_homes.values())
                    .all(|other| other.opaque_identity != source_value.opaque_identity)
            })
        {
            // Whole-value owned move into a uniquely-owned local home: retire
            // the replaced home's storage (if non-vacant) and transfer the
            // source's identity directly without deep-copying its fields.
            if !initializes_home && reserved.is_none() {
                let hole_retirement = self.prepare_subtree_retirement(&hole)?;
                self.prune_subtree(hole_retirement)?;
            }
            let mut transferred = source_value.clone();
            transferred.qualifications = memberships[0].2.qualifications.clone();
            transferred.projected_qualifications =
                memberships[0].2.projected_qualifications.clone();
            direct_whole_transfer = Some(transferred);
        } else {
            let mut storage = ConstructorStorage::new(self.account.as_ref());
            storage.stage(self, value, &child, &hole, !copies_storage)?;
            let source = match child {
                ConstructorValue::Access(child) => Some(StructuralRuntimePlace::from(&child)),
                ConstructorValue::PackedScalars { .. } => None,
            };
            storage.preserve_replaced_residents(self, &hole)?;
            let hole_retirement = self.prepare_subtree_retirement(&hole)?;
            let source_retirement = source
                .as_ref()
                .filter(|_| !copies_storage)
                .map(|source| self.prepare_subtree_retirement(source))
                .transpose()?;
            self.prune_subtree(hole_retirement)?;
            if let Some(retirement) = source_retirement {
                self.prune_subtree(retirement)?;
            }
            storage.publish(self)?;
            // The frame's own binding for a view local still names the view
            // it was first bound to, and a read of the whole place asks it
            // before the stored descriptor. The store just published the
            // replacement beside the home, so retire the stale binding.
            if path.is_empty() && field.is_none() {
                self.byte_sequence_values.remove(&destination);
                self.element_view_values.remove(&destination);
            }
        }
        if let Some(transferred) = direct_whole_transfer {
            if reserved.is_some() && !publishes_value {
                self.linear_homes.insert(destination, transferred)?;
            } else {
                self.structural_values.insert(destination, transferred)?;
            }
        } else {
            for (frame_index, place, repaired) in memberships {
                if frame_index == self.call_stack.current() {
                    if place == destination && reserved.is_some() && !publishes_value {
                        self.linear_homes.insert(place, repaired)?;
                    } else {
                        self.structural_values.insert(place, repaired)?;
                    }
                } else {
                    self.call_stack
                        .get_mut(frame_index)
                        .ok_or(malformed())?
                        .structural_values
                        .insert(place, repaired)?;
                }
            }
        }
        if reserved.is_some() && publishes_value {
            self.linear_homes.remove(&destination).ok_or(malformed())?;
        }
        if !copies_storage {
            if let Some(retired) = self.structural_values.remove(&value.place) {
                let origin = self
                    .reference_referents
                    .get(&StructuralRuntimePlace::from(&retired))
                    .cloned();
                self.record_retired_structural_home(value.place, retired, origin);
            }
            self.scalar_array_values.remove(&value.place);
            self.mark_retired_storage_dirty_if_needed();
            self.element_view_values.remove(&value.place);
            self.byte_sequence_values.remove(&value.place);
        }
        self.live_affine_frontier = frontier;
        self.live_claims = claims;
        self.local_structural_identities
            .commit_cursor(identity_cursor);
        Ok(OperationFlow::Advance)
    }

    // A record stored through a representation view has no subtree of
    // its own. Read the completed value's inline fields and stage all writes
    // against the original cells before committing any of them.
    fn record_view_writes(
        &self,
        destination: semantic_vocabulary::PlaceId,
        window: &ResolvedStructuralWindow,
        bytes: Option<&crate::storage::reference::ReferenceByteRegion>,
        source: semantic_vocabulary::PlaceId,
        completed: &TerminalStructuralValue,
    ) -> Result<crate::storage::primitive_storage::PrimitiveStorageWrites, TerminalInterpretError>
    {
        let types = self.structural_types();
        let root = completed.structural_type;
        let leaf_paths: Vec<(Vec<StructuralPathSegment>, semantic_vocabulary::ScalarType)> =
            if let Some(length) = terminal_semantics::reference_storage_size(types, root)
                && let Some(fields) =
                    crate::storage::reference::aggregate_views::record_scalar_write_fragments(
                        &types,
                        root,
                        0,
                        length,
                        &mut |_, _| None,
                    )
            {
                let mut leaves = Vec::with_capacity(fields.len());
                for field in fields {
                    if !field.addressable_cell {
                        return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                            "record replacement with fragmented fields",
                        ));
                    }
                    leaves.push((field.path, field.scalar.logical_scalar));
                }
                leaves
            } else if window.aggregate_view.is_some()
                && let Some(layout) = terminal_semantics::representation_element_layout(
                    self.program.catalogs.types.structural_types.iter(),
                    root,
                )
            {
                layout
                    .leaves
                    .into_iter()
                    .map(|leaf| (leaf.path, leaf.scalar_type))
                    .collect()
            } else {
                return Err(TerminalInterpretError::UnsupportedSemanticVariant(
                    "record replacement without contiguous scalar storage",
                ));
            };
        let mut writes = crate::storage::primitive_storage::PrimitiveStorageWrites::default();
        for (leaf_path, scalar) in leaf_paths {
            let canonical =
                crate::storage::reference::backing_scalar_path(&types, root, &leaf_path)
                    .ok_or(malformed())?;
            let (storage, actual, shared) =
                self.primitive_view_access(completed, &canonical, scalar, false)?;
            let value = self.read_primitive_storage(source, storage, actual, scalar, shared)?;
            let (storage, target) = if let Some(view) = window.aggregate_view {
                let (storage, target, _) = self.aggregate_view_primitive_access(
                    &window.backing,
                    view,
                    &leaf_path,
                    window.collection_home.as_ref().or_else(|| {
                        self.aggregate_argument_backings
                            .get(&destination)
                            .and_then(|backing| backing.collection_home.as_ref())
                    }),
                    true,
                )?;
                (storage, target)
            } else {
                self.captured_byte_region_access(
                    &window.backing,
                    bytes.ok_or(malformed())?,
                    &leaf_path,
                )?
            };
            writes.stage(self, destination, storage, target, value)?;
        }
        Ok(writes)
    }

    fn structural_window_requirements(
        &self,
        operation: &terminal_psi::Operation,
        root: semantic_vocabulary::PlaceId,
        path: &[StructuralPathSegment],
        field: Option<semantic_vocabulary::StructuralFieldId>,
    ) -> Result<(Vec<StructuralDomainId>, Vec<StructuralPathQualification>), TerminalInterpretError>
    {
        let (machine, body) = self
            .program
            .verified_machine_with_body(self.current_machine)?;
        let declared = body.operation_by_id(operation.id).ok_or(malformed())?;
        operation_kind!(*declared => StoreStructuralField {
            destination, path: declared_path, field: declared_field, ..
        });
        if *destination != root || *declared_field != field || declared_path.len() != path.len() {
            return Err(malformed());
        }
        let (root_type, whole, projected) =
            if let Some(parameter) = body.structural_parameter(machine, root) {
                (
                    parameter.structural_type,
                    parameter.qualifications.clone(),
                    parameter.projected_qualifications.clone(),
                )
            } else {
                let (producer, _) = body.producing_operation(machine, root).ok_or(malformed())?;
                let result = producer.result.structural().ok_or(malformed())?;
                (
                    result.structural_type,
                    result.qualifications.clone(),
                    result.projected_qualifications.clone(),
                )
            };
        let mut projection = terminal_semantics::structural_window_projection(
            self.structural_types(),
            root_type,
            declared_path,
            field,
        )
        .ok_or(malformed())?;
        projection
            .path
            .get_mut(..path.len())
            .ok_or(malformed())?
            .clone_from_slice(path);
        StructuralPathQualification::select_restorable(&whole, &projected, &projection.path)
            .ok_or(malformed())
    }

    fn structural_window_hole(
        &self,
        operation: &terminal_psi::Operation,
        root: semantic_vocabulary::PlaceId,
        storage: &TerminalStructuralValue,
        path: &[StructuralPathSegment],
        field: Option<semantic_vocabulary::StructuralFieldId>,
        required_access: StructuralAccess,
    ) -> Result<ResolvedStructuralWindow, TerminalInterpretError> {
        let body = self
            .program
            .machine_body(self.current_machine)
            .ok_or(malformed())?;
        let declared = body.operation_by_id(operation.id).ok_or(malformed())?;
        let (declared_root, declared_path, declared_field) = match &declared.kind {
            OperationKind::MoveStructuralField {
                source,
                path,
                field,
            } => (*source, path, *field),
            OperationKind::StoreStructuralField {
                destination,
                path,
                field,
                ..
            } => (*destination, path, *field),
            OperationKind::CpuSupports { .. }
            | OperationKind::ActivateTaskRegister { .. }
            | OperationKind::PackedIntegerUnary { .. }
            | OperationKind::PackedIntegerBinary { .. }
            | OperationKind::PackedIntegerTernary { .. }
            | OperationKind::PackedFloatUnary { .. }
            | OperationKind::PackedFloatBinary { .. }
            | OperationKind::PackedFloatTernary { .. }
            | OperationKind::ReadTaskRegister { .. }
            | OperationKind::ReloadSegmentDescriptors { .. }
            | OperationKind::ReadSegmentSelector { .. }
            | OperationKind::ReadScalarApplication { .. }
            | OperationKind::EstablishNativeCodeLayout { .. }
            | OperationKind::MachineAddress { .. }
            | OperationKind::BorrowAt { .. }
            | OperationKind::UpgradeMutability { .. }
            | OperationKind::StorageAddress { .. }
            | OperationKind::StorageAlignment { .. }
            | OperationKind::FixedArrayLength { .. }
            | OperationKind::GlobalDescriptorTable { .. }
            | OperationKind::FxState { .. }
            | OperationKind::EstablishAccessReference { .. }
            | OperationKind::EstablishReference { .. }
            | OperationKind::ReleaseReference { .. }
            | OperationKind::EstablishScalarArray { .. }
            | OperationKind::EstablishActivationClaim { .. }
            | OperationKind::ReleaseActivationClaim { .. }
            | OperationKind::SplitActivationClaim { .. }
            | OperationKind::MergeActivationClaim { .. }
            | OperationKind::EstablishStructuralArray { .. }
            | OperationKind::EstablishZeroedStructural { .. }
            | OperationKind::EstablishStructuralLocal { .. }
            | OperationKind::EstablishPrimitiveLocal { .. }
            | OperationKind::PrimitiveScalarRead { .. }
            | OperationKind::StructuralByteSequenceFieldLength { .. }
            | OperationKind::StructuralByteSequenceFieldByteStore { .. }
            | OperationKind::WriteOnlyPrimitiveStore { .. }
            | OperationKind::ByteSequenceStore { .. }
            | OperationKind::StructuralByteSequenceFieldStore { .. }
            | OperationKind::StructuralByteViewFieldStore { .. }
            | OperationKind::StructuralByteSequenceFieldRead { .. }
            | OperationKind::StructuralScalarFieldStore { .. }
            | OperationKind::EstablishScalarCase { .. }
            | OperationKind::EstablishStructuralCase { .. }
            | OperationKind::StructuralCaseMembership { .. }
            | OperationKind::MoveStructuralValue { .. }
            | OperationKind::DecomposeStructuralValue { .. }
            | OperationKind::TransformContent { .. }
            | OperationKind::StructuralLeafCopy { .. }
            | OperationKind::StructuralCaseLeafCopy { .. }
            | OperationKind::EstablishByteSequenceConcatenation { .. }
            | OperationKind::EstablishByteSequenceLiteral { .. }
            | OperationKind::ByteSequenceLength { .. }
            | OperationKind::ByteSequenceRead { .. }
            | OperationKind::ByteSequenceWrite { .. }
            | OperationKind::ByteSequenceSubslice { .. }
            | OperationKind::ByteSequencePredicate { .. }
            | OperationKind::ByteSequenceEqual { .. }
            | OperationKind::EstablishElementView { .. }
            | OperationKind::EstablishMutableElementView { .. }
            | OperationKind::ElementViewLength { .. }
            | OperationKind::ElementViewRead { .. }
            | OperationKind::ElementViewSubslice { .. }
            | OperationKind::ElementViewFixedArray { .. }
            | OperationKind::ElementViewWrite { .. }
            | OperationKind::EstablishTrivialAffineLocal { .. }
            | OperationKind::EstablishRecord { .. }
            | OperationKind::SelectMachine { .. }
            | OperationKind::CallMachine { .. }
            | OperationKind::Call { .. }
            | OperationKind::CallUnit { .. }
            | OperationKind::CallStructuralScalar { .. }
            | OperationKind::CallStructural { .. }
            | OperationKind::CallStructuralWithScalarArguments { .. }
            | OperationKind::BoundaryCall { .. }
            | OperationKind::PortWrite { .. }
            | OperationKind::RegisterAccess { .. }
            | OperationKind::IntegerConstant { .. }
            | OperationKind::BooleanConstant { .. }
            | OperationKind::IeeeFloatConstant { .. }
            | OperationKind::FloatResultPolicy { .. }
            | OperationKind::IeeeFloatCompare { .. }
            | OperationKind::ScalarRepresentationView { .. }
            | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
            | OperationKind::ScalarStructuralField { .. }
            | OperationKind::BooleanNot { .. }
            | OperationKind::BooleanEqual { .. }
            | OperationKind::IntegerEqual { .. }
            | OperationKind::IntegerLessThan { .. }
            | OperationKind::IntegerLessOrEqual { .. }
            | OperationKind::IntegerBitwiseNot { .. }
            | OperationKind::IntegerBitOp { .. }
            | OperationKind::IntegerWiden { .. }
            | OperationKind::IntegerExactCast { .. }
            | OperationKind::IntegerBitwiseAnd { .. }
            | OperationKind::IntegerBitwiseOr { .. }
            | OperationKind::IntegerBitwiseXor { .. }
            | OperationKind::WrappingIntegerShiftLeft { .. }
            | OperationKind::WrappingIntegerShiftRight { .. }
            | OperationKind::ExactIntegerShiftLeft { .. }
            | OperationKind::ExactIntegerShiftRight { .. }
            | OperationKind::ExactIntegerAdd { .. }
            | OperationKind::ExactIntegerSubtract { .. }
            | OperationKind::ExactIntegerMultiply { .. }
            | OperationKind::ExactIntegerDivide { .. }
            | OperationKind::ExactIntegerRemainder { .. }
            | OperationKind::WrappingIntegerDivide { .. }
            | OperationKind::WrappingIntegerRemainder { .. }
            | OperationKind::SaturatingIntegerDivide { .. }
            | OperationKind::SaturatingIntegerRemainder { .. }
            | OperationKind::WrappingIntegerAdd { .. }
            | OperationKind::SaturatingIntegerAdd { .. }
            | OperationKind::WrappingIntegerSubtract { .. }
            | OperationKind::SaturatingIntegerSubtract { .. }
            | OperationKind::WrappingIntegerMultiply { .. }
            | OperationKind::SaturatingIntegerMultiply { .. }
            | OperationKind::TrappingInteger { .. }
            | OperationKind::AtomicAccess { .. }
            | OperationKind::ScalarSelect { .. }
            | OperationKind::ScalarClassify { .. }
            | OperationKind::ScalarDeclassify { .. }
            | OperationKind::ReclassifyStorage { .. }
            | OperationKind::AtomicFence { .. } => return Err(malformed()),
        };
        if declared_root != root || declared_field != field || declared_path.len() != path.len() {
            return Err(malformed());
        }
        let projection = terminal_semantics::structural_window_projection(
            self.structural_types(),
            self.live_structural_type(root)?,
            declared_path,
            field,
        )
        .ok_or(malformed())?;
        let mut complete_path = projection.path;
        complete_path
            .get_mut(..path.len())
            .ok_or(malformed())?
            .clone_from_slice(path);
        let path = complete_path.as_slice();
        let prefix_length = path
            .iter()
            .rposition(|segment| matches!(segment, StructuralPathSegment::Referent))
            .map_or(0, |position| position + 1);
        if prefix_length != 0 && !terminal_semantics::structural_window_selects_child(path, field) {
            let base = self
                .resolve_reference_call_arguments(&[StructuralArgument {
                    place: root,
                    path: (path[..prefix_length].to_vec()).into(),
                    access: required_access,
                }])?
                .pop()
                .ok_or(malformed())?;
            let (machine, body) = self
                .program
                .verified_machine_with_body(self.current_machine)?;
            let matches_borrowed_origin =
                |parameter: &terminal_psi::StructuralParameterDeclaration| {
                    required_access.admits_referent(parameter.access)
                        && parameter.multiplicity != StructuralMultiplicity::Linear
                        && self
                            .structural_values
                            .get(&parameter.place)
                            .is_some_and(|storage| {
                                storage.opaque_identity == base.opaque_identity
                                    && base.path.starts_with(&storage.path)
                            })
                };
            let borrowed_origin = machine
                .structural_parameters
                .iter()
                .any(matches_borrowed_origin)
                || body
                    .find_block_structural_parameter(matches_borrowed_origin)
                    .is_some();
            let owned_origin = self.structural_values.iter().any(|(place, storage)| {
                if storage.opaque_identity != base.opaque_identity
                    || !base.path.starts_with(&storage.path)
                {
                    return false;
                }
                if let Some(parameter) = body.structural_parameter(machine, *place) {
                    return parameter.access == StructuralAccess::Owned
                        && parameter.multiplicity != StructuralMultiplicity::Linear;
                }
                body.producing_operation(machine, *place)
                    .is_some_and(|(operation, _)| {
                        matches!(&operation.result, terminal_psi::OperationResult::Structural(result)
                            if result.place == *place
                                && result.multiplicity != StructuralMultiplicity::Linear
                                && result.claims.is_empty())
                    })
            });
            let view_origin = self.element_view_values.iter().any(|(place, view)| {
                self.structural_values
                    .get(place)
                    .is_some_and(|storage| view.matches_descriptor_home(storage))
                    && view.lends_structural_storage(&base)
            });
            let collection_loan_origin = self.structural_values.values().any(|storage| {
                self.reference_referents
                    .get(&StructuralRuntimePlace::from(storage))
                    .and_then(|referent| referent.collection_loan.as_ref())
                    .is_some_and(|loan| {
                        required_access.admits_referent(loan.access())
                            && loan.matches_descriptor_home(&base)
                    })
            });
            if !borrowed_origin && !owned_origin && !view_origin && !collection_loan_origin {
                return Err(malformed());
            }
        }
        let selected = if let Some(view) = self.element_view_values.get(&root) {
            if !view.matches_descriptor_home(storage)
                || !required_access.admits_referent(view.access())
            {
                return Err(malformed());
            }
            let (collection, selected) =
                view.structural_projection(&self.structural_types(), path, true)?;
            self.resolve_reference_storage_projection(&collection, &selected, required_access)?
                .ok_or(malformed())?
        } else {
            self.resolve_storage_projection_with_leaf_type(
                root,
                storage,
                path,
                required_access,
                None,
                terminal_psi::StructuralFieldType::canonical_leaf_type,
            )?
        };
        let selected_type = match selected.view_tip {
            Some(AggregateViewTip::Aggregate { view, .. }) => view.structural_type,
            _ => selected.value.structural_type,
        };
        if selected_type != projection.structural_type {
            return Err(malformed());
        }
        let aggregate_view = selected
            .view_tip
            .filter(|_| selected_type != selected.value.structural_type);
        Ok(ResolvedStructuralWindow {
            backing: selected.value,
            structural_type: selected_type,
            path: complete_path,
            aggregate_view,
            collection_home: selected.collection_home,
        })
    }

    pub(super) fn transplant_subtree(
        &mut self,
        from: &StructuralRuntimePlace,
        to: &StructuralRuntimePlace,
        vacate: bool,
    ) -> Result<(), TerminalInterpretError> {
        let mut storage =
            crate::storage::record::storage::ConstructorStorage::new(self.account.as_ref());
        storage.stage_subtree(self, from, to, vacate)?;
        storage.preserve_replaced_residents(self, to)?;
        let destination_retirement = self.prepare_subtree_retirement(to)?;
        let source_retirement = vacate
            .then(|| self.prepare_subtree_retirement(from))
            .transpose()?;
        self.prune_subtree(destination_retirement)?;
        if let Some(retirement) = source_retirement {
            self.prune_subtree(retirement)?;
        }
        storage.publish(self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn projection(index: u64) -> StructuralPathQualification {
        StructuralPathQualification {
            path: [StructuralPathSegment::FixedIndex(index)].into(),
            domain: StructuralDomainId::new(1).unwrap(),
        }
    }

    #[test]
    fn field_store_only_replaces_memberships_under_the_hole() {
        use StructuralPathSegment::FixedIndex;
        let owner = TerminalStructuralValue {
            opaque_identity: 10,
            structural_type: StructuralTypeId::new(1).unwrap(),
            path: vec![FixedIndex(7)],
            qualifications: Vec::new(),
            projected_qualifications: vec![projection(1), projection(2), projection(3)],
        };
        let domain = StructuralDomainId::new(2).unwrap();
        let repaired = repaired_field_owner(
            &owner,
            &[FixedIndex(2)],
            &[domain],
            &[projection(5), projection(5)],
        )
        .unwrap();
        let mut replaced = projection(2);
        replaced.domain = domain;
        let mut child = projection(5);
        child.path = [FixedIndex(2), FixedIndex(5)].into();
        assert_eq!(
            repaired.projected_qualifications,
            [projection(1), replaced, child, projection(3)]
        );
        assert_eq!(owner.projected_qualifications[1], projection(2));

        let exact = repaired_field_owner(&owner, &[], &[domain], &[projection(4)]).unwrap();
        assert_eq!(exact.qualifications, [domain]);
        assert_eq!(exact.projected_qualifications, [projection(4)]);
        assert_eq!(exact.path, owner.path);
        assert_eq!(exact.opaque_identity, owner.opaque_identity);
        assert_eq!(exact.structural_type, owner.structural_type);
        assert!(repaired_field_owner(&exact, &[FixedIndex(2)], &[], &[]).is_none());
        assert!(repaired_field_owner(&exact, &[], &[], &[]).is_some());
    }

    #[test]
    fn field_store_rejects_an_all_elements_ancestor_but_allows_the_element() {
        use StructuralPathSegment::{AllElements, FixedIndex};
        let mut membership = projection(1);
        membership.path = [AllElements].into();
        let rows = [membership];
        assert!(StructuralPathQualification::is_selection_restorable(
            &[],
            &rows,
            &[FixedIndex(2)]
        ));
        let nested = [FixedIndex(2), FixedIndex(3)];
        assert!(!StructuralPathQualification::is_selection_restorable(
            &[],
            &rows,
            &nested
        ));
        assert!(StructuralPathQualification::select_restorable(&[], &rows, &nested).is_none());
    }

    #[test]
    fn field_move_checks_active_paths_and_domains_in_either_order() {
        let mut available = [projection(1), projection(2), projection(4)];
        let mut required = [projection(2), projection(3), projection(4)];
        let active =
            |path: &[StructuralPathSegment]| Ok(path != [StructuralPathSegment::FixedIndex(3)]);
        validate_move_field_projections(&required, &available, active).unwrap();
        assert!(matches!(
            validate_move_field_projections(&required, &available, |_| Ok(true)),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
        available.reverse();
        validate_move_field_projections(&required, &available, active).unwrap();
        available.reverse();
        required.reverse();
        validate_move_field_projections(&required, &available, active).unwrap();
        required[0].domain = StructuralDomainId::new(2).unwrap();
        assert!(matches!(
            validate_move_field_projections(&required, &available, active),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
    }

    #[test]
    fn field_move_checks_available_cases_only_after_active_requirements() {
        let available = [projection(3)];
        let check = |path: &[StructuralPathSegment]| match path {
            [StructuralPathSegment::FixedIndex(1)] => Ok(true),
            [StructuralPathSegment::FixedIndex(2)] => Ok(false),
            _ => Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "invalid case",
            )),
        };
        validate_move_field_projections(&[projection(2)], &available, check).unwrap();
        assert_eq!(
            validate_move_field_projections(&[projection(1)], &available, check),
            Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "invalid case"
            ))
        );
        assert_eq!(
            validate_move_field_projections(&[projection(1), projection(3)], &[], check),
            Err(TerminalInterpretError::UnsupportedSemanticVariant(
                "invalid case"
            ))
        );
    }
}
