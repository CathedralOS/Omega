// Establishes records, sum cases, zeroed structural storage, byte-sequence literals, vacant locals, and host reference referents, plus lazy zeroed-array cell materialization.

use super::*;

impl TerminalExecution<'_> {
    pub(crate) fn execute_establish_scalar_case(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => EstablishScalarCase { result_case, ref fields });
        let terminal_psi::OperationResult::Structural(result) = &operation.result else {
            return Err(malformed());
        };
        if self.structural_values.contains_key(&result.place) {
            return Err(malformed());
        }
        if !matches!(result.multiplicity, nonlinear_multiplicity_pair_pattern!())
            || !result.projected_qualifications.is_empty()
            || !result.claims.is_empty()
        {
            let structural_fields: Vec<_> = fields
                .iter()
                .map(|binding| terminal_psi::RecordFieldInitializer {
                    field: binding.field,
                    value: terminal_psi::RecordFieldValue::Scalar {
                        value: binding.value,
                        range_obligation: None,
                    },
                })
                .collect();
            self.establish_structural_case(result, result_case, &structural_fields)?;
            return Ok(OperationFlow::Advance);
        }
        let mut value = TerminalAggregateValue::from_scalars(
            result.structural_type,
            Some(result_case),
            fields
                .iter()
                .map(|binding| {
                    Ok((
                        vec![CanonicalStructuralPathSegment::Field(binding.field)],
                        self.scalar_value(binding.value)?,
                    ))
                })
                .collect::<Result<Vec<_>, TerminalInterpretError>>()?,
        );
        value.set_declared_scalar_storage(
            self.structural_declaration(result.structural_type)?,
            |identity| self.structural_types().get(&identity),
        )?;
        self.publish_aggregate(result, value)?;
        Ok(OperationFlow::Advance)
    }

    pub(crate) fn publish_aggregate(
        &mut self,
        result: &terminal_psi::StructuralOperationResult,
        aggregate: TerminalAggregateValue,
    ) -> Result<(), TerminalInterpretError> {
        if aggregate.structural_type != result.structural_type
            || self.structural_values.contains_key(&result.place)
            || self.scalar_array_values.contains_key(&result.place)
            || !result.projected_qualifications.is_empty()
            || (!result.claims.is_empty() && result.multiplicity != StructuralMultiplicity::Linear)
            || self
                .structural_declaration(result.structural_type)?
                .quotient_carrier
                .is_some()
        {
            return Err(malformed());
        }
        let mut cursor = self.local_structural_identities.cursor();
        let value = TerminalStructuralValue::minted(
            self.local_structural_identities
                .allocate_staged(&mut cursor)?,
            result.structural_type,
            result.qualifications.to_vec(),
        );
        let mut storage = ConstructorStorage::new(self.account.as_ref());
        self.stage_structural_result_contents(
            result.place,
            &value,
            &aggregate.canonical_contents(),
            &mut storage,
            &mut cursor,
        )?;
        let mut budget = self.reserve_cell_budget(1)?;
        storage.publish(self)?;
        self.structural_values
            .insert_funded(result.place, value, &mut budget)?;
        self.local_structural_identities.commit_cursor(cursor);
        self.track_affine_result(result);
        Ok(())
    }

    pub(crate) fn publish_host_reference_result(
        &mut self,
        result: &terminal_psi::StructuralOperationResult,
        supply: crate::boundary::effects::results::TerminalReferenceResult,
    ) -> Result<(), TerminalInterpretError> {
        // Resident completion currently establishes one plain referent. A
        // materialized outer tree cannot grant its nested descriptors a new
        // live-storage contract. Reject the whole offer before publishing rows.
        let mut nested: Vec<_> = supply.references.iter().map(|(_, child)| child).collect();
        while let Some(child) = nested.pop() {
            if matches!(
                child.referent,
                crate::TerminalReferencePayload::Resident { .. }
            ) {
                return Err(malformed());
            }
            nested.extend(child.references.iter().map(|(_, child)| child));
        }
        if !result.projected_qualifications.is_empty()
            || !result.claims.is_empty()
            || self.structural_values.contains_key(&result.place)
        {
            return Err(malformed());
        }
        let (referent, access) = self.reference_contract(result.structural_type)?;
        let mut cursor = self.local_structural_identities.cursor();
        let value = TerminalStructuralValue::minted(
            self.local_structural_identities
                .allocate_staged(&mut cursor)?,
            result.structural_type,
            result.qualifications.to_vec(),
        );
        self.local_structural_identities.commit_cursor(cursor);
        let view = self.stage_host_referent(result.place, referent, access, &supply)?;
        let home = StructuralRuntimePlace::from(&value);
        let mut ref_row = RuntimeRows::from_rows(
            self.account.as_ref(),
            [(
                home.clone(),
                crate::storage::reference::ReferenceReferent::from_view(view),
            )],
        )?;
        let mut atom_row = RuntimeRows::from_rows(
            self.account.as_ref(),
            [(
                home,
                crate::storage::structural_storage::HostStructuralPayload::Materialized(
                    value.opaque_identity,
                ),
            )],
        )?;
        let mut value_row = crate::storage::runtime_rows::DensePlaceRows::from_rows_local(
            self.local_account.as_ref(),
            [(result.place, value)],
        )?;
        self.reference_referents.validate_append(&ref_row)?;
        self.structural_host_atoms.validate_append(&atom_row)?;
        self.structural_values.validate_append(&value_row)?;
        self.reference_referents.append(&mut ref_row)?;
        self.structural_host_atoms.append(&mut atom_row)?;
        self.structural_values.append(&mut value_row)?;
        self.track_affine_result(result);
        Ok(())
    }

    fn stage_host_referent(
        &mut self,
        source: semantic_vocabulary::PlaceId,
        referent: StructuralTypeId,
        access: StructuralAccess,
        supply: &crate::boundary::effects::results::TerminalReferenceResult,
    ) -> Result<TerminalStructuralValue, TerminalInterpretError> {
        if let crate::boundary::effects::results::TerminalReferencePayload::Aggregate(aggregate)
        | crate::boundary::effects::results::TerminalReferencePayload::Resident {
            aggregate,
            ..
        } = &supply.referent
        {
            if aggregate.structural_type != referent {
                return Err(malformed());
            }
            aggregate
                .validate_scalar_against(self.structural_declaration(referent)?, |identity| {
                    self.structural_types().get(&identity)
                })?;
        }
        let mut declared_count = 0usize;
        let mut lockstep = true;
        let mut fallback_segments: Vec<CanonicalStructuralPathSegment> = Vec::new();
        let mut fallback_spans: Vec<(u32, u32)> = Vec::new();
        let push_fallback = |segments: &mut Vec<CanonicalStructuralPathSegment>,
                             spans: &mut Vec<(u32, u32)>,
                             path: &[CanonicalStructuralPathSegment]| {
            let start = u32::try_from(segments.len())
                .expect("referent reference path segment offset fits in u32");
            let len = u32::try_from(path.len())
                .expect("referent reference path segment length fits in u32");
            segments.extend_from_slice(path);
            spans.push((start, len));
        };
        self.visit_referent_reference_paths(referent, &mut Vec::new(), &mut |path| {
            if declared_count == supply.references.len() {
                return Err(malformed());
            }
            if lockstep {
                if supply.references[declared_count].0.as_slice() != path {
                    lockstep = false;
                    for (matched, _) in &supply.references[..declared_count] {
                        push_fallback(&mut fallback_segments, &mut fallback_spans, matched);
                    }
                    push_fallback(&mut fallback_segments, &mut fallback_spans, path);
                }
            } else {
                push_fallback(&mut fallback_segments, &mut fallback_spans, path);
            }
            declared_count += 1;
            Ok(())
        })?;
        if declared_count != supply.references.len() {
            return Err(malformed());
        }
        if !lockstep {
            let span_slice = |&(start, len): &(u32, u32)| {
                let start = start as usize;
                &fallback_segments[start..start + len as usize]
            };
            if fallback_spans.len() <= 8 {
                if !fallback_spans.iter().all(|span| {
                    let expected = span_slice(span);
                    supply
                        .references
                        .iter()
                        .any(|(offered, _)| offered.as_slice() == expected)
                }) {
                    return Err(malformed());
                }
            } else {
                if !fallback_spans.is_sorted_by(|left, right| span_slice(left) <= span_slice(right))
                {
                    fallback_spans
                        .sort_unstable_by(|left, right| span_slice(left).cmp(span_slice(right)));
                }
                let mut offered_paths: Vec<&[CanonicalStructuralPathSegment]> = supply
                    .references
                    .iter()
                    .map(|(offered, _)| offered.as_slice())
                    .collect();
                if !offered_paths.is_sorted() {
                    offered_paths.sort_unstable();
                }
                if fallback_spans
                    .iter()
                    .zip(offered_paths)
                    .any(|(expected, offered)| span_slice(expected) != offered)
                {
                    return Err(malformed());
                }
            }
        }
        let view = TerminalStructuralValue {
            opaque_identity: self.local_structural_identities.allocate()?,
            structural_type: referent,
            qualifications: Vec::new(),
            projected_qualifications: Vec::new(),
            path: Vec::new(),
        };
        match &supply.referent {
            crate::boundary::effects::results::TerminalReferencePayload::Aggregate(aggregate) => {
                let mut storage = ConstructorStorage::new(self.account.as_ref());
                let mut cursor = self.local_structural_identities.cursor();
                self.stage_structural_result_contents(
                    source,
                    &view,
                    &aggregate.canonical_contents(),
                    &mut storage,
                    &mut cursor,
                )?;
                storage.publish(self)?;
                self.local_structural_identities.commit_cursor(cursor);
            }
            crate::boundary::effects::results::TerminalReferencePayload::Resident {
                aggregate,
                scalars,
            } => {
                use crate::storage::scalar_storage::ScalarCell;
                use crate::storage::structural_storage::contents::{self, StorageLeafKind};
                if !supply.references.is_empty()
                    || scalars.windows(2).any(|pair| pair[0].path >= pair[1].path)
                    || !matches!(
                        access,
                        StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
                    )
                {
                    return Err(malformed());
                }
                // Aggregate validation follows declaration order; storage and
                // backing rows use canonical paths even when field IDs differ.
                let mut values = aggregate.canonical_contents();
                if values.len() > 1 && !values.is_sorted_by(|left, right| left.path <= right.path) {
                    values.sort_unstable_by(|left, right| left.path.cmp(&right.path));
                }
                let description = contents::describe(self, &view, access, Some(&values))?;
                if description.requires_erased_establishment || description.requires_atomic_storage
                {
                    return Err(malformed());
                }
                let mut leaves = Vec::with_capacity(scalars.len());
                for leaf in description.leaves {
                    match leaf.kind {
                        StorageLeafKind::Scalar { .. } => leaves.push(leaf),
                        StorageLeafKind::ByteArray { .. }
                        | StorageLeafKind::EmptyScalarArray { .. } => {}
                        StorageLeafKind::Case { .. }
                        | StorageLeafKind::Opaque { .. }
                        | StorageLeafKind::ByteField { .. } => return Err(malformed()),
                    }
                }
                if leaves.len() > 1 && !leaves.is_sorted_by(|left, right| left.path <= right.path) {
                    leaves.sort_unstable_by(|left, right| left.path.cmp(&right.path));
                }
                if leaves.len() != scalars.len() || values.len() != scalars.len() {
                    return Err(malformed());
                }
                let mut storage = ConstructorStorage::new(self.account.as_ref());
                let mut cursor = self.local_structural_identities.cursor();
                self.stage_structural_result_contents(
                    source,
                    &view,
                    &values,
                    &mut storage,
                    &mut cursor,
                )?;
                for ((leaf, supplied), original) in leaves.into_iter().zip(scalars).zip(&values) {
                    if leaf.path != supplied.path || original.path != supplied.path {
                        return Err(malformed());
                    }
                    leaf.validate_value(original).map_err(|_| malformed())?;
                    let StorageLeafKind::Scalar {
                        destination,
                        scalar,
                        restriction,
                        stored_scalar,
                    } = leaf.kind
                    else {
                        return Err(malformed());
                    };
                    let crate::TerminalStorageContents::Scalar { value, .. } = &original.contents
                    else {
                        return Err(malformed());
                    };
                    let value = value.clone();
                    let checked = CheckedReferenceScalar {
                        access,
                        backing: supplied.backing.clone(),
                        scalar,
                        restriction,
                        stored_scalar,
                    };
                    let resident = ScalarCell::resident(
                        value,
                        crate::TerminalScalarBackingHandle::checked_reference(checked),
                    )?;
                    storage.install_resident_scalar(
                        &destination,
                        resident,
                        self.account.as_ref(),
                    )?;
                }
                storage.publish(self)?;
                self.local_structural_identities.commit_cursor(cursor);
                self.retired_storage_dirty = true;
            }
            crate::boundary::effects::results::TerminalReferencePayload::Zeroed => {
                if supply.references.is_empty() {
                    self.materialize_zeroed_structural_storage(source, &view)?;
                } else {
                    let leaves = terminal_semantics::zeroed_structural_leaves_modulo_references(
                        self.structural_types().values(),
                        referent,
                    )
                    .ok_or(
                        TerminalInterpretError::UnsupportedSemanticVariant(
                            "host referent's zeroed leaves cannot be materialized",
                        ),
                    )?;
                    self.materialize_zeroed_leaves(source, &view, &leaves)?;
                }
            }
        }
        for (path, nested) in &supply.references {
            let (nested_referent, nested_access) =
                self.host_referent_field_reference(referent, path)?;
            let nested_view =
                self.stage_host_referent(source, nested_referent, nested_access, nested)?;
            self.reference_referents.insert(
                StructuralRuntimePlace {
                    opaque_identity: view.opaque_identity,
                    path: terminal_semantics::canonical_structural_storage_path(
                        self.structural_types(),
                        referent,
                        path,
                    )
                    .ok_or(malformed())?,
                },
                crate::storage::reference::ReferenceReferent::from_view(nested_view),
            )?;
        }
        Ok(view)
    }

    fn host_referent_field_reference(
        &self,
        referent: StructuralTypeId,
        path: &[CanonicalStructuralPathSegment],
    ) -> Result<(StructuralTypeId, StructuralAccess), TerminalInterpretError> {
        let mut current = referent;
        for segment in path {
            let CanonicalStructuralPathSegment::Field(identity) = segment else {
                return Err(malformed());
            };
            let StructuralTypeShape::Record { fields, .. } =
                &self.structural_declaration(current)?.shape
            else {
                return Err(malformed());
            };
            let field = fields
                .iter()
                .find(|field| &field.id == identity && !field.relevance.is_erased())
                .ok_or(malformed())?;
            current = field.field_type.as_structural().ok_or(malformed())?;
        }
        self.reference_contract(current)
    }

    fn visit_referent_reference_paths(
        &self,
        referent: StructuralTypeId,
        prefix: &mut Vec<CanonicalStructuralPathSegment>,
        visit: &mut impl FnMut(&[CanonicalStructuralPathSegment]) -> Result<(), TerminalInterpretError>,
    ) -> Result<(), TerminalInterpretError> {
        let StructuralTypeShape::Record { fields, .. } =
            &self.structural_declaration(referent)?.shape
        else {
            return Ok(());
        };
        for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
            let Some(member) = field.field_type.as_structural() else {
                continue;
            };
            prefix.push(CanonicalStructuralPathSegment::Field(field.id));
            if matches!(
                self.structural_declaration(member)?.shape,
                StructuralTypeShape::Reference { .. }
            ) {
                visit(prefix)?;
            } else {
                self.visit_referent_reference_paths(member, prefix, visit)?;
            }
            prefix.pop();
        }
        Ok(())
    }

    pub(crate) fn track_affine_result(&mut self, result: &terminal_psi::StructuralOperationResult) {
        if result.multiplicity == StructuralMultiplicity::Affine {
            self.live_affine_frontier
                .insert(whole_path_discard(result.place, result.structural_type));
        }
    }

    pub(crate) fn execute_establish_structural_case(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => EstablishStructuralCase { result_case, ref fields });
        let terminal_psi::OperationResult::Structural(result) = &operation.result else {
            return Err(malformed());
        };
        self.establish_structural_case(result, result_case, fields)?;
        Ok(OperationFlow::Advance)
    }

    fn establish_structural_case(
        &mut self,
        result: &terminal_psi::StructuralOperationResult,
        result_case: semantic_vocabulary::StructuralCaseId,
        fields: &[terminal_psi::RecordFieldInitializer],
    ) -> Result<(), TerminalInterpretError> {
        if self.structural_values.contains_key(&result.place) {
            return Err(malformed());
        }
        let (common, cases) = self
            .program
            .structural_types()
            .get(&result.structural_type)
            .and_then(|declaration| declaration.shape.sum_members())
            .ok_or(malformed())?;
        let Some(selected) = find_structural_case(cases, result_case) else {
            return Err(malformed());
        };
        let common_active = common
            .iter()
            .filter(|field| !matches!(field.field_type, StructuralFieldType::Erased { .. }));
        let payload_active = selected.fields.iter().filter(|field| {
            !(field.relevance.is_erased()
                && matches!(field.field_type, StructuralFieldType::Erased { .. }))
        });
        let roster = common_active
            .map(|declaration| (declaration, StructuralFieldNamespace::Member))
            .chain(
                payload_active
                    .map(|declaration| (declaration, StructuralFieldNamespace::CasePayload)),
            );
        let mut cursor = self.local_structural_identities.cursor();
        let mut value = TerminalStructuralValue::minted(
            self.local_structural_identities
                .allocate_staged(&mut cursor)?,
            result.structural_type,
            result.qualifications.to_vec(),
        );
        let member_root = StructuralRuntimePlace::from(&value);
        let mut storage = ConstructorStorage::new(self.account.as_ref());
        let mut consumed = Vec::new();
        let mut frontier = None;
        let mut claim_operands = Vec::new();
        let mut field_iter = fields.iter();
        for (declaration, namespace) in roster {
            let binding = field_iter.next().ok_or(malformed())?;
            if binding.field != declaration.id || declaration.relevance.is_erased() {
                return Err(malformed());
            }
            match &binding.value {
                terminal_psi::RecordFieldValue::Uninitialized => continue,
                terminal_psi::RecordFieldValue::Scalar { value: operand, .. }
                | terminal_psi::RecordFieldValue::PendingScalar { value: operand } => {
                    let scalar = self.values.get(operand).cloned().ok_or(malformed())?;
                    if declaration.field_type.scalar_type() != Some(scalar.scalar_type())
                        || !terminal_scalar_belongs_to_type(&scalar)
                    {
                        return Err(malformed());
                    }
                    if !scalar.satisfies_field(&declaration.field_type) {
                        return Err(malformed());
                    }
                    storage.stage_scalar_endpoint(
                        &PrimitiveStorageEndpoint::ScalarField(StructuralScalarRuntimeField {
                            parent: member_root.clone(),
                            namespace,
                            field: binding.field,
                        }),
                        scalar,
                    )?;
                }
                terminal_psi::RecordFieldValue::Structural(argument) => {
                    if argument.access != StructuralAccess::Owned {
                        return Err(malformed());
                    }
                    let mut claim_path =
                        Vec::with_capacity(if namespace == StructuralFieldNamespace::CasePayload {
                            2
                        } else {
                            1
                        });
                    if namespace == StructuralFieldNamespace::CasePayload {
                        claim_path.push(StructuralPathSegment::Case(result_case));
                    }
                    claim_path.push(StructuralPathSegment::Field(declaration.identity));
                    let member = StructuralRuntimePlace {
                        opaque_identity: value.opaque_identity,
                        path: claim_path,
                    };
                    let child = ConstructorValue::resolve(self, argument)?;
                    child.append_memberships(&member.path, &mut value.projected_qualifications);
                    let has_affine_entry = !crate::engine::custody::frontier_place_range(
                        &self.live_affine_frontier,
                        argument.place,
                    )
                    .is_empty();
                    let mut empty_frontier = crate::SortedIdSet::new();
                    let frontier_mut = if has_affine_entry || frontier.is_some() {
                        frontier.get_or_insert_with(|| self.live_affine_frontier.clone())
                    } else {
                        &mut empty_frontier
                    };
                    if let Some(bytes) = self.prepare_constructor_byte_field(
                        declaration,
                        argument,
                        &child,
                        frontier_mut,
                        &mut consumed,
                    )? {
                        debug_assert!(empty_frontier.is_empty());
                        claim_operands.push((argument, member.path));
                        storage.stage_byte_field(
                            StructuralByteSequenceRuntimeField {
                                parent: member_root.clone(),
                                namespace,
                                field: binding.field,
                            },
                            bytes,
                        )?;
                        continue;
                    }
                    let transfers_custody =
                        self.stage_constructor_operand(argument, frontier_mut, &mut consumed)?;
                    debug_assert!(empty_frontier.is_empty());
                    if declaration.field_type.atomic_cell_type().is_some() {
                        storage.stage_atomic_field(
                            self,
                            declaration,
                            argument,
                            &child,
                            StructuralScalarRuntimeField {
                                parent: member_root.clone(),
                                namespace,
                                field: binding.field,
                            },
                            transfers_custody,
                        )?;
                    } else {
                        if declaration.field_type
                            != StructuralFieldType::Structural(child.structural_type())
                        {
                            return Err(malformed());
                        }
                        storage.stage(self, argument, &child, &member, transfers_custody)?;
                    }
                    claim_operands.push((argument, member.path));
                }
            }
        }
        if field_iter.next().is_some() {
            return Err(malformed());
        }
        storage.stage_case(member_root, result.structural_type, result_case)?;
        if value.projected_qualifications.len() > 1 {
            if !value.projected_qualifications.is_sorted() {
                value.projected_qualifications.sort_unstable();
            }
            value.projected_qualifications.dedup();
        }
        if !result.projected_qualifications.is_empty() {
            let shape = &self
                .program
                .structural_declaration(result.structural_type)?
                .shape;
            storage.validate_projected_memberships(
                self,
                &value,
                result.projected_qualifications.iter().filter(|row| {
                    !terminal_psi::uninitialized_constructor_member(
                        shape,
                        Some(result_case),
                        fields,
                        &row.path,
                    )
                }),
            )?;
        }
        storage.publish_construction(
            self,
            result,
            value,
            &claim_operands,
            frontier,
            &consumed,
            Some((Some(result_case), fields)),
        )?;
        self.local_structural_identities.commit_cursor(cursor);
        Ok(())
    }

    pub(crate) fn prepare_subtree_retirement(
        &self,
        from: &StructuralRuntimePlace,
    ) -> Result<crate::storage::scalar_array::initialization::ArrayRetirement, TerminalInterpretError>
    {
        self.array_initialization.prepare_retirement(
            &self.structural_types(),
            self.account.as_ref(),
            from,
        )
    }

    pub(crate) fn prune_subtree(
        &mut self,
        retirement: crate::storage::scalar_array::initialization::ArrayRetirement,
    ) -> Result<(), TerminalInterpretError> {
        let from = retirement.root();
        self.require_guest_storage_mutation(from)?;
        crate::storage::structural_storage::prune_rows(&mut self.original_storage_roots, from);
        crate::storage::structural_storage::prune_rows(
            &mut self.provider_storage.descriptors,
            from,
        );
        crate::storage::structural_storage::prune_rows(
            &mut self.activation_storage.claim_descriptors,
            from,
        );
        self.invalidate_stored_provenance(from);
        crate::storage::structural_storage::prune_rows(&mut self.structural_host_atoms, from);
        self.structural_scalar_fields.prune(from);
        crate::storage::structural_storage::prune_rows(
            &mut self.structural_byte_sequence_fields,
            from,
        );
        crate::storage::structural_storage::prune_rows(&mut self.structural_byte_descriptors, from);
        crate::storage::structural_storage::prune_rows(&mut self.structural_byte_storage, from);
        crate::storage::structural_storage::prune_rows(&mut self.structural_cases, from);
        crate::storage::structural_storage::prune_rows(&mut self.package_owner_storage, from);
        crate::storage::structural_storage::prune_rows(&mut self.reference_referents, from);
        crate::storage::structural_storage::prune_rows(
            &mut self.structural_element_view_fields,
            from,
        );
        self.structural_primitive_storage.prune(from);
        self.array_initialization.retire(retirement)
    }

    pub(crate) fn execute_establish_byte_sequence_literal(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => EstablishByteSequenceLiteral {
            destination, ref bytes, ref qualifications
        });
        if !matches!(operation.result, terminal_psi::OperationResult::Unit) {
            return Err(malformed());
        }
        let machine = self.program.verified_machine(self.current_machine)?;
        let Some(terminal_psi::StructuralPlaceDeclaration {
            kind:
                semantic_vocabulary::StructuralPlaceKind::ByteSequenceLiteral {
                    structural_type, ..
                },
            ..
        }) = machine.structural_place(destination)
        else {
            return Err(malformed());
        };
        if !terminal_semantics::byte_literal_qualifications_hold_in(
            self.program.catalogs.types.structural_domains.iter(),
            *structural_type,
            qualifications,
            bytes,
        ) {
            return Err(malformed());
        }
        if let Some(previous) = self.structural_values.get(&destination) {
            if !self
                .local_structural_identities
                .owns_allocated(previous.opaque_identity)
                || previous.structural_type != *structural_type
                || !previous.path.is_empty()
                || previous.qualifications != *qualifications
                || !self.byte_sequence_values.get(&destination).is_some_and(
                    |binding| matches!(binding.immutable(), Ok(view) if view.matches_descriptor_home(previous) && view.bytes() == bytes),
                )
            {
                return Err(malformed());
            }
        } else {
            if self.byte_sequence_values.contains_key(&destination) {
                return Err(malformed());
            }
            self.publish_immutable_bytes(
                destination,
                *structural_type,
                qualifications.clone(),
                ByteSequenceView::new(ByteSequenceStorage::copy(bytes, self.account.as_ref())?),
            )?;
        }
        Ok(OperationFlow::Advance)
    }

    pub(crate) fn result_place_in_use(&self, place: semantic_vocabulary::PlaceId) -> bool {
        self.structural_values.contains_key(&place)
            || self.linear_homes.contains_key(&place)
            || self.scalar_array_values.contains_key(&place)
            || crate::engine::custody::place_is_claimed(&self.live_claims, place)
    }

    pub(crate) fn execute_establish_zeroed_structural(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => EstablishZeroedStructural {});
        let result = operation.result.structural().ok_or(malformed())?;
        if !matches!(result.multiplicity, nonlinear_multiplicity_pair_pattern!())
            || !terminal_semantics::zeroed_projected_byte_qualifications_hold(
                self.structural_types(),
                self.program.catalogs.types.structural_domains.iter(),
                result.structural_type,
                &result.projected_qualifications,
            )
            || !result.claims.is_empty()
            || self.result_place_in_use(result.place)
        {
            return Err(malformed());
        }
        let mut cursor = self.local_structural_identities.cursor();
        let value = TerminalStructuralValue {
            opaque_identity: self
                .local_structural_identities
                .allocate_staged(&mut cursor)?,
            structural_type: result.structural_type,
            qualifications: result.qualifications.to_vec(),
            projected_qualifications: result.projected_qualifications.to_vec(),
            path: Vec::new(),
        };
        let mut value_row = crate::storage::runtime_rows::DensePlaceRows::from_rows_local(
            self.local_account.as_ref(),
            [(result.place, value.clone())],
        )?;
        self.structural_values.validate_append(&value_row)?;
        self.materialize_zeroed_structural_storage(result.place, &value)?;
        self.structural_values.append(&mut value_row)?;
        self.local_structural_identities.commit_cursor(cursor);
        self.track_affine_result(result);
        Ok(OperationFlow::Advance)
    }

    pub(crate) fn materialize_zeroed_structural_storage(
        &mut self,
        source: semantic_vocabulary::PlaceId,
        value: &TerminalStructuralValue,
    ) -> Result<(), TerminalInterpretError> {
        self.materialize_zeroed_structural_storage_with_established_fields(source, value, &[])
    }

    pub(crate) fn materialize_zeroed_structural_storage_with_established_fields(
        &mut self,
        source: semantic_vocabulary::PlaceId,
        value: &TerminalStructuralValue,
        established_fields: &[terminal_semantics::EstablishedErasedStructuralField],
    ) -> Result<(), TerminalInterpretError> {
        let compute_zeroed = || {
            let types = self.structural_types();
            let mut reachable = Vec::new();
            let mut seen_dense: Vec<bool> = Vec::new();
            let mut seen_overflow: Vec<StructuralTypeId> = Vec::new();
            let mut pending = vec![value.structural_type];
            while let Some(type_id) = pending.pop() {
                let raw = type_id.get();
                if raw <= 65_536 {
                    let index = usize::try_from(raw - 1).expect("bounded type id");
                    if index >= seen_dense.len() {
                        seen_dense.resize(index + 1, false);
                    }
                    if seen_dense[index] {
                        continue;
                    }
                    seen_dense[index] = true;
                } else {
                    if seen_overflow.contains(&type_id) {
                        continue;
                    }
                    seen_overflow.push(type_id);
                }
                let Some(declaration) = types.get(&type_id) else {
                    continue;
                };
                reachable.push(declaration);
                match &declaration.shape {
                    StructuralTypeShape::FixedArray { element, .. }
                    | StructuralTypeShape::ElementView { element, .. }
                    | StructuralTypeShape::Reference {
                        referent: element, ..
                    } => pending.push(*element),
                    StructuralTypeShape::Record { .. }
                    | StructuralTypeShape::Sum { .. }
                    | StructuralTypeShape::Mixed { .. }
                    | StructuralTypeShape::TargetSum { .. } => {
                        for field in declaration.shape.fields() {
                            if let Some(child) =
                                field.field_type.as_structural().or(field.inline_carrier)
                            {
                                pending.push(child);
                            }
                        }
                    }
                    StructuralTypeShape::Opaque
                    | StructuralTypeShape::BorrowingOpaque { .. }
                    | StructuralTypeShape::PrimitiveScalar(_)
                    | StructuralTypeShape::ByteSequence(_)
                    | StructuralTypeShape::AtomicCell(_)
                    | StructuralTypeShape::TypeParameter => {}
                }
            }
            if reachable.len() > 1 && !reachable.is_sorted_by_key(|declaration| declaration.id) {
                reachable.sort_unstable_by_key(|declaration| declaration.id);
            }
            terminal_semantics::zeroed_structural_storage(
                reachable.into_iter(),
                value.structural_type,
                established_fields,
            )
        };
        let cached = if established_fields.is_empty() {
            self.program
                .compiled()
                .and_then(|compiled| {
                    if usize::try_from(value.structural_type.get().saturating_sub(1)).is_ok() {
                        Some(compiled.cached_zeroed_storage(value.structural_type, compute_zeroed))
                    } else {
                        None
                    }
                })
                .flatten()
        } else {
            None
        };
        let uncached;
        let storage = if let Some(plan) = cached.as_deref() {
            plan
        } else {
            uncached =
                compute_zeroed().ok_or(TerminalInterpretError::UnsupportedSemanticVariant(
                    "zeroed structural backing or erased establishment cannot be materialized",
                ))?;
            &uncached
        };
        self.materialize_zeroed_leaves(source, value, &storage.leaves)?;
        for array in &storage.arrays {
            let mut home = StructuralRuntimePlace::from(value);
            home.path.extend(array.path.iter().cloned());
            self.array_initialization
                .establish_zeroed_elements(home, array.array_type)?;
        }
        Ok(())
    }

    pub(crate) fn primitive_cell(
        &self,
        home: &StructuralRuntimePlace,
    ) -> Result<Option<crate::storage::scalar_storage::ScalarCell>, TerminalInterpretError> {
        if let Some(cell) = self.structural_primitive_storage.get(home) {
            return Ok(Some(cell.clone()));
        }
        Ok(self
            .array_initialization
            .zero_primitive(&self.structural_types(), home)?
            .map(crate::storage::scalar_storage::ScalarCell::Local))
    }

    pub(crate) fn primitive_cell_mut(
        &mut self,
        home: &StructuralRuntimePlace,
    ) -> Result<Option<&mut crate::storage::scalar_storage::ScalarCell>, TerminalInterpretError>
    {
        if !self.structural_primitive_storage.contains_key(home) {
            let Some(scalar) = self
                .array_initialization
                .zero_primitive(&self.structural_types(), home)?
            else {
                return Ok(None);
            };
            self.structural_primitive_storage.insert_cell(
                home.clone(),
                crate::storage::scalar_storage::ScalarCell::Local(scalar),
            )?;
        }
        Ok(self.structural_primitive_storage.get_mut(home))
    }

    pub(crate) fn scalar_field_contents(
        &self,
        field: &StructuralScalarRuntimeField,
    ) -> Result<Option<TerminalScalarValue>, TerminalInterpretError> {
        if let Some(cell) = self.structural_scalar_fields.get(field) {
            return cell.read().map(Some);
        }
        self.array_initialization
            .zero_element_field(&self.structural_types(), &self.structural_cases, field)?
            .map(|scalar| TerminalScalarValue::zero(scalar).ok_or(malformed()))
            .transpose()
    }

    pub(crate) fn scalar_field_cell(
        &self,
        field: &StructuralScalarRuntimeField,
    ) -> Result<Option<crate::storage::scalar_storage::ScalarCell>, TerminalInterpretError> {
        use crate::storage::scalar_storage::ScalarCell;
        if let Some(cell) = self.structural_scalar_fields.get(field) {
            return Ok(Some(cell.clone()));
        }
        self.array_initialization
            .zero_element_field(&self.structural_types(), &self.structural_cases, field)?
            .map(|scalar| {
                TerminalScalarValue::zero(scalar)
                    .map(ScalarCell::Local)
                    .ok_or(malformed())
            })
            .transpose()
    }

    /// Zeroed array elements have no individual cells until their first write.
    /// Materialize every view of the affected bits before that write occurs.
    pub(crate) fn materialize_zeroed_overlay(
        &mut self,
        field: &StructuralScalarRuntimeField,
    ) -> Result<(), TerminalInterpretError> {
        if self.structural_scalar_fields.contains_key(field)
            || field.namespace != StructuralFieldNamespace::Member
        {
            return Ok(());
        }
        let Some(layouts) = self
            .program
            .target_layouts
            .as_ref()
            .map(|layouts| &layouts.overlay_fields)
            .filter(|layouts| !layouts.is_empty())
        else {
            return Ok(());
        };
        let Some(owner) = self
            .array_initialization
            .zero_element_type(&self.structural_types(), &field.parent)?
        else {
            return Ok(());
        };
        if let Some(group) = layouts.group(owner, field.field) {
            for view in group {
                let key = StructuralScalarRuntimeField::member(field.parent.clone(), view.field);
                if !self.structural_scalar_fields.contains_key(&key) {
                    self.structural_scalar_fields.insert(
                        key,
                        TerminalScalarValue::zero(view.scalar).ok_or(malformed())?,
                    )?;
                }
            }
            self.structural_scalar_fields
                .bind_overlay_group(field, group)?;
        }
        Ok(())
    }

    pub(crate) fn scalar_field_cell_mut(
        &mut self,
        field: &StructuralScalarRuntimeField,
    ) -> Result<Option<&mut crate::storage::scalar_storage::ScalarCell>, TerminalInterpretError>
    {
        if !self.ensure_scalar_field_cell(field)? {
            return Ok(None);
        }
        Ok(self.structural_scalar_fields.get_mut(field))
    }

    pub(crate) fn ensure_scalar_field_cell(
        &mut self,
        field: &StructuralScalarRuntimeField,
    ) -> Result<bool, TerminalInterpretError> {
        self.materialize_zeroed_overlay(field)?;
        if !self.structural_scalar_fields.contains_key(field) {
            let Some(scalar) = self.array_initialization.zero_element_field(
                &self.structural_types(),
                &self.structural_cases,
                field,
            )?
            else {
                return Ok(false);
            };
            let value = TerminalScalarValue::zero(scalar).ok_or(malformed())?;
            self.structural_scalar_fields.insert_cell(
                field.clone(),
                crate::storage::scalar_storage::ScalarCell::Local(value),
            )?;
        }
        Ok(true)
    }

    fn materialize_zeroed_leaves(
        &mut self,
        source: semantic_vocabulary::PlaceId,
        value: &TerminalStructuralValue,
        leaves: &[ZeroedStructuralLeaf],
    ) -> Result<(), TerminalInterpretError> {
        let overlay_fields = self
            .program
            .target_layouts
            .as_ref()
            .map(|layout| &layout.overlay_fields)
            .filter(|fields| !fields.is_empty());
        let mut overlay_groups = Vec::new();
        let mut scalar_batch = Vec::new();
        let mut case_batch = Vec::new();
        let mut byte_array_batch = Vec::new();
        let mut array_scalar_batch = Vec::new();
        let mut byte_field_batch = Vec::new();
        let mut element_view_batch = Vec::new();
        for leaf in leaves {
            let storage_path = || {
                let suffix = crate::boundary::values::structural_storage_path(leaf.path());
                let mut path = Vec::with_capacity(value.path.len() + suffix.len());
                path.extend_from_slice(&value.path);
                path.extend_from_slice(suffix);
                path
            };
            match leaf {
                ZeroedStructuralLeaf::RecordField {
                    path: _,
                    field,
                    scalar_type,
                } => {
                    let parent = StructuralRuntimePlace {
                        opaque_identity: value.opaque_identity,
                        path: storage_path(),
                    };
                    let cell = StructuralScalarRuntimeField::member(parent, *field);
                    if let Some(layouts) = overlay_fields {
                        let parent_type = crate::engine::custody::resolve_structural_path_type(
                            &self.structural_types(),
                            value.structural_type,
                            leaf.path(),
                        )?;
                        if let Some(group) = layouts.group(parent_type, *field)
                            && group.first().is_some_and(|first| first.field == *field)
                        {
                            overlay_groups.push((parent_type, cell.clone()));
                        }
                    }
                    scalar_batch.push((
                        cell,
                        crate::storage::scalar_storage::ScalarCell::Local(
                            TerminalScalarValue::zero(*scalar_type).ok_or(malformed())?,
                        ),
                    ));
                }
                ZeroedStructuralLeaf::EmptyView {
                    field: Some(field),
                    carrier,
                    ..
                } if carrier.byte_sequence_carrier().is_some() => {
                    byte_field_batch.push((
                        StructuralByteSequenceRuntimeField {
                            parent: StructuralRuntimePlace {
                                opaque_identity: value.opaque_identity,
                                path: storage_path(),
                            },
                            namespace: StructuralFieldNamespace::for_carrier(leaf.path()),
                            field: *field,
                        },
                        ByteSequenceBinding::Immutable(ByteSequenceView::new(
                            ByteSequenceStorage::zeroed(0, self.account.as_ref())?,
                        )),
                    ));
                }
                ZeroedStructuralLeaf::EmptyView {
                    field: None,
                    carrier: StructuralFieldType::Structural(ty),
                    ..
                } => {
                    use crate::storage::element_views::{
                        ElementView, immutable_sequence::ImmutableStructuralSequence,
                    };
                    if !matches!(
                        self.structural_declaration(*ty)?.shape,
                        StructuralTypeShape::ElementView {
                            access: None | Some(StructuralAccess::SharedBorrow),
                            ..
                        }
                    ) {
                        return Err(malformed());
                    }
                    let descriptor = TerminalStructuralValue {
                        opaque_identity: value.opaque_identity,
                        structural_type: *ty,
                        qualifications: Vec::new(),
                        projected_qualifications: Vec::new(),
                        path: storage_path(),
                    };
                    let empty = ImmutableStructuralSequence::from_values(
                        0,
                        std::iter::empty(),
                        self.account.as_ref(),
                    )?;
                    element_view_batch.push((
                        StructuralRuntimePlace::from(&descriptor),
                        ElementView::immutable_sequence(empty, descriptor, source),
                    ));
                }
                ZeroedStructuralLeaf::EmptyView { .. } => return Err(malformed()),
                ZeroedStructuralLeaf::CaseField {
                    path: _,
                    field,
                    scalar_type,
                    ..
                } => {
                    let parent = StructuralRuntimePlace {
                        opaque_identity: value.opaque_identity,
                        path: storage_path(),
                    };
                    scalar_batch.push((
                        StructuralScalarRuntimeField::case_payload(parent, *field),
                        crate::storage::scalar_storage::ScalarCell::Local(
                            TerminalScalarValue::zero(*scalar_type).ok_or(malformed())?,
                        ),
                    ));
                }
                ZeroedStructuralLeaf::EmptyScalarArray {
                    structural_type, ..
                } => {
                    self.array_initialization.establish(
                        &self.program.structural_types(),
                        StructuralRuntimePlace {
                            opaque_identity: value.opaque_identity,
                            path: storage_path(),
                        },
                        *structural_type,
                    )?;
                }
                ZeroedStructuralLeaf::ByteArray { length, .. } => {
                    let length = usize::try_from(*length).map_err(|_| malformed())?;
                    let home = StructuralRuntimePlace {
                        opaque_identity: value.opaque_identity,
                        path: storage_path(),
                    };
                    if !self.structural_byte_storage.contains_key(&home) {
                        let array_type =
                            crate::boundary::structural_inputs::byte_arrays::array_path_type(
                                &self.structural_types(),
                                value.structural_type,
                                leaf.path(),
                            )
                            .ok_or(malformed())?;
                        byte_array_batch.push((
                            home,
                            crate::boundary::structural_inputs::byte_arrays::storage::StructuralByteArrayStorage::new(
                                array_type,
                                ByteSequenceView::new(ByteSequenceStorage::zeroed(length, self.account.as_ref())?),
                                self.account.as_ref(),
                            ),
                        ));
                    }
                }
                ZeroedStructuralLeaf::ArrayScalar { scalar_type, .. } => {
                    array_scalar_batch.push((
                        StructuralRuntimePlace {
                            opaque_identity: value.opaque_identity,
                            path: storage_path(),
                        },
                        crate::storage::scalar_storage::ScalarCell::Local(
                            TerminalScalarValue::zero(*scalar_type).ok_or(malformed())?,
                        ),
                    ));
                }
                ZeroedStructuralLeaf::SumSelection {
                    path: _,
                    structural_type,
                    case,
                    ..
                } => {
                    case_batch.push((
                        StructuralRuntimePlace {
                            opaque_identity: value.opaque_identity,
                            path: storage_path(),
                        },
                        StructuralCaseContents {
                            structural_type: *structural_type,
                            case: *case,
                        },
                    ));
                }
            }
        }
        if !byte_field_batch.is_empty() {
            self.structural_byte_sequence_fields
                .extend_batch(byte_field_batch)?;
        }
        if !element_view_batch.is_empty() {
            self.structural_element_view_fields
                .extend_batch(element_view_batch)?;
        }
        if !scalar_batch.is_empty() {
            self.structural_scalar_fields
                .extend_cells_batch(scalar_batch)?;
        }
        if !array_scalar_batch.is_empty() {
            self.structural_primitive_storage
                .extend_cells_batch(array_scalar_batch)?;
        }
        if !case_batch.is_empty() {
            self.structural_cases.extend_batch(case_batch)?;
        }
        if !byte_array_batch.is_empty() {
            if byte_array_batch.len() > 1
                && !byte_array_batch
                    .windows(2)
                    .all(|pair| pair[0].0 < pair[1].0)
            {
                byte_array_batch.sort_by(|left, right| left.0.cmp(&right.0));
                byte_array_batch.dedup_by(|later, earlier| later.0 == earlier.0);
            }
            self.structural_byte_storage
                .extend_batch(byte_array_batch)?;
        }
        for (parent_type, cell) in overlay_groups {
            let group = overlay_fields
                .and_then(|fields| fields.group(parent_type, cell.field))
                .ok_or(malformed())?;
            self.structural_scalar_fields
                .bind_overlay_group(&cell, group)?;
        }
        Ok(())
    }

    pub(crate) fn execute_establish_structural_local(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => EstablishStructuralLocal {});
        let result = operation.result.structural().ok_or(malformed())?;
        let declaration = self
            .structural_declaration(result.structural_type)
            .map_err(
                |_| TerminalInterpretError::VerifiedOperationContractInvalid {
                    reason: "structural local has no declared storage type",
                },
            )?;
        terminal_semantics::validate_vacant_structural_local_declaration(declaration, result)
            .map_err(
                |reason| TerminalInterpretError::VerifiedOperationContractInvalid { reason },
            )?;
        if self.result_place_in_use(result.place) {
            return Err(malformed());
        }
        let mut cursor = self.local_structural_identities.cursor();
        let home = TerminalStructuralValue::minted(
            self.local_structural_identities
                .allocate_staged(&mut cursor)?,
            result.structural_type,
            result.qualifications.to_vec(),
        );
        if result.multiplicity == StructuralMultiplicity::Linear {
            self.linear_homes.insert(result.place, home)?;
        } else {
            self.structural_values.insert(result.place, home)?;
        }
        self.local_structural_identities.commit_cursor(cursor);
        self.track_affine_result(result);
        Ok(OperationFlow::Advance)
    }

    pub(crate) fn execute_establish_trivial_affine_local(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => EstablishTrivialAffineLocal { destination });
        if !matches!(operation.result, terminal_psi::OperationResult::Unit)
            || self.result_place_in_use(destination)
            || self.live_affine_discard_at(destination).is_some()
        {
            return Err(malformed());
        }
        let machine = self.program.verified_machine(self.current_machine)?;
        let Some(terminal_psi::StructuralPlaceDeclaration {
            kind:
                semantic_vocabulary::StructuralPlaceKind::TrivialAffineLocal {
                    structural_type, ..
                },
            ..
        }) = machine.structural_place(destination)
        else {
            return Err(malformed());
        };
        let mut cursor = self.local_structural_identities.cursor();
        let value = TerminalStructuralValue::minted(
            self.local_structural_identities
                .allocate_staged(&mut cursor)?,
            *structural_type,
            Vec::new(),
        );
        self.structural_values.insert(destination, value)?;
        self.local_structural_identities.commit_cursor(cursor);
        self.live_affine_frontier
            .insert(whole_path_discard(destination, *structural_type));
        Ok(OperationFlow::Advance)
    }

    pub(crate) fn execute_establish_record(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => EstablishRecord { ref fields });
        self.establish_record(
            operation.id,
            operation.result.structural().ok_or(malformed())?,
            fields,
        )?;
        Ok(OperationFlow::Advance)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::calls::frames::tests::empty_program;
    use semantic_vocabulary::{OperationId, PlaceId, StructuralTypeId};
    use terminal_psi::{Operation, OperationKind, OperationResult};

    #[test]
    fn trivial_affine_local_rejects_in_use_place_or_live_frontier_without_advancing_cursor() {
        let mut execution = TerminalExecution::start_with_program(
            empty_program(),
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            None,
        )
        .unwrap();
        let place = PlaceId::new(1).unwrap();
        let structural_type = StructuralTypeId::new(1).unwrap();
        let cursor_before = execution.local_structural_identities.cursor();
        execution
            .live_affine_frontier
            .insert(whole_path_discard(place, structural_type));
        let operation = Operation {
            static_reach_binding: None,
            required_contract: None,
            suspension_crossing: None,
            id: OperationId::new(1).unwrap(),
            result: OperationResult::Unit,
            kind: OperationKind::EstablishTrivialAffineLocal { destination: place },
        };
        assert!(matches!(
            execution.execute_establish_trivial_affine_local(&operation),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));
        assert_eq!(
            execution.local_structural_identities.cursor(),
            cursor_before
        );
        assert!(!execution.structural_values.contains_key(&place));
    }
}
