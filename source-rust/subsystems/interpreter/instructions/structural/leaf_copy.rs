// Executes `StructuralLeafCopy` and `StructuralCaseLeafCopy` across bounded byte sequences, representation views, packed scalar arrays, descriptors, and copyable subtrees.

use super::*;

impl TerminalExecution<'_> {
    pub(crate) fn execute_structural_leaf_copy(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let result = operation.result.structural().ok_or(malformed())?;
        if let OperationKind::StructuralLeafCopy { source, path } = &operation.kind
            && path.is_empty()
            && let Some(terminal_psi::StructuralTypeDeclaration {
                shape:
                    StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BoundedOwned { capacity }),
                ..
            }) = self.structural_types().get(&result.structural_type)
        {
            let source_value = self.structural_value(*source)?;
            let bytes = self.byte_sequence_values.require(source)?.immutable()?;
            if result.multiplicity != StructuralMultiplicity::Unrestricted
                || result.structural_type != source_value.structural_type
                || result.qualifications != source_value.qualifications
                || !source_value.path.is_empty()
                || !bytes.matches_descriptor_home(source_value)
                || !result.projected_qualifications.is_empty()
                || !result.qualification_establishments.is_empty()
                || !result.claims.is_empty()
                || self.structural_values.contains_key(&result.place)
                || self.byte_sequence_values.contains_key(&result.place)
                || u64::try_from(bytes.len()).map_or(true, |length| length > *capacity)
                || !terminal_semantics::byte_literal_qualifications_hold_in(
                    self.program.catalogs.types.structural_domains.iter(),
                    result.structural_type,
                    &result.qualifications,
                    bytes.bytes(),
                )
            {
                return Err(malformed());
            }
            let bytes = bytes.clone();
            let mut cursor = self.local_structural_identities.cursor();
            let copied = TerminalStructuralValue::minted(
                self.local_structural_identities
                    .allocate_staged(&mut cursor)?,
                result.structural_type,
                result.qualifications.clone(),
            );
            let mut byte_row = RuntimeRows::from_rows(
                self.account.as_ref(),
                [(
                    result.place,
                    ByteSequenceBinding::Immutable(bytes.owned_snapshot()),
                )],
            )?;
            let mut result_row =
                RuntimeRows::from_rows(self.account.as_ref(), [(result.place, copied)])?;
            self.byte_sequence_values.validate_append(&byte_row)?;
            self.structural_values.validate_append(&result_row)?;
            self.byte_sequence_values.append(&mut byte_row)?;
            self.structural_values.append(&mut result_row)?;
            self.local_structural_identities.commit_cursor(cursor);
            return Ok(OperationFlow::Advance);
        }
        let types = self.structural_types();
        let shared_descriptor = is_copyable_carrier(types, result.structural_type);
        if matches!(operation.kind, OperationKind::StructuralCaseLeafCopy { .. })
            && result.multiplicity != StructuralMultiplicity::Unrestricted
            && !shared_descriptor
        {
            return Err(TerminalInterpretError::AffineProjectionNotRepresentable {
                context: "an affine case payload requires its owned frontier".into(),
            });
        }
        if (result.multiplicity != StructuralMultiplicity::Unrestricted
            && !(result.multiplicity == StructuralMultiplicity::Affine && shared_descriptor))
            || !result.qualification_establishments.is_empty()
            || !result.claims.is_empty()
            || self.structural_values.contains_key(&result.place)
            || self.live_affine_discard_at(result.place).is_some()
        {
            return Err(malformed());
        }
        if let OperationKind::StructuralLeafCopy { source, path } = &operation.kind
            && let [StructuralPathSegment::FixedIndex(index)] = path.as_slice()
            && self
                .element_view_values
                .get(source)
                .is_some_and(|view| view.is_representation())
        {
            return self.copy_representation_element(*source, *index, result);
        }
        let scalar_array_result = types
            .scalar_array_leaf_shape(result.structural_type)
            .is_some();
        let primitive_result = types
            .get(&result.structural_type)
            .is_some_and(|declaration| {
                matches!(declaration.shape, StructuralTypeShape::PrimitiveScalar(_))
            });
        if let OperationKind::StructuralLeafCopy { source, path } = &operation.kind
            && (scalar_array_result || primitive_result)
        {
            let argument = StructuralArgument {
                place: *source,
                path: path.clone(),
                access: StructuralAccess::SharedBorrow,
            };
            let value = if self.scalar_array_values.contains_key(source) {
                ConstructorValue::resolve(self, &argument)?
            } else {
                let declaration = self.structural_declaration(result.structural_type)?;
                let selected = self.resolve_live_projection_with_leaf_type(
                    *source,
                    path,
                    StructuralAccess::SharedBorrow,
                    Some(result.structural_type),
                    |field| field.leaf_copy_type(Some(declaration)),
                )?;
                if scalar_array_result
                    && result.is_unrestricted_plain()
                    && matches!(selected.view_tip,
                        Some(AggregateViewTip::Aggregate { view, .. })
                            if view.structural_type == result.structural_type)
                {
                    let copied = self.scalar_array_snapshot(&argument, result.structural_type)?;
                    self.scalar_array_values.publish(result.place, copied)?;
                    return Ok(OperationFlow::Advance);
                }
                ConstructorValue::Access(selected.value)
            };
            if value.structural_type() == result.structural_type {
                if self.scalar_array_values.contains_key(&result.place) {
                    return Err(malformed());
                }
                if scalar_array_result && result.is_unrestricted_plain() {
                    let mut copied =
                        self.scalar_array_snapshot(&argument, result.structural_type)?;
                    copied.qualifications.clone_from(&result.qualifications);
                    self.scalar_array_values.publish(result.place, copied)?;
                    return Ok(OperationFlow::Advance);
                }
                let mut elements = Vec::new();
                value
                    .visit_scalar_leaves(self, &argument, |_, _, scalar| {
                        elements.push(crate::storage::scalar_storage::ScalarCell::Local(scalar));
                        Ok(())
                    })?
                    .ok_or(malformed())?;
                let mut identity_cursor = self.local_structural_identities.cursor();
                let copied = TerminalStructuralValue {
                    opaque_identity: self
                        .local_structural_identities
                        .allocate_staged(&mut identity_cursor)?,
                    structural_type: result.structural_type,
                    qualifications: result.qualifications.clone(),
                    projected_qualifications: result.projected_qualifications.clone(),
                    path: Vec::new(),
                };
                let mut storage = ConstructorStorage::new(self.account.as_ref());
                storage.stage(
                    self,
                    &argument,
                    &ConstructorValue::PackedScalars {
                        structural_type: value.structural_type(),
                        elements: &elements,
                        qualifications: value.memberships().0.to_vec(),
                        projected_qualifications: value.memberships().1.to_vec(),
                    },
                    &StructuralRuntimePlace::from(&copied),
                    false,
                )?;
                let mut result_row =
                    RuntimeRows::from_rows(self.account.as_ref(), [(result.place, copied)])?;
                self.structural_values.validate_append(&result_row)?;
                storage.publish(self)?;
                self.structural_values.append(&mut result_row)?;
                self.local_structural_identities
                    .commit_cursor(identity_cursor);
                return Ok(OperationFlow::Advance);
            }
        }
        let sites = self.program.package_sites()?;
        let opened = sites.projected_field(self.current_machine, operation.id);
        let (leaf, source, copy_path) = match &operation.kind {
            OperationKind::StructuralLeafCopy { source, path } => {
                let leaf = if let Some(field) = opened {
                    if sites
                        .field_type(self.current_machine, operation.id, field)
                        .and_then(terminal_psi::StructuralFieldType::as_structural)
                        != Some(result.structural_type)
                    {
                        return Err(malformed());
                    }
                    let leaf = self.resolve_live_projection(
                        *source,
                        path,
                        StructuralAccess::SharedBorrow,
                    )?;
                    if self.reference_contract(leaf.structural_type)?.1
                        != StructuralAccess::SharedBorrow
                    {
                        return Err(malformed());
                    }
                    leaf
                } else {
                    self.resolve_live_leaf_copy(*source, path, result.structural_type)?
                        .0
                };
                (leaf, *source, path.clone())
            }
            OperationKind::StructuralCaseLeafCopy { source, path } => {
                let (leaf, projection) = self.case_payload_projection(*source, path)?;
                (leaf, *source, projection)
            }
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
            | OperationKind::MoveStructuralValue { .. }
            | OperationKind::DecomposeStructuralValue { .. }
            | OperationKind::TransformContent { .. }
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
            | OperationKind::BooleanStructuralField { .. }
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
            | OperationKind::AtomicFence { .. } => return Err(malformed()),
        };
        let quotient_adaptation = terminal_semantics::quotients::quotient_copy_adaptation(
            &self.program.catalogs,
            self.program.verified_machine(self.current_machine)?,
            operation,
        )
        .is_some();
        let occurrence_access = copy_path
            .is_empty()
            .then(|| {
                self.element_view_values
                    .get(&source)
                    .map(|descriptor| descriptor.access())
                    .or_else(|| {
                        self.byte_sequence_values
                            .get(&source)
                            .map(|descriptor| descriptor.access())
                    })
            })
            .flatten();
        if leaf.structural_type != result.structural_type
            && opened.is_none()
            && !quotient_adaptation
            && !terminal_semantics::shared_descriptor_copy_matches(
                self.structural_types(),
                leaf.structural_type,
                occurrence_access,
                result.structural_type,
                result.multiplicity,
            )
        {
            return self.byte_carrier_leaf_copy(&leaf, result);
        }
        if result.is_unrestricted_plain() && scalar_array_result {
            return self.copy_scalar_array_payload(
                &StructuralArgument {
                    place: source,
                    path: copy_path,
                    access: StructuralAccess::Owned,
                },
                result,
            );
        }
        let source_place = StructuralRuntimePlace::from(&leaf);
        let result_kind = types
            .get(&result.structural_type)
            .map(|declaration| match &declaration.shape {
                StructuralTypeShape::Reference { .. } => 1u8,
                StructuralTypeShape::ByteSequence(_) => 2u8,
                StructuralTypeShape::ElementView { .. } => 3u8,
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::PrimitiveScalar(_)
                | StructuralTypeShape::Record { .. }
                | StructuralTypeShape::FixedArray { .. }
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. }
                | StructuralTypeShape::AtomicCell(_)
                | StructuralTypeShape::TypeParameter => 0u8,
            })
            .unwrap_or(0u8);
        if result_kind == 1 && !self.reference_referents.contains_key(&source_place) {
            return Err(malformed());
        }
        if result_kind == 2 && self.byte_sequence_values.contains_key(&result.place) {
            return Err(malformed());
        }
        if result_kind == 3 && self.element_view_values.contains_key(&result.place) {
            return Err(malformed());
        }
        if !self.reference_referents.is_empty() {
            for (carrier, _) in self.reference_referents.as_map().range((
                std::ops::Bound::Included(&source_place),
                std::ops::Bound::Unbounded,
            )) {
                if carrier.opaque_identity != source_place.opaque_identity
                    || !carrier.path.starts_with(&source_place.path)
                {
                    break;
                }
                let reference_type = self.actual_storage_type(&leaf, carrier)?;
                if !types.get(&reference_type).is_some_and(|declaration| {
                    matches!(
                        declaration.shape,
                        StructuralTypeShape::Reference {
                            access: StructuralAccess::SharedBorrow,
                            ..
                        }
                    )
                }) {
                    return Err(malformed());
                }
            }
        }
        let mut cursor = self.local_structural_identities.cursor();
        let copied = TerminalStructuralValue {
            opaque_identity: self
                .local_structural_identities
                .allocate_staged(&mut cursor)?,
            structural_type: result.structural_type,
            qualifications: result.qualifications.clone(),
            projected_qualifications: result.projected_qualifications.clone(),
            path: Vec::new(),
        };
        let (byte_row, view_row) = if result_kind == 2 {
            let argument = StructuralArgument {
                place: source,
                path: copy_path,
                access: StructuralAccess::SharedBorrow,
            };
            self.validate_descriptor_borrow(&argument, StructuralAccess::SharedBorrow)?;
            let binding = self.byte_descriptor_binding(&argument, &leaf)?;
            self.byte_descriptor_length(&binding, &leaf)?;
            let bytes = self.reborrow_byte_sequence_binding(
                &binding,
                &leaf,
                StructuralAccess::SharedBorrow,
            )?;
            (
                Some(RuntimeRows::from_rows(
                    self.account.as_ref(),
                    [(result.place, bytes.with_descriptor_home(copied.clone()))],
                )?),
                None,
            )
        } else if result_kind == 3 {
            // Host-backed roots and projected fields keep their descriptor at
            // the same authenticated runtime home. Use the shared resolver
            // rather than assuming a whole source must have a frame binding.
            let argument = StructuralArgument {
                place: source,
                path: copy_path,
                access: StructuralAccess::SharedBorrow,
            };
            let descriptor = self.element_view_argument(&argument, &leaf)?;
            if descriptor.access() != StructuralAccess::SharedBorrow {
                return Err(malformed());
            }
            let descriptor = descriptor.clone().with_descriptor_home(copied.clone());
            (
                None,
                Some(RuntimeRows::from_rows(
                    self.account.as_ref(),
                    [(result.place, descriptor)],
                )?),
            )
        } else {
            (None, None)
        };
        let mut result_row =
            RuntimeRows::from_rows(self.account.as_ref(), [(result.place, copied.clone())])?;
        if let Some(byte_row) = &byte_row {
            self.byte_sequence_values.validate_append(byte_row)?;
        }
        if let Some(view_row) = &view_row {
            self.element_view_values.validate_append(view_row)?;
        }
        self.structural_values.validate_append(&result_row)?;
        // Byte-sequence copies already staged their reborrowed binding in
        // `byte_row` above; only non-byte shapes carry subtree rows.
        if result_kind != 2 {
            self.transplant_subtree(&source_place, &StructuralRuntimePlace::from(&copied), false)?;
        }
        if let Some(mut byte_row) = byte_row {
            self.byte_sequence_values.append(&mut byte_row)?;
        }
        if let Some(mut view_row) = view_row {
            self.element_view_values.append(&mut view_row)?;
        }
        self.structural_values.append(&mut result_row)?;
        self.local_structural_identities.commit_cursor(cursor);
        self.track_affine_result(result);
        Ok(OperationFlow::Advance)
    }

    // A representation view has no structural subtree at the requested index.
    // Decode each leaf through the live window before publishing the new home.
    fn copy_representation_element(
        &mut self,
        source: semantic_vocabulary::PlaceId,
        index: u64,
        result: &terminal_psi::StructuralOperationResult,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let argument = StructuralArgument {
            place: source,
            path: Vec::new(),
            access: StructuralAccess::SharedBorrow,
        };
        self.validate_descriptor_borrow(&argument, argument.access)?;
        let descriptor = self.resolve_live_projection(source, &[], argument.access)?;
        let view = self.element_view_argument(&argument, &descriptor)?;
        let index = usize::try_from(index).map_err(|_| malformed())?;
        if !result.is_unrestricted_plain()
            || self.scalar_array_values.contains_key(&result.place)
            || !matches!(self.structural_declaration(descriptor.structural_type)?.shape,
                StructuralTypeShape::ElementView { element, .. } if element == result.structural_type)
        {
            return Err(malformed());
        }
        let types = self.structural_types();
        let leaves = self.representation_element_leaves(view, index)?;
        if let Some((_, count)) = types.scalar_array_leaf_shape(result.structural_type) {
            let packed = crate::storage::scalar_array::PackedScalarArrayValue::collect(
                result.structural_type,
                Vec::new(),
                count,
                leaves.map(|leaf| leaf.map(|(_, value)| value)),
                self.account.as_ref(),
            )?;
            self.scalar_array_values
                .publish_packed(result.place, packed)?;
            return Ok(OperationFlow::Advance);
        }

        let mut cursor = self.local_structural_identities.cursor();
        let copied = TerminalStructuralValue::minted(
            self.local_structural_identities
                .allocate_staged(&mut cursor)?,
            result.structural_type,
            Vec::new(),
        );
        let mut storage = ConstructorStorage::new(self.account.as_ref());
        for leaf in leaves {
            let (path, scalar) = leaf?;
            let mut home = StructuralRuntimePlace {
                opaque_identity: copied.opaque_identity,
                path: path.to_vec(),
            };
            let endpoint = if let Some(field) = terminal_semantics::runtime_structural_field(
                types,
                result.structural_type,
                &home.path,
            ) && field.field_type.scalar_type().is_some()
            {
                if !scalar.satisfies_field(&field.field_type) {
                    return Err(malformed());
                }
                home.path.pop();
                PrimitiveStorageEndpoint::ScalarField(StructuralScalarRuntimeField::member(
                    home, field.id,
                ))
            } else {
                PrimitiveStorageEndpoint::Scalar(home)
            };
            storage.stage_scalar_endpoint(&endpoint, scalar)?;
        }
        let mut result_row =
            RuntimeRows::from_rows(self.account.as_ref(), [(result.place, copied)])?;
        self.structural_values.validate_append(&result_row)?;
        storage.publish(self)?;
        self.structural_values.append(&mut result_row)?;
        self.local_structural_identities.commit_cursor(cursor);
        Ok(OperationFlow::Advance)
    }

    fn copy_scalar_array_payload(
        &mut self,
        source: &StructuralArgument,
        result: &terminal_psi::StructuralOperationResult,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        if result.multiplicity != StructuralMultiplicity::Unrestricted
            || !result.claims.is_empty()
            || !result.qualification_establishments.is_empty()
            || self.scalar_array_values.contains_key(&result.place)
            || self.structural_values.contains_key(&result.place)
        {
            return Err(malformed());
        }
        let mut copied = self.scalar_array_snapshot(source, result.structural_type)?;
        self.validate_scalar_array_qualifications(&copied, &result.qualifications)?;
        copied.qualifications = result.qualifications.clone();
        copied.projected_qualifications = result.projected_qualifications.clone();
        self.scalar_array_values.publish(result.place, copied)?;
        Ok(OperationFlow::Advance)
    }
}
