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
            self.publish_immutable_bytes(
                result.place,
                result.structural_type,
                result.qualifications.to_vec(),
                bytes.owned_snapshot(),
            )?;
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
            && let [StructuralPathSegment::FixedIndex(index), suffix @ ..] = path.as_slice()
            && result.is_unrestricted_plain()
            && self.is_representation_element_view(*source)
        {
            return self.copy_representation_element(*source, *index, suffix, result);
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
                path: (path.clone()).into(),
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
                    copied.qualifications = result.qualifications.to_vec();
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
                    qualifications: result.qualifications.to_vec(),
                    projected_qualifications: result.projected_qualifications.to_vec(),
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
                let mut result_row = crate::storage::runtime_rows::DensePlaceRows::from_rows_local(
                    self.local_account.as_ref(),
                    [(result.place, copied)],
                )?;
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
        let (leaf, source, copy_path, byte_region) = match &operation.kind {
            OperationKind::StructuralLeafCopy { source, path } => {
                let (leaf, byte_region) = if let Some(field) = opened {
                    if sites
                        .field_type(self.current_machine, operation.id, field)
                        .and_then(terminal_psi::StructuralFieldType::as_structural)
                        != Some(result.structural_type)
                    {
                        return Err(malformed());
                    }
                    let projection = self.resolve_live_storage_projection(
                        *source,
                        path,
                        StructuralAccess::SharedBorrow,
                    )?;
                    if self.reference_contract(projection.value.structural_type)?.1
                        != StructuralAccess::SharedBorrow
                    {
                        return Err(malformed());
                    }
                    (projection.value, projection.byte_region)
                } else {
                    self.resolve_live_leaf_copy(*source, path, result.structural_type)?
                };
                (leaf, *source, path.clone(), byte_region)
            }
            OperationKind::StructuralCaseLeafCopy { source, path } => {
                let (leaf, projection) = self.case_payload_projection(*source, path)?;
                (leaf, *source, projection, None)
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
                    path: (copy_path).into(),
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
        if result_kind == 0
            && let Some(region) = &byte_region
            && terminal_semantics::representation_element_layout(
                self.program.catalogs.types.structural_types.iter(),
                result.structural_type,
            )
            .is_some()
        {
            return self.copy_byte_region_value(source, &leaf, region, result);
        }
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
            qualifications: result.qualifications.to_vec(),
            projected_qualifications: result.projected_qualifications.to_vec(),
            path: Vec::new(),
        };
        let (byte_row, view_row) = if result_kind == 2 {
            let argument = StructuralArgument {
                place: source,
                path: (copy_path).into(),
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
                Some(crate::storage::runtime_rows::DensePlaceRows::from_rows(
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
                path: (copy_path).into(),
                access: StructuralAccess::SharedBorrow,
            };
            let descriptor = self.element_view_argument(&argument, &leaf)?;
            if descriptor.access() != StructuralAccess::SharedBorrow {
                return Err(malformed());
            }
            let descriptor = descriptor.clone().with_descriptor_home(copied.clone());
            (
                None,
                Some(crate::storage::runtime_rows::DensePlaceRows::from_rows(
                    self.account.as_ref(),
                    [(result.place, descriptor)],
                )?),
            )
        } else {
            (None, None)
        };
        let mut result_row = crate::storage::runtime_rows::DensePlaceRows::from_rows_local(
            self.local_account.as_ref(),
            [(result.place, copied.clone())],
        )?;
        if let Some(byte_row) = &byte_row {
            self.byte_sequence_values.validate_append(byte_row)?;
        }
        if let Some(view_row) = &view_row {
            self.element_view_values.validate_append(view_row)?;
        }
        self.structural_values.validate_append(&result_row)?;
        // Byte-sequence and element-view copies already staged their
        // descriptor binding above; neither carries subtree storage rows.
        if result_kind != 2 && result_kind != 3 {
            if let Some(region) = &byte_region {
                let bytes = self.read_reference_byte_region_bytes(region)?;
                let storage = crate::memory::providers::value_image::decoding::restore_structure(
                    self,
                    None,
                    result.structural_type,
                    &bytes,
                    StructuralRuntimePlace::from(&copied),
                )?;
                storage.publish(self)?;
            } else {
                self.transplant_subtree(
                    &source_place,
                    &StructuralRuntimePlace::from(&copied),
                    false,
                )?;
            }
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

    fn is_representation_element_view(&self, source: semantic_vocabulary::PlaceId) -> bool {
        if let Some(view) = self.element_view_values.get(&source) {
            return view.is_representation();
        }
        // `StoreStructuralField` moves a view local's descriptor from
        // `element_view_values` into `structural_element_view_fields`, and
        // borrowed descriptors can reside in a caller frame.
        self.structural_values
            .get(&source)
            .filter(|descriptor| {
                matches!(
                    self.structural_types()
                        .get(&descriptor.structural_type)
                        .map(|row| &row.shape),
                    Some(StructuralTypeShape::ElementView { .. })
                )
            })
            .and_then(|descriptor| self.element_view_at_resolved_home(descriptor).ok())
            .is_some_and(crate::storage::element_views::ElementView::is_representation)
    }

    // Decodes a copyable record or nested projection backed by a live
    // `ReferenceByteRegion` (such as a projected field of a representation
    // slice element or a borrow of one) into a fresh structural home.
    fn copy_byte_region_value(
        &mut self,
        source: semantic_vocabulary::PlaceId,
        leaf: &TerminalStructuralValue,
        region: &crate::storage::reference::ReferenceByteRegion,
        result: &terminal_psi::StructuralOperationResult,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let layout = terminal_semantics::representation_element_layout(
            self.program.catalogs.types.structural_types.iter(),
            result.structural_type,
        )
        .ok_or(malformed())?;
        let mut decoded = Vec::with_capacity(layout.leaves.len());
        for leaf_spec in &layout.leaves {
            let (storage, actual) =
                self.captured_byte_region_access(leaf, region, &leaf_spec.path)?;
            let scalar =
                self.read_primitive_storage(source, storage, actual, leaf_spec.scalar_type, true)?;
            decoded.push(Ok((leaf_spec.path.as_slice(), scalar)));
        }
        self.publish_decoded_representation_leaves(result, decoded, true)
    }

    // A representation view has no structural subtree at the requested index.
    // Decode each leaf through the live window before publishing the new home.
    fn copy_representation_element(
        &mut self,
        source: semantic_vocabulary::PlaceId,
        index: u64,
        suffix: &[StructuralPathSegment],
        result: &terminal_psi::StructuralOperationResult,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let argument = StructuralArgument {
            place: source,
            path: terminal_psi::ThinList::new(),
            access: StructuralAccess::SharedBorrow,
        };
        self.validate_descriptor_borrow(&argument, argument.access)?;
        let descriptor = self.resolve_live_projection(source, &[], argument.access)?;
        let view = self.element_view_argument(&argument, &descriptor)?;
        let index = usize::try_from(index).map_err(|_| malformed())?;
        let types = self.structural_types();
        let StructuralTypeShape::ElementView { element, .. } = self
            .structural_declaration(descriptor.structural_type)?
            .shape
        else {
            return Err(malformed());
        };
        let selected_type = terminal_semantics::runtime_structural_path_tip(types, element, suffix)
            .map(|declaration| declaration.id);
        if !result.is_unrestricted_plain()
            || self.scalar_array_values.contains_key(&result.place)
            || selected_type != Some(result.structural_type)
        {
            return Err(malformed());
        }
        let leaves = self.representation_element_leaves(view, index)?;
        if let Some((_, count)) = types.scalar_array_leaf_shape(result.structural_type) {
            let mut filtered = Vec::new();
            for leaf in leaves {
                let (path, scalar) = leaf?;
                if path.strip_prefix(suffix).is_some() {
                    filtered.push(Ok(scalar));
                }
            }
            let packed = crate::storage::scalar_array::PackedScalarArrayValue::collect(
                result.structural_type,
                Vec::new(),
                count,
                filtered,
                self.account.as_ref(),
            )?;
            self.scalar_array_values
                .publish_packed(result.place, packed)?;
            return Ok(OperationFlow::Advance);
        }
        let mut decoded = Vec::new();
        for leaf in leaves {
            let (path, scalar) = leaf?;
            let Some(relative) = path.strip_prefix(suffix) else {
                continue;
            };
            decoded.push((relative.to_vec(), scalar));
        }
        self.publish_decoded_representation_leaves(
            result,
            decoded
                .iter()
                .map(|(path, scalar)| Ok((path.as_slice(), scalar.clone()))),
            false,
        )
    }

    fn publish_decoded_representation_leaves<'a>(
        &mut self,
        result: &terminal_psi::StructuralOperationResult,
        leaves: impl IntoIterator<
            Item = Result<
                (&'a [StructuralPathSegment], TerminalScalarValue),
                TerminalInterpretError,
            >,
        >,
        preserve_qualifications: bool,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let types = self.structural_types();
        let mut cursor = self.local_structural_identities.cursor();
        let copied = if preserve_qualifications {
            TerminalStructuralValue {
                opaque_identity: self
                    .local_structural_identities
                    .allocate_staged(&mut cursor)?,
                structural_type: result.structural_type,
                qualifications: result.qualifications.to_vec(),
                projected_qualifications: result.projected_qualifications.to_vec(),
                path: Vec::new(),
            }
        } else {
            TerminalStructuralValue::minted(
                self.local_structural_identities
                    .allocate_staged(&mut cursor)?,
                result.structural_type,
                Vec::new(),
            )
        };
        let mut storage = ConstructorStorage::new(self.account.as_ref());
        let mut byte_arrays: Vec<(
            Vec<StructuralPathSegment>,
            StructuralTypeId,
            Vec<Option<TerminalScalarValue>>,
        )> = Vec::new();
        for leaf in leaves {
            let (path, scalar) = leaf?;
            if let Some((StructuralPathSegment::FixedIndex(index), parent_path)) = path.split_last()
                && let Some(parent_decl) = terminal_semantics::runtime_structural_path_tip(
                    types,
                    result.structural_type,
                    parent_path,
                )
                && let Some(byte_len) =
                    crate::boundary::structural_inputs::byte_arrays::byte_array_length(
                        &types,
                        parent_decl.id,
                    )
            {
                let length = usize::try_from(byte_len).map_err(|_| malformed())?;
                let element_index = usize::try_from(*index).map_err(|_| malformed())?;
                if element_index >= length {
                    return Err(malformed());
                }
                let slots = if let Some((_, _, existing)) = byte_arrays
                    .last_mut()
                    .filter(|(existing_path, _, _)| existing_path.as_slice() == parent_path)
                {
                    existing
                } else if let Some((_, _, existing)) = byte_arrays
                    .iter_mut()
                    .find(|(existing_path, _, _)| existing_path.as_slice() == parent_path)
                {
                    existing
                } else {
                    byte_arrays.push((parent_path.to_vec(), parent_decl.id, vec![None; length]));
                    &mut byte_arrays.last_mut().expect("pushed byte array").2
                };
                if slots[element_index].is_some() {
                    return Err(malformed());
                }
                slots[element_index] = Some(scalar);
                continue;
            }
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
        for (parent_path, array_type, slots) in byte_arrays {
            let values: Vec<TerminalScalarValue> = slots
                .into_iter()
                .collect::<Option<Vec<_>>>()
                .ok_or(malformed())?;
            let home = StructuralRuntimePlace {
                opaque_identity: copied.opaque_identity,
                path: parent_path,
            };
            storage.stage_array(self, array_type, &values, &home)?;
        }
        let mut result_row = crate::storage::runtime_rows::DensePlaceRows::from_rows_local(
            self.local_account.as_ref(),
            [(result.place, copied)],
        )?;
        self.structural_values.validate_append(&result_row)?;
        storage.publish(self)?;
        self.structural_values.append(&mut result_row)?;
        self.local_structural_identities.commit_cursor(cursor);
        if preserve_qualifications {
            self.track_affine_result(result);
        }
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
        copied.qualifications = result.qualifications.to_vec();
        copied.projected_qualifications = result.projected_qualifications.to_vec();
        self.scalar_array_values.publish(result.place, copied)?;
        Ok(OperationFlow::Advance)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::calls::frames::tests::empty_program;
    use crate::storage::element_views::ElementView;
    use crate::storage::element_views::representation::RepresentationView;
    use crate::storage_providers::{ProviderStorageSlot, backing::ProviderBytes};
    use semantic_vocabulary::{
        IntegerSign, IntegerType, IntegerValue, OperationId, PlaceId, ScalarType, StructuralFieldId,
    };
    use std::sync::Arc;
    use terminal_psi::{
        BindingRelevance, StructuralFieldDeclaration, StructuralOperationResult,
        StructuralRecordStorage, StructuralTypeDeclaration, TerminalIdentityIndex,
    };

    fn ty(id: u64) -> StructuralTypeId {
        StructuralTypeId::new(id).unwrap()
    }

    fn decl(id: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            requires: Vec::new(),
            quotient_carrier: None,
            id: ty(id),
            identity: TerminalIdentityIndex(id as u32),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
        }
    }

    fn field(id: u64, field_type: StructuralFieldType) -> StructuralFieldDeclaration {
        StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: None,
            id: StructuralFieldId::new(id).unwrap(),
            identity: TerminalIdentityIndex(id as u32),
            relevance: BindingRelevance::Relevant,
            field_type,
            storage: None,
        }
    }

    #[test]
    fn representation_view_in_structural_fields_copies_whole_element_and_nested_projection() {
        let u64_ty = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let u64_scalar = ScalarType::Integer(u64_ty);
        let inner = ty(1);
        let outer = ty(2);
        let view_type = ty(3);

        let mut program = empty_program();
        let module = Arc::get_mut(&mut program).unwrap().fixture_module_mut();
        module.types.structural_types = vec![
            decl(
                1,
                StructuralTypeShape::Record {
                    fields: vec![
                        field(1, StructuralFieldType::Scalar(u64_scalar)),
                        field(2, StructuralFieldType::Scalar(u64_scalar)),
                    ],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            decl(
                2,
                StructuralTypeShape::Record {
                    fields: vec![
                        field(3, StructuralFieldType::Scalar(u64_scalar)),
                        field(4, StructuralFieldType::Structural(inner)),
                    ],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            decl(
                3,
                StructuralTypeShape::ElementView {
                    element: outer,
                    access: Some(StructuralAccess::MutableBorrow),
                },
            ),
        ];

        let mut execution = TerminalExecution::start_with_program(
            program,
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            None,
        )
        .unwrap();

        let layout = terminal_semantics::representation_element_layout(
            execution.program.catalogs.types.structural_types.iter(),
            outer,
        )
        .expect("outer record must have a representation layout");
        let mut raw = Vec::new();
        raw.extend_from_slice(&11u64.to_le_bytes());
        raw.extend_from_slice(&77u64.to_le_bytes());
        raw.extend_from_slice(&99u64.to_le_bytes());
        assert_eq!(raw.len(), usize::try_from(layout.size).unwrap());
        let allocation =
            execution
                .provider_storage
                .allocations
                .insert(ProviderStorageSlot::CoreBacking {
                    bytes: ProviderBytes::Owned(raw),
                });
        let rep = RepresentationView::of_provider_bytes(allocation, 0, 24, layout).unwrap();

        let source_place = PlaceId::new(1).unwrap();
        let source_id = execution.local_structural_identities.allocate().unwrap();
        let descriptor = TerminalStructuralValue::minted(source_id, view_type, Vec::new());
        let view = ElementView::representation(
            rep,
            descriptor.clone(),
            StructuralAccess::MutableBorrow,
            source_place,
        );
        execution
            .structural_values
            .insert(source_place, descriptor.clone())
            .unwrap();
        execution
            .live_affine_frontier
            .insert(terminal_psi::StructuralAffineDiscard {
                place: source_place,
                path: Vec::new(),
                structural_type: view_type,
            });
        // Store the descriptor in `structural_element_view_fields` (as
        // `StoreStructuralField` does for local view bindings), not in
        // `element_view_values`.
        execution
            .structural_element_view_fields
            .insert(StructuralRuntimePlace::from(&descriptor), view)
            .unwrap();

        // 1) Whole-element copy: `let row: Outer = view[0];`
        let whole_place = PlaceId::new(2).unwrap();
        let whole_op = terminal_psi::Operation::unsuspended(
            OperationId::new(1).unwrap(),
            terminal_psi::OperationResult::Structural(terminal_psi::SlabItem::new(
                StructuralOperationResult {
                    place: whole_place,
                    structural_type: outer,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    qualifications: Vec::new().into(),
                    projected_qualifications: Vec::new().into(),
                    additional_input_qualifications: Vec::new().into(),
                    qualification_establishments: Vec::new().into(),
                    claims: Vec::new().into(),
                },
            )),
            OperationKind::StructuralLeafCopy {
                source: source_place,
                path: vec![StructuralPathSegment::FixedIndex(0)],
            },
        );
        execution.execute_structural_leaf_copy(&whole_op).unwrap();
        let whole_root =
            StructuralRuntimePlace::from(execution.structural_value(whole_place).unwrap());
        let assert_u64 = |home: StructuralRuntimePlace, field_id: u64, expected: u128| {
            let cell = execution
                .structural_scalar_fields
                .get(&StructuralScalarRuntimeField::member(
                    home,
                    StructuralFieldId::new(field_id).unwrap(),
                ))
                .expect("decoded scalar field must be populated");
            assert_eq!(
                cell.read().unwrap(),
                TerminalScalarValue::Integer {
                    scalar_type: u64_ty,
                    value: IntegerValue::Unsigned(expected),
                }
            );
        };
        assert_u64(whole_root.clone(), 3, 11);
        let mut nested_root = whole_root;
        nested_root
            .path
            .push(StructuralPathSegment::Field(TerminalIdentityIndex(4)));
        assert_u64(nested_root.clone(), 1, 77);
        assert_u64(nested_root, 2, 99);

        // 2) Projected nested record copy: `let sub: Inner = view[0].inner;`
        let projected_place = PlaceId::new(3).unwrap();
        let projected_op = terminal_psi::Operation::unsuspended(
            OperationId::new(2).unwrap(),
            terminal_psi::OperationResult::Structural(terminal_psi::SlabItem::new(
                StructuralOperationResult {
                    place: projected_place,
                    structural_type: inner,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    qualifications: Vec::new().into(),
                    projected_qualifications: Vec::new().into(),
                    additional_input_qualifications: Vec::new().into(),
                    qualification_establishments: Vec::new().into(),
                    claims: Vec::new().into(),
                },
            )),
            OperationKind::StructuralLeafCopy {
                source: source_place,
                path: vec![
                    StructuralPathSegment::FixedIndex(0),
                    StructuralPathSegment::Field(TerminalIdentityIndex(4)),
                ],
            },
        );
        execution
            .execute_structural_leaf_copy(&projected_op)
            .unwrap();
        let projected_root =
            StructuralRuntimePlace::from(execution.structural_value(projected_place).unwrap());
        let assert_proj = |field_id: u64, expected: u128| {
            let cell = execution
                .structural_scalar_fields
                .get(&StructuralScalarRuntimeField::member(
                    projected_root.clone(),
                    StructuralFieldId::new(field_id).unwrap(),
                ))
                .expect("projected byte-region field must be populated");
            assert_eq!(
                cell.read().unwrap(),
                TerminalScalarValue::Integer {
                    scalar_type: u64_ty,
                    value: IntegerValue::Unsigned(expected),
                }
            );
        };
        assert_proj(1, 77);
        assert_proj(2, 99);
    }

    #[test]
    fn representation_record_copy_stages_embedded_byte_arrays_in_byte_storage() {
        let u8_ty = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let u8_struct = ty(1);
        let byte_array = ty(2);
        let record = ty(3);
        let view_type = ty(4);

        let mut program = empty_program();
        let module = Arc::get_mut(&mut program).unwrap().fixture_module_mut();
        module.types.structural_types = vec![
            decl(
                1,
                StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(u8_ty)),
            ),
            decl(
                2,
                StructuralTypeShape::FixedArray {
                    element: u8_struct,
                    length: terminal_psi::ArrayExtent::Literal(4),
                },
            ),
            decl(
                3,
                StructuralTypeShape::Record {
                    storage: StructuralRecordStorage::Packed,
                    fields: vec![field(10, StructuralFieldType::Structural(byte_array))],
                },
            ),
            decl(
                4,
                StructuralTypeShape::ElementView {
                    element: record,
                    access: Some(StructuralAccess::SharedBorrow),
                },
            ),
        ];
        let mut execution = TerminalExecution::start_with_program(
            program,
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            None,
        )
        .unwrap();
        let allocation =
            execution
                .provider_storage
                .allocations
                .insert(ProviderStorageSlot::CoreBacking {
                    bytes: ProviderBytes::Owned(vec![11, 22, 33, 44]),
                });
        let layout =
            terminal_semantics::representation_element_layout(execution.structural_types(), record)
                .unwrap();
        let source_place = PlaceId::new(1).unwrap();
        let source_id = execution.local_structural_identities.allocate().unwrap();
        let source_desc = TerminalStructuralValue::minted(source_id, view_type, Vec::new());
        let rep = RepresentationView::of_provider_bytes(allocation, 0, 4, layout).unwrap();
        let view = ElementView::representation(
            rep,
            source_desc.clone(),
            StructuralAccess::SharedBorrow,
            source_place,
        );
        execution
            .structural_values
            .insert(source_place, source_desc)
            .unwrap();
        execution
            .live_affine_frontier
            .insert(terminal_psi::StructuralAffineDiscard {
                place: source_place,
                path: Vec::new(),
                structural_type: view_type,
            });
        execution
            .element_view_values
            .insert(source_place, view)
            .unwrap();

        let copied_place = PlaceId::new(2).unwrap();
        let operation = terminal_psi::Operation::unsuspended(
            OperationId::new(1).unwrap(),
            terminal_psi::OperationResult::Structural(terminal_psi::SlabItem::new(
                StructuralOperationResult {
                    place: copied_place,
                    structural_type: record,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    qualifications: Vec::new().into(),
                    projected_qualifications: Vec::new().into(),
                    additional_input_qualifications: Vec::new().into(),
                    qualification_establishments: Vec::new().into(),
                    claims: Vec::new().into(),
                },
            )),
            OperationKind::StructuralLeafCopy {
                source: source_place,
                path: vec![StructuralPathSegment::FixedIndex(0)],
            },
        );
        execution.execute_structural_leaf_copy(&operation).unwrap();

        let mut array_home =
            StructuralRuntimePlace::from(execution.structural_value(copied_place).unwrap());
        array_home
            .path
            .push(StructuralPathSegment::Field(TerminalIdentityIndex(10)));
        let stored = execution
            .structural_byte_storage
            .get(&array_home)
            .expect("embedded [u8; 4] must be staged in structural_byte_storage");
        assert_eq!(stored.len(), 4);
        assert_eq!(stored.read(0).unwrap(), 11);
        assert_eq!(stored.read(1).unwrap(), 22);
        assert_eq!(stored.read(2).unwrap(), 33);
        assert_eq!(stored.read(3).unwrap(), 44);
    }
}
