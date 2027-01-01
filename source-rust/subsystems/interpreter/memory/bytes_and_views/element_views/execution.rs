// Operation execution for establishing, reading, writing, measuring, subslicing, and fixed-array borrowing of `ElementView` descriptors.

use super::*;

impl TerminalExecution<'_> {
    pub(crate) fn element_view_argument(
        &self,
        argument: &terminal_psi::StructuralArgument,
        resolved: &TerminalStructuralValue,
    ) -> Result<&ElementView, TerminalInterpretError> {
        if argument.path.is_empty()
            && let Some(view) = self.element_view_values.get(&argument.place)
        {
            return if self
                .structural_values
                .get(&argument.place)
                .is_some_and(|home| view.matches_bound_descriptor_home(home, resolved))
            {
                Ok(view)
            } else {
                Err(malformed())
            };
        }
        self.element_view_at_resolved_home(resolved)
    }

    pub(crate) fn element_view_at_resolved_home(
        &self,
        resolved: &TerminalStructuralValue,
    ) -> Result<&ElementView, TerminalInterpretError> {
        self.structural_element_view_fields
            .get(&crate::boundary::values::StructuralRuntimePlace::from(
                resolved,
            ))
            .filter(|view| view.matches_descriptor_home(resolved))
            .or_else(|| match (&self.returned_element_view, &self.result) {
                (Some(view), Some(crate::TerminalExecutionResult::Structural(returned)))
                    if view.matches_bound_descriptor_home(&returned.value, resolved) =>
                {
                    Some(view)
                }
                _ => None,
            })
            .or_else(|| {
                self.element_view_values.iter().find_map(|(place, view)| {
                    self.structural_values
                        .get(place)
                        .filter(|home| view.matches_bound_descriptor_home(home, resolved))
                        .map(|_| view)
                })
            })
            .or_else(|| {
                self.call_stack.values().find_map(|frame| {
                    frame.element_view_values.iter().find_map(|(place, view)| {
                        frame
                            .structural_values
                            .get(place)
                            .filter(|home| view.matches_bound_descriptor_home(home, resolved))
                            .map(|_| view)
                    })
                })
            })
            .ok_or(malformed())
    }

    pub(crate) fn prepare_resident_window(
        &mut self,
        view: &ElementView,
    ) -> Result<(), TerminalInterpretError> {
        if let ElementViewBacking::ProviderElements(elements) = &view.backing {
            for position in view.window.clone() {
                self.materialize_resident_element(elements.clone(), position)?;
            }
        }
        Ok(())
    }

    // Host cursors observe completed results and borrowed entry storage with
    // shared access. Only windows exposed to them need fully addressable rows.
    pub(crate) fn prepare_observable_views(
        &mut self,
        result: Option<&crate::TerminalExecutionResult>,
        returned: Option<&ElementView>,
    ) -> Result<(), TerminalInterpretError> {
        if let Some(view) = returned {
            self.prepare_resident_window(view)?;
        }
        if !self.core_residents.has_elements() {
            return Ok(());
        }
        let root = match result {
            Some(crate::TerminalExecutionResult::Structural(returned)) => Some(&returned.value),
            _ => None,
        };
        if root.is_none() && self.borrowed_entry_storage.is_empty() {
            return Ok(());
        }
        let views = self
            .structural_element_view_fields
            .iter()
            .filter_map(|(home, view)| {
                if !matches!(view.backing, ElementViewBacking::ProviderElements(_)) {
                    return None;
                }
                let contains = |value: &TerminalStructuralValue| {
                    home.opaque_identity == value.opaque_identity
                        && home.path.starts_with(&value.path)
                };
                (root.is_some_and(contains)
                    || self
                        .borrowed_entry_storage
                        .iter()
                        .any(|(_, _, value)| contains(value)))
                .then(|| view.clone())
            })
            .collect::<Vec<_>>();
        for view in views {
            self.prepare_resident_window(&view)?;
        }
        Ok(())
    }

    // Drop unrestricted byte/element views while keeping affine or claimed places live,
    // recording retired structural homes so dangling-reference checks can still identify them.
    pub(crate) fn retire_unrestricted_views(&mut self) {
        let retired = self
            .byte_sequence_values
            .keys()
            .chain(self.element_view_values.keys())
            .copied()
            .filter(|place| {
                !self.live_affine_discard_at(*place).is_some()
                    && !crate::engine::custody::place_is_claimed(&self.live_claims, *place)
            })
            .collect::<Vec<_>>();
        for place in retired {
            if let Some(retired) = self.structural_values.remove(&place) {
                let origin = self
                    .reference_referents
                    .get(&crate::boundary::values::StructuralRuntimePlace::from(
                        &retired,
                    ))
                    .cloned();
                self.record_retired_structural_home(place, retired, origin);
            }
            self.byte_sequence_values.remove(&place);
            self.element_view_values.remove(&place);
        }
    }

    pub(crate) fn execute_establish_element_view(
        &mut self,
        operation: &Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let (destination, source, element, region, access, multiplicity) = match &operation.kind {
            OperationKind::EstablishElementView {
                destination,
                source,
                element,
                region,
            } => (
                *destination,
                source,
                *element,
                *region,
                StructuralAccess::SharedBorrow,
                StructuralMultiplicity::Unrestricted,
            ),
            OperationKind::EstablishMutableElementView {
                destination,
                source,
                element,
                region,
            } => (
                *destination,
                source,
                *element,
                *region,
                StructuralAccess::MutableBorrow,
                StructuralMultiplicity::Affine,
            ),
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
        let Some(result) = operation.result.as_structural() else {
            return Err(malformed().in_reference_formation("element view result carrier"));
        };
        if destination != result.place
            || source.access != access
            || result.multiplicity != multiplicity
            || !result.qualifications.is_empty()
            || result
                .projected_qualifications
                .iter()
                .any(|row| !row.is_element_membership())
            || !result.claims.is_empty()
        {
            return Err(malformed().in_reference_formation("element view result signature"));
        }
        let machine = self.program.verified_machine(self.current_machine)?;
        if !machine.structural_places.iter().any(|place| {
            place.id == result.place
                && place.kind.as_operation_result() == Some((operation.id, result.structural_type))
        }) {
            return Err(malformed().in_reference_formation("element view producer"));
        }
        let element_is_unrestricted_u8 =
            is_unrestricted_unsigned_byte(self.program.structural_declaration(element)?);
        let descriptor = &self
            .program
            .structural_declaration(result.structural_type)?
            .shape;
        match descriptor {
            StructuralTypeShape::ElementView {
                element: view_element,
                ..
            } if *view_element == element => {}
            StructuralTypeShape::ByteSequence(_)
                if descriptor.is_borrowed_byte_carrier() && element_is_unrestricted_u8 => {}
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => {
                return Err(malformed().in_reference_formation("element view descriptor"));
            }
        }
        if self.structural_values.contains_key(&result.place)
            || self.scalar_array_values.contains_key(&result.place)
            || self.byte_sequence_values.contains_key(&result.place)
            || self.element_view_values.contains_key(&result.place)
            || crate::engine::custody::place_is_claimed(&self.live_claims, result.place)
            || self.live_affine_discard_at(result.place).is_some()
        {
            return Err(malformed().in_reference_formation("element view destination already live"));
        }
        let formation_path = &source.path;
        let (backing_path, selected_window) = match source.path.split_last() {
            Some((StructuralPathSegment::FixedRange { start, end }, backing)) => {
                if region != ElementViewRegion::WholeCollection || start > end {
                    return Err(malformed());
                }
                (
                    backing,
                    Some(
                        usize::try_from(*start).map_err(|_| malformed())?
                            ..usize::try_from(*end).map_err(|_| malformed())?,
                    ),
                )
            }
            _ => (source.path.as_slice(), None),
        };
        let backing_source = terminal_psi::StructuralArgument {
            place: source.place,
            path: (backing_path.to_vec()).into(),
            access: source.access,
        };
        let source = &backing_source;
        let root_type = self.live_structural_type(source.place)?;
        let declared_operation = self
            .program
            .machine_body(self.current_machine)
            .and_then(|body| body.operation_by_id(operation.id))
            .ok_or(malformed())?;
        let declared_source = match &declared_operation.kind {
            OperationKind::EstablishElementView { source, .. }
            | OperationKind::EstablishMutableElementView { source, .. } => source,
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
        if declared_source.place != source.place {
            return Err(malformed());
        }
        let declared_backing_path = match declared_source.path.split_last() {
            Some((StructuralPathSegment::FixedRange { .. }, prefix)) => prefix,
            _ => declared_source.path.as_slice(),
        };
        let collection_shape = crate::engine::custody::resolve_structural_path_shape(
            &self.structural_types(),
            root_type,
            declared_backing_path,
        )
        .map_err(|error| error.in_reference_formation("element view source projection"))?;
        if let ElementViewRegion::WholeRepresentation { source_length, .. } = region {
            let source_length = count(&source_length, &self.values)?;
            self.validate_descriptor_borrow(source, StructuralAccess::SharedBorrow)?;
            let terminal_semantics::ElementViewRegionGeometry::WholeRepresentation {
                backing,
                source: source_layout,
                target: target_layout,
            } = terminal_semantics::element_view_shape_region_geometry(
                self.structural_types(),
                &collection_shape,
                element,
                region,
                access,
            )
            .ok_or(malformed())?
            else {
                return Err(malformed());
            };
            let mut cursor = self.local_structural_identities.cursor();
            let captured = match backing.extent {
                terminal_semantics::CollectionExtent::StoredLength => {
                    let selected =
                        self.resolve_live_projection(source.place, &source.path, source.access)?;
                    let view = self.element_view_argument(source, &selected)?;
                    view.subslice(0, view.len(), StructuralAccess::SharedBorrow)
                        .ok_or(malformed())?
                }
                terminal_semantics::CollectionExtent::Fixed(length) => {
                    let CollectionStorage {
                        collection,
                        home,
                        byte_region,
                        ..
                    } = self.element_collection_storage(source)?;
                    if let Some(region) = byte_region {
                        let expected_length = usize::try_from(length).map_err(|_| malformed())?;
                        let representation = self.representation_view_from_byte_region(
                            &region,
                            access,
                            source_layout.clone(),
                        )?;
                        if representation.length != expected_length {
                            return Err(malformed());
                        }
                        ElementView::representation(
                            representation,
                            collection.ok_or(malformed())?,
                            access,
                            source.place,
                        )
                        .detached_descriptor()
                    } else {
                        let collection = match collection {
                            Some(collection) => collection,
                            None => {
                                let (root, _) = self.array_storage_root_staged(
                                    source.place,
                                    &mut cursor,
                                    &mut crate::storage::runtime_rows::DensePlaceRows::new_local(
                                        self.local_account.as_ref(),
                                    ),
                                )?;
                                crate::engine::custody::project_structural_value(
                                    &self.structural_types(),
                                    &root,
                                    &source.path,
                                )?
                            }
                        };
                        ElementView::structural(
                            collection,
                            usize::try_from(length).map_err(|_| malformed())?,
                            access,
                            home,
                            source.place,
                        )
                    }
                }
                terminal_semantics::CollectionExtent::Parameter { .. }
                | terminal_semantics::CollectionExtent::Application(_)
                | terminal_semantics::CollectionExtent::LiveLength { .. } => {
                    return Err(malformed());
                }
            };
            if captured.len() != source_length {
                return Err(malformed());
            }
            let representation =
                self.whole_representation_view(captured, source_layout, target_layout)?;
            let length = representation.length;
            let value = TerminalStructuralValue {
                opaque_identity: self
                    .local_structural_identities
                    .allocate_staged(&mut cursor)?,
                structural_type: result.structural_type,
                qualifications: Vec::new(),
                projected_qualifications: result.projected_qualifications.to_vec(),
                path: Vec::new(),
            };
            let view = ElementView {
                diagnostic_source: source.place,
                backing: ElementViewBacking::Representation(Arc::new(representation)),
                window: 0..length,
                home: None,
                descriptor_home: Some(value.clone()),
                access,
            };
            let (byte_row, view_row) = if descriptor.is_borrowed_byte_view() {
                (
                    Some(crate::storage::runtime_rows::DensePlaceRows::from_rows(
                        self.account.as_ref(),
                        [(
                            result.place,
                            crate::storage::byte_sequences::binding::ByteSequenceBinding::Representation(
                                Arc::new(view),
                            ),
                        )],
                    )?),
                    None,
                )
            } else if matches!(descriptor, StructuralTypeShape::ElementView { .. }) {
                (
                    None,
                    Some(crate::storage::runtime_rows::DensePlaceRows::from_rows(
                        self.account.as_ref(),
                        [(result.place, view)],
                    )?),
                )
            } else {
                return Err(malformed());
            };
            let mut value_row = crate::storage::runtime_rows::DensePlaceRows::from_rows_local(
                self.local_account.as_ref(),
                [(result.place, value)],
            )?;
            if let Some(byte_row) = &byte_row {
                self.byte_sequence_values.validate_append(byte_row)?;
            }
            if let Some(view_row) = &view_row {
                self.element_view_values.validate_append(view_row)?;
            }
            self.structural_values.validate_append(&value_row)?;
            if let Some(mut byte_row) = byte_row {
                self.byte_sequence_values.append(&mut byte_row)?;
            }
            if let Some(mut view_row) = view_row {
                self.element_view_values.append(&mut view_row)?;
            }
            self.structural_values.append(&mut value_row)?;
            self.local_structural_identities.commit_cursor(cursor);
            self.track_affine_result(result);
            return Ok(OperationFlow::Advance);
        }
        let collection = terminal_semantics::element_view_shape_region_geometry(
            self.structural_types(),
            &collection_shape,
            element,
            ElementViewRegion::WholeCollection,
            source.access,
        )
        .and_then(|geometry| match geometry {
            terminal_semantics::ElementViewRegionGeometry::WholeCollection(backing) => {
                Some(backing)
            }
            terminal_semantics::ElementViewRegionGeometry::RepresentationBytes { .. }
            | terminal_semantics::ElementViewRegionGeometry::WholeRepresentation { .. } => None,
        });
        let extent = collection.map(|backing| backing.extent);
        terminal_semantics::collection_view_descriptor(
            descriptor,
            extent,
            region,
            formation_path,
            self.structural_types().get(&element),
        )
        .ok_or_else(|| malformed().in_reference_formation("element view collection descriptor"))?;
        if let Some(window) = &selected_window {
            let StructuralTypeShape::FixedArray {
                element: source_element,
                length: terminal_psi::ArrayExtent::Literal(length),
            } = *collection_shape
            else {
                return Err(malformed());
            };
            if source_element != element
                || !element_is_unrestricted_u8
                || u64::try_from(window.end).map_err(|_| malformed())? > length
            {
                return Err(malformed());
            }
        }
        if let ElementViewRegion::RepresentationBytes { start, end, .. } = region {
            let start = count(&start, &self.values)?;
            let end = count(&end, &self.values)?;
            let mut cursor = self.local_structural_identities.cursor();
            let mut descriptor_value = TerminalStructuralValue {
                opaque_identity: self
                    .local_structural_identities
                    .allocate_staged(&mut cursor)?,
                structural_type: result.structural_type,
                qualifications: Vec::new(),
                projected_qualifications: result.projected_qualifications.to_vec(),
                path: Vec::new(),
            };
            let (byte_row, view_row) = if descriptor.is_borrowed_byte_view() {
                let collection = collection.ok_or(malformed())?;
                let bound = match collection.extent {
                    terminal_semantics::CollectionExtent::Fixed(length) => length,
                    terminal_semantics::CollectionExtent::LiveLength { capacity } => capacity,
                    terminal_semantics::CollectionExtent::StoredLength
                    | terminal_semantics::CollectionExtent::Parameter { .. }
                    | terminal_semantics::CollectionExtent::Application(_) => {
                        return Err(malformed());
                    }
                };
                if start > end || u64::try_from(end).map_err(|_| malformed())? > bound {
                    return Err(malformed());
                }
                let (source_value, binding) = self.establish_byte_array_binding(
                    source,
                    &descriptor_value,
                    &collection,
                    &mut cursor,
                )?;
                let (value, binding) = self.narrow_byte_sequence_binding(
                    &binding,
                    &source_value,
                    start..end,
                    access,
                    descriptor_value,
                )?;
                descriptor_value = value;
                (
                    Some(crate::storage::runtime_rows::DensePlaceRows::from_rows(
                        self.account.as_ref(),
                        [(result.place, binding)],
                    )?),
                    None,
                )
            } else {
                if !matches!(descriptor, StructuralTypeShape::ElementView { .. }) {
                    return Err(malformed());
                }
                let collection_type = crate::engine::custody::resolve_structural_path_type(
                    &self.structural_types(),
                    root_type,
                    &source.path,
                )?;
                let view =
                    self.representation_view(source, collection_type, element, start, end)?;
                let extent = view.length;
                (
                    None,
                    Some(crate::storage::runtime_rows::DensePlaceRows::from_rows(
                        self.account.as_ref(),
                        [(
                            result.place,
                            ElementView {
                                diagnostic_source: source.place,
                                backing: ElementViewBacking::Representation(Arc::new(view)),
                                window: 0..extent,
                                home: None,
                                descriptor_home: None,
                                access,
                            },
                        )],
                    )?),
                )
            };
            let mut value_row = crate::storage::runtime_rows::DensePlaceRows::from_rows_local(
                self.local_account.as_ref(),
                [(result.place, descriptor_value)],
            )?;
            if let Some(byte_row) = &byte_row {
                self.byte_sequence_values.validate_append(byte_row)?;
            }
            if let Some(view_row) = &view_row {
                self.element_view_values.validate_append(view_row)?;
            }
            self.structural_values.validate_append(&value_row)?;
            if let Some(mut byte_row) = byte_row {
                self.byte_sequence_values.append(&mut byte_row)?;
            }
            if let Some(mut view_row) = view_row {
                self.element_view_values.append(&mut view_row)?;
            }
            self.structural_values.append(&mut value_row)?;
            self.local_structural_identities.commit_cursor(cursor);
            self.track_affine_result(result);
            return Ok(OperationFlow::Advance);
        }
        if let StructuralTypeShape::FixedArray {
            element: source_element,
            length: terminal_psi::ArrayExtent::Literal(length),
        } = *collection_shape
            && source_element != element
        {
            if !matches!(descriptor, StructuralTypeShape::ElementView { .. }) {
                return Err(malformed());
            }
            let typed = self.typed_element_view(source, source_element, element)?;
            let extent = usize::try_from(length).map_err(|_| malformed())?;
            let mut cursor = self.local_structural_identities.cursor();
            let descriptor_value = TerminalStructuralValue {
                opaque_identity: self
                    .local_structural_identities
                    .allocate_staged(&mut cursor)?,
                structural_type: result.structural_type,
                qualifications: Vec::new(),
                projected_qualifications: result.projected_qualifications.to_vec(),
                path: Vec::new(),
            };
            let mut view_row = crate::storage::runtime_rows::DensePlaceRows::from_rows(
                self.account.as_ref(),
                [(
                    result.place,
                    ElementView {
                        diagnostic_source: source.place,
                        backing: ElementViewBacking::Typed(Arc::new(typed)),
                        window: 0..extent,
                        home: None,
                        descriptor_home: None,
                        access,
                    },
                )],
            )?;
            let mut value_row = crate::storage::runtime_rows::DensePlaceRows::from_rows_local(
                self.local_account.as_ref(),
                [(result.place, descriptor_value)],
            )?;
            self.element_view_values.validate_append(&view_row)?;
            self.structural_values.validate_append(&value_row)?;
            self.element_view_values.append(&mut view_row)?;
            self.structural_values.append(&mut value_row)?;
            self.local_structural_identities.commit_cursor(cursor);
            self.track_affine_result(result);
            return Ok(OperationFlow::Advance);
        }
        let collection = collection.ok_or_else(|| {
            malformed().in_reference_formation("element view collection geometry")
        })?;
        if collection.storage == terminal_semantics::CollectionStorage::Borrowed
            && !descriptor.is_borrowed_byte_carrier()
            && collection.extent != terminal_semantics::CollectionExtent::StoredLength
        {
            return Err(malformed());
        }
        let borrowed_view = if collection.extent
            == terminal_semantics::CollectionExtent::StoredLength
            && !matches!(descriptor, StructuralTypeShape::ByteSequence(_))
        {
            let resolved =
                self.resolve_live_projection(source.place, &source.path, source.access)?;
            let view = self.element_view_argument(source, &resolved)?;
            Some(view.subslice(0, view.len(), access).ok_or(malformed())?)
        } else {
            None
        };
        let collection_length = match collection.extent {
            terminal_semantics::CollectionExtent::Fixed(length) => length,
            terminal_semantics::CollectionExtent::StoredLength => {
                if matches!(descriptor, StructuralTypeShape::ByteSequence(_)) {
                    let selected =
                        self.resolve_live_projection(source.place, &source.path, source.access)?;
                    let binding = self.byte_descriptor_binding(source, &selected)?;
                    self.byte_descriptor_length(&binding, &selected)?
                } else {
                    u64::try_from(borrowed_view.as_ref().ok_or(malformed())?.len())
                        .map_err(|_| malformed())?
                }
            }
            terminal_semantics::CollectionExtent::LiveLength { capacity }
                if matches!(descriptor, StructuralTypeShape::ByteSequence(_)) =>
            {
                capacity
            }
            terminal_semantics::CollectionExtent::Parameter { .. }
            | terminal_semantics::CollectionExtent::Application(_)
            | terminal_semantics::CollectionExtent::LiveLength { .. } => return Err(malformed()),
        };
        let extent = usize::try_from(collection_length).map_err(|_| malformed())?;
        let mut cursor = self.local_structural_identities.cursor();
        let descriptor_value = TerminalStructuralValue {
            opaque_identity: self
                .local_structural_identities
                .allocate_staged(&mut cursor)?,
            structural_type: result.structural_type,
            qualifications: Vec::new(),
            projected_qualifications: result.projected_qualifications.to_vec(),
            path: Vec::new(),
        };
        let (byte_row, view_row) = match descriptor {
            StructuralTypeShape::ByteSequence(_) => {
                let (value, binding) = self
                    .establish_byte_array_binding(
                        source,
                        &descriptor_value,
                        &collection,
                        &mut cursor,
                    )
                    .map_err(|error| error.in_reference_formation("element view byte storage"))?;
                let (_value, binding) = if let Some(window) = &selected_window {
                    self.narrow_byte_sequence_binding(
                        &binding,
                        &value,
                        window.clone(),
                        access,
                        descriptor_value.clone(),
                    )?
                } else {
                    (value, binding)
                };
                let binding = binding.with_descriptor_home(descriptor_value.clone());
                (
                    Some(crate::storage::runtime_rows::DensePlaceRows::from_rows(
                        self.account.as_ref(),
                        [(result.place, binding)],
                    )?),
                    None,
                )
            }
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => {
                let view = if let Some(view) = borrowed_view {
                    view
                } else {
                    let CollectionStorage {
                        collection,
                        home,
                        byte_region,
                        ..
                    } = self.element_collection_storage(source)?;
                    if let Some(region) = byte_region {
                        let layout = terminal_semantics::representation_element_layout(
                            self.structural_types(),
                            element,
                        )
                        .ok_or(malformed())?;
                        let representation =
                            self.representation_view_from_byte_region(&region, access, layout)?;
                        if representation.length != extent {
                            return Err(malformed());
                        }
                        ElementView::representation(
                            representation,
                            descriptor_value.clone(),
                            access,
                            source.place,
                        )
                    } else {
                        let collection = match collection {
                            Some(collection) => collection,
                            None => {
                                let (root, _) = self.array_storage_root_staged(
                                    source.place,
                                    &mut cursor,
                                    &mut crate::storage::runtime_rows::DensePlaceRows::new_local(
                                        self.local_account.as_ref(),
                                    ),
                                )?;
                                crate::engine::custody::project_structural_value(
                                    &self.structural_types(),
                                    &root,
                                    &source.path,
                                )?
                            }
                        };
                        ElementView::structural(collection, extent, access, home, source.place)
                    }
                };
                let view = if let Some(window) = &selected_window {
                    view.subslice(window.start, window.end, access)
                        .ok_or(malformed())?
                } else {
                    view
                }
                .with_descriptor_home(descriptor_value.clone());
                (
                    None,
                    Some(crate::storage::runtime_rows::DensePlaceRows::from_rows(
                        self.account.as_ref(),
                        [(result.place, view)],
                    )?),
                )
            }
        };
        let mut value_row = crate::storage::runtime_rows::DensePlaceRows::from_rows_local(
            self.local_account.as_ref(),
            [(result.place, descriptor_value)],
        )?;
        if let Some(byte_row) = &byte_row {
            self.byte_sequence_values.validate_append(byte_row)?;
        }
        if let Some(view_row) = &view_row {
            self.element_view_values.validate_append(view_row)?;
        }
        self.structural_values.validate_append(&value_row)?;
        if let Some(mut byte_row) = byte_row {
            self.byte_sequence_values.append(&mut byte_row)?;
        }
        if let Some(mut view_row) = view_row {
            self.element_view_values.append(&mut view_row)?;
        }
        self.structural_values.append(&mut value_row)?;
        self.local_structural_identities.commit_cursor(cursor);
        self.track_affine_result(result);
        Ok(OperationFlow::Advance)
    }

    pub(crate) fn element_collection_storage(
        &self,
        source: &terminal_psi::StructuralArgument,
    ) -> Result<CollectionStorage, TerminalInterpretError> {
        let root_type = self.live_structural_type(source.place)?;
        let authority = self.reference_carrier_access(source.place, root_type, &source.path)?;
        if !crate::storage::reference::access_covers(authority, source.access) {
            return Err(malformed());
        }
        if self.scalar_array_values.contains_key(&source.place) {
            return Ok(CollectionStorage {
                collection: None,
                home: Some(ElementViewHome {
                    storage: self.capture_primitive_home(source.place)?,
                    path: source.path.to_vec(),
                }),
                view: None,
                byte_region: None,
            });
        }
        let selected =
            self.resolve_live_storage_projection(source.place, &source.path, source.access)?;
        let home = match selected.collection_home {
            Some(home) => Some(home),
            None => selected
                .array_loan
                .as_ref()
                .map(|loan| {
                    if !source.access.admits_referent(loan.access()) {
                        return Err(malformed());
                    }
                    loan.captured_storage_home(&self.structural_types(), &[])
                })
                .transpose()?
                .flatten(),
        };
        let byte_region = match selected.byte_region {
            Some(region) => Some(region),
            None => self.reference_byte_region(&selected.value)?,
        };
        Ok(CollectionStorage {
            collection: Some(selected.value),
            home,
            view: selected.view_tip,
            byte_region,
        })
    }

    pub(super) fn resident_element_storage(
        &self,
        collection: &TerminalStructuralValue,
        position: usize,
        suffix: &[StructuralPathSegment],
        scalar: ScalarType,
        shared: bool,
    ) -> Result<
        (
            crate::storage::primitive_storage::PrimitiveStorage,
            ScalarType,
            bool,
        ),
        TerminalInterpretError,
    > {
        let mut path = Vec::with_capacity(1 + suffix.len());
        path.push(StructuralPathSegment::FixedIndex(
            u64::try_from(position).map_err(|_| malformed())?,
        ));
        path.extend_from_slice(suffix);
        let selected = self
            .resolve_reference_storage_projection(
                collection,
                &path,
                if shared {
                    StructuralAccess::SharedBorrow
                } else {
                    StructuralAccess::MutableBorrow
                },
            )?
            .ok_or(malformed())?;
        if let Some(storage) = selected.primitive_storage {
            let StructuralTypeShape::PrimitiveScalar(logical) = self
                .structural_declaration(selected.value.structural_type)?
                .shape
            else {
                return Err(malformed());
            };
            return Ok((storage, logical, shared));
        }
        let canonical = if shared {
            terminal_semantics::canonical_primitive_read_path
        } else {
            terminal_semantics::canonical_primitive_path
        }(self.structural_types(), collection.structural_type, &path)
        .ok_or(malformed())?;
        self.primitive_view_access(collection, canonical.as_slice(), scalar, shared)
    }

    pub(super) fn element_scalar_field(
        &self,
        collection: Option<&TerminalStructuralValue>,
        position: usize,
        path: &[StructuralPathSegment],
        scalar_type: ScalarType,
        access: StructuralAccess,
    ) -> Result<Option<(StructuralScalarRuntimeField, ScalarType)>, TerminalInterpretError> {
        let selection = [StructuralPathSegment::FixedIndex(
            u64::try_from(position).map_err(|_| malformed())?,
        )];
        self.scalar_field_in_projection(collection, &selection, path, scalar_type, access)
    }

    fn scalar_field_in_projection(
        &self,
        collection: Option<&TerminalStructuralValue>,
        selection: &[StructuralPathSegment],
        path: &[StructuralPathSegment],
        scalar_type: ScalarType,
        access: StructuralAccess,
    ) -> Result<Option<(StructuralScalarRuntimeField, ScalarType)>, TerminalInterpretError> {
        let Some((prefix, field_path)) =
            crate::storage::primitive_storage::scalar_field_projection(path)
        else {
            return Ok(None);
        };
        let mut selected_path = Vec::with_capacity(selection.len() + prefix.len());
        selected_path.extend_from_slice(selection);
        selected_path.extend_from_slice(prefix);
        let (parent, view) = self
            .resolve_reference_view_path(collection.ok_or(malformed())?, &selected_path, access)?
            .ok_or(malformed())?;
        let Some(observed) = self.scalar_field_at_carrier(parent, view, field_path, scalar_type)?
        else {
            return Ok(None);
        };
        Ok(Some((observed.cell, observed.stored_type)))
    }

    fn read_structural_element(
        &self,
        view: &ElementView,
        index: usize,
        path: &[StructuralPathSegment],
        scalar_type: ScalarType,
    ) -> Result<TerminalScalarValue, TerminalInterpretError> {
        let index_path = [StructuralPathSegment::FixedIndex(
            u64::try_from(index).map_err(|_| malformed())?,
        )];
        // A scalar element has no field suffix. scalar_storage validates the
        // window and backing directly; don't project the same index twice.
        if path.is_empty() {
            let (storage, logical, shared) = view.scalar_storage(self, &index_path, false)?;
            return self.read_primitive_storage(
                view.diagnostic_source,
                storage,
                logical,
                scalar_type,
                shared,
            );
        }
        let (collection, selection) =
            view.structural_projection(&self.structural_types(), &index_path, false)?;
        if let Some((field, stored_type)) = self.scalar_field_in_projection(
            Some(&collection),
            &selection,
            path,
            scalar_type,
            StructuralAccess::SharedBorrow,
        )? {
            let value = self.scalar_field_contents(&field)?.ok_or(malformed())?;
            if value.scalar_type() != stored_type {
                return Err(malformed());
            }
            if stored_type == scalar_type {
                Ok(value)
            } else {
                crate::storage::primitive_storage::scalar_reference_observation(value, scalar_type)
            }
        } else {
            let mut projection = Vec::with_capacity(1 + path.len());
            projection.extend_from_slice(&index_path);
            projection.extend_from_slice(path);
            let (storage, logical, shared) = view.scalar_storage(self, &projection, false)?;
            self.read_primitive_storage(
                view.diagnostic_source,
                storage,
                logical,
                scalar_type,
                shared,
            )
        }
    }

    fn write_structural_element(
        &mut self,
        view: &ElementView,
        index: usize,
        path: &[StructuralPathSegment],
        scalar: TerminalScalarValue,
    ) -> Result<(), TerminalInterpretError> {
        if matches!(&view.backing, ElementViewBacking::ProviderElements(_)) {
            let index_path = [StructuralPathSegment::FixedIndex(
                u64::try_from(index).map_err(|_| malformed())?,
            )];
            let (collection, selection) =
                view.structural_projection(&self.structural_types(), &index_path, true)?;
            if let Some((field, stored_type)) = self.scalar_field_in_projection(
                Some(&collection),
                &selection,
                path,
                scalar.scalar_type(),
                StructuralAccess::MutableBorrow,
            )? {
                if stored_type != scalar.scalar_type() {
                    return Err(malformed());
                }
                self.require_guest_storage_mutation(&field.parent)?;
                let stored = self.scalar_field_cell_mut(&field)?.ok_or(malformed())?;
                if stored.scalar_type() != scalar.scalar_type() {
                    return Err(malformed());
                }
                stored.write(scalar)?;
                self.invalidate_stored_provenance(&field.parent);
                return Ok(());
            }
            let mut projection = Vec::with_capacity(1 + path.len());
            projection.extend_from_slice(&index_path);
            projection.extend_from_slice(path);
            let (storage, logical, _) = view.scalar_storage(self, &projection, true)?;
            return self.store_primitive_storage(view.diagnostic_source, storage, logical, scalar);
        }
        let ElementViewBacking::Structural { collection } = &view.backing else {
            return Err(malformed());
        };
        let position = view.window.start.checked_add(index).ok_or(malformed())?;
        if let Some((field, stored_type)) = self.element_scalar_field(
            Some(collection),
            position,
            path,
            scalar.scalar_type(),
            StructuralAccess::MutableBorrow,
        )? {
            if stored_type != scalar.scalar_type() {
                return Err(malformed());
            }
            self.require_guest_storage_mutation(&field.parent)?;
            let stored = self.scalar_field_cell_mut(&field)?.ok_or(malformed())?;
            if stored.scalar_type() != scalar.scalar_type() {
                return Err(malformed());
            }
            stored.write(scalar)?;
            self.invalidate_stored_provenance(&field.parent);
            Ok(())
        } else {
            if let Some(home) = &view.home {
                home.with_selected_path(position, path, |selected| {
                    self.store_primitive_home(home.storage, selected, scalar)
                })
            } else {
                let (storage, logical, _) = self.resident_element_storage(
                    collection,
                    position,
                    path,
                    scalar.scalar_type(),
                    false,
                )?;
                self.store_primitive_storage(view.diagnostic_source, storage, logical, scalar)
            }
        }
    }

    pub(crate) fn execute_element_view_write(
        &mut self,
        operation: &Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        operation_kind!(operation => ElementViewWrite {
            destination, index, value, length, path, ..
        });
        if operation.result != OperationResult::Unit {
            return Err(malformed());
        }
        let index = count(index, &self.values)?;
        let length = count(length, &self.values)?;
        let element = self.scalar_value(*value)?;
        if !terminal_scalar_belongs_to_type(&element) {
            return Err(malformed());
        }
        self.validate_descriptor_borrow(destination, StructuralAccess::MutableBorrow)
            .map_err(|error| error.in_argument_preparation("authorize element view write"))?;
        let selected = self
            .resolve_live_projection(
                destination.place,
                &destination.path,
                StructuralAccess::MutableBorrow,
            )
            .map_err(|error| {
                error.in_argument_preparation("resolve element view write descriptor")
            })?;
        let view = self
            .element_view_argument(destination, &selected)
            .map_err(|error| {
                error.in_argument_preparation("capture element view write descriptor")
            })?
            .clone();
        if view.access != StructuralAccess::MutableBorrow || view.len() != length || index >= length
        {
            return Err(malformed());
        }
        self.write_element_view_scalar(&view, index, path, element)?;
        Ok(OperationFlow::Advance)
    }

    pub(crate) fn write_element_view_scalar(
        &mut self,
        view: &ElementView,
        index: usize,
        path: &[StructuralPathSegment],
        element: TerminalScalarValue,
    ) -> Result<(), TerminalInterpretError> {
        if view.access != StructuralAccess::MutableBorrow
            || index >= view.len()
            || !terminal_scalar_belongs_to_type(&element)
        {
            return Err(malformed());
        }
        if let Some((sequence, position)) = view.pending_resident(index) {
            self.materialize_resident_element(sequence, position)?;
        }
        match &view.backing {
            ElementViewBacking::SharedAggregate(_) => return Err(malformed()),
            ElementViewBacking::ImmutableSequence(_) => return Err(malformed()),
            ElementViewBacking::Typed(_) => self
                .write_typed_element(view, index, path, element)
                .map_err(|error| error.in_argument_preparation("write typed element backing"))?,
            ElementViewBacking::Structural { .. } | ElementViewBacking::ProviderElements(_) => self
                .write_structural_element(view, index, path, element)
                .map_err(|error| {
                    error.in_argument_preparation("write structural element backing")
                })?,
            ElementViewBacking::Representation(_) => self
                .write_representation_element(view, index, path, element)
                .map_err(|error| {
                    error.in_argument_preparation("write representation element backing")
                })?,
        }
        Ok(())
    }

    pub(crate) fn execute_element_view_length(
        &mut self,
        operation: &Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        operation_kind!(operation => ElementViewLength { source });
        let result = operation.result.scalar().ok_or(malformed())?;
        let integer_type = IntegerType::new(IntegerSign::Unsigned, 64).map_err(|_| malformed())?;
        if result.scalar_type != ScalarType::Integer(integer_type) {
            return Err(malformed());
        }
        // Length is metadata, so a write-only borrow may query it as long as it does not dereference through a `Referent`.
        let metadata_access = if source.access == StructuralAccess::WriteOnlyBorrow {
            if source
                .path
                .iter()
                .any(|segment| matches!(segment, StructuralPathSegment::Referent))
            {
                return Err(malformed());
            }
            StructuralAccess::WriteOnlyBorrow
        } else {
            self.validate_descriptor_borrow(source, StructuralAccess::SharedBorrow)?;
            StructuralAccess::SharedBorrow
        };
        let selected = self.resolve_live_projection(source.place, &source.path, metadata_access)?;
        if !self
            .structural_types()
            .get(&selected.structural_type)
            .is_some_and(|declaration| {
                matches!(declaration.shape, StructuralTypeShape::ElementView { .. })
            })
        {
            return Err(malformed());
        }
        let length = self.element_view_argument(source, &selected)?.len();
        self.values.insert(
            result.id,
            TerminalScalarValue::Integer {
                scalar_type: integer_type,
                value: IntegerValue::Unsigned(u128::try_from(length).map_err(|_| malformed())?),
            },
        )?;
        Ok(OperationFlow::Advance)
    }

    pub(crate) fn read_element_view_scalar(
        &self,
        view: &ElementView,
        index: usize,
        path: &[StructuralPathSegment],
        expected: ScalarType,
    ) -> Result<TerminalScalarValue, TerminalInterpretError> {
        if !crate::storage::reference::access_covers(view.access(), StructuralAccess::SharedBorrow)
            || index >= view.len()
        {
            return Err(malformed());
        }
        let element = match &view.backing {
            ElementViewBacking::SharedAggregate(array) => {
                let position = view.window.start.checked_add(index).ok_or(malformed())?;
                let mut suffix = vec![StructuralPathSegment::FixedIndex(
                    u64::try_from(position).map_err(|_| malformed())?,
                )];
                suffix.extend_from_slice(path);
                let (storage, logical, shared) = self.aggregate_view_primitive_access(
                    &array.collection,
                    array.view,
                    &suffix,
                    array.home.as_ref(),
                    false,
                )?;
                self.read_primitive_storage(
                    view.diagnostic_source,
                    storage,
                    logical,
                    expected,
                    shared,
                )?
            }
            ElementViewBacking::Typed(_) => self.read_typed_element(view, index, path, expected)?,
            ElementViewBacking::Representation(_) => {
                self.read_representation_element(view, index, path, expected)?
            }
            ElementViewBacking::Structural { .. }
            | ElementViewBacking::ImmutableSequence(_)
            | ElementViewBacking::ProviderElements(_) => {
                self.read_structural_element(view, index, path, expected)?
            }
        };
        if element.scalar_type() != expected || !terminal_scalar_belongs_to_type(&element) {
            return Err(malformed());
        }
        Ok(element)
    }

    pub(crate) fn execute_element_view_read(
        &mut self,
        operation: &Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        operation_kind!(operation => ElementViewRead { source, index, length, path, .. });
        let result = operation.result.scalar().ok_or(malformed())?;
        let index = count(index, &self.values)?;
        let length = count(length, &self.values)?;
        self.validate_descriptor_borrow(source, StructuralAccess::SharedBorrow)?;
        let value = self.resolve_live_projection(
            source.place,
            &source.path,
            StructuralAccess::SharedBorrow,
        )?;
        let view = self.element_view_argument(source, &value)?;
        if view.len() != length || index >= length {
            return Err(malformed());
        }
        let view = if let Some((sequence, position)) = view.pending_resident(index) {
            self.materialize_resident_element(sequence, position)?;
            self.element_view_argument(source, &value)?
        } else {
            view
        };
        let element = self.read_element_view_scalar(view, index, path, result.scalar_type)?;
        self.values.insert(result.id, element)?;
        Ok(OperationFlow::Advance)
    }

    /// A shared or mutable reference to a view's whole window as
    /// `[T; extent]`. The reference reaches the view's own elements
    /// through its collection loan; nothing is copied, so a write through
    /// a mutable reference lands in the view's backing.
    pub(crate) fn execute_element_view_fixed_array(
        &mut self,
        operation: &Operation,
    ) -> Result<(), TerminalInterpretError> {
        operation_kind!(operation => ElementViewFixedArray { source, length, extent, .. });
        let result = operation.result.structural().ok_or(malformed())?;
        let length = count(length, &self.values)?;
        let (referent_type, access) = self.reference_contract(result.structural_type)?;
        self.validate_descriptor_borrow(source, access)?;
        let source_value = self.resolve_live_projection(source.place, &source.path, access)?;
        let types = self.structural_types();
        let (
            Some(source_row),
            Some(StructuralTypeShape::FixedArray {
                element,
                length: declared,
            }),
        ) = (
            types.get(&source_value.structural_type),
            types.get(&referent_type).map(|row| &row.shape),
        )
        else {
            return Err(malformed());
        };
        let element = *element;
        let mut matches_view = declared.literal() == Some(*extent);
        let view = match &source_row.shape {
            StructuralTypeShape::ElementView {
                element: viewed, ..
            } => {
                matches_view &= *viewed == element;
                self.element_view_argument(source, &source_value)?.clone()
            }
            shape if shape.is_borrowed_byte_view() => {
                matches_view &= types
                    .get(&element)
                    .is_some_and(is_unrestricted_unsigned_byte);
                let layout = terminal_semantics::representation_element_layout(types, element)
                    .ok_or(malformed())?;
                let binding = self.byte_descriptor_binding(source, &source_value)?;
                let bytes = usize::try_from(self.byte_descriptor_length(&binding, &source_value)?)
                    .map_err(|_| malformed())?;
                match &binding {
                    crate::storage::byte_sequences::binding::ByteSequenceBinding::Representation(view) => (**view).clone(),
                    crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(_) | crate::storage::byte_sequences::binding::ByteSequenceBinding::MutableArray { .. } | crate::storage::byte_sequences::binding::ByteSequenceBinding::MutableField { .. } | crate::storage::byte_sequences::binding::ByteSequenceBinding::MutableOwner { .. } => ElementView {
                        diagnostic_source: source.place,
                        backing: ElementViewBacking::Representation(Arc::new(
                            representation::RepresentationView::of_byte_binding(
                                &binding, bytes, layout,
                            )?,
                        )),
                        window: 0..bytes,
                        home: None,
                        descriptor_home: None,
                        access: binding.access(),
                    },
                }
            }
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::PrimitiveScalar(_)
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => return Err(malformed()),
        };
        if !matches!(
            access,
            StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
        ) || result.multiplicity != StructuralMultiplicity::Affine
            || !matches_view
            || view.len() != length
            || u64::try_from(length).ok() != Some(*extent)
            || !crate::storage::reference::access_covers(view.access, access)
            || !source_value.qualifications.is_empty()
            || !result.qualifications.is_empty()
            || !result.projected_qualifications.is_empty()
            || !result.qualification_establishments.is_empty()
            || !result.claims.is_empty()
            || self.structural_values.contains_key(&result.place)
            || self.live_affine_discard_at(result.place).is_some()
        {
            return Err(malformed());
        }
        // A fixed-array loan exposes the entire window without the view
        // descriptor. Make all of its elements addressable before binding it.
        self.prepare_resident_window(&view)?;
        let mut identity_cursor = self.local_structural_identities.cursor();
        let referent = self.mint_staged(&mut identity_cursor, referent_type)?;
        let loan = view
            .subslice(0, length, access)
            .ok_or(malformed())?
            .with_descriptor_home(referent.clone());
        let carrier = crate::boundary::values::TerminalStructuralValue::minted(
            self.local_structural_identities
                .allocate_staged(&mut identity_cursor)?,
            result.structural_type,
            Vec::new(),
        );
        let mut ref_row = RuntimeRows::from_rows(
            self.account.as_ref(),
            [(
                crate::boundary::values::StructuralRuntimePlace::from(&carrier),
                crate::storage::reference::ReferenceReferent {
                    collection_loan: Some(loan),
                    ..crate::storage::reference::ReferenceReferent::from_view(referent)
                },
            )],
        )?;
        let mut value_row = crate::storage::runtime_rows::DensePlaceRows::from_rows_local(
            self.local_account.as_ref(),
            [(result.place, carrier)],
        )?;
        self.reference_referents.validate_append(&ref_row)?;
        self.structural_values.validate_append(&value_row)?;
        self.reference_referents.append(&mut ref_row)?;
        self.structural_values.append(&mut value_row)?;
        self.local_structural_identities
            .commit_cursor(identity_cursor);
        self.live_affine_frontier
            .insert(crate::engine::custody::whole_path_discard(
                result.place,
                result.structural_type,
            ));
        Ok(())
    }

    pub(crate) fn execute_element_view_subslice(
        &mut self,
        operation: &Operation,
    ) -> Result<(), TerminalInterpretError> {
        operation_kind!(operation => ElementViewSubslice { source, start, end, length, .. });
        let result = operation.result.structural().ok_or(malformed())?;
        let start = count(start, &self.values)?;
        let end = count(end, &self.values)?;
        let length = count(length, &self.values)?;
        let access = match result.multiplicity {
            StructuralMultiplicity::Unrestricted => StructuralAccess::SharedBorrow,
            StructuralMultiplicity::Affine => StructuralAccess::MutableBorrow,
            StructuralMultiplicity::Linear => return Err(malformed()),
        };
        self.validate_descriptor_borrow(source, access)?;
        let source_value = self.resolve_live_projection(source.place, &source.path, access)?;
        let view = self.element_view_argument(source, &source_value)?.clone();
        let machine = self.program.verified_machine(self.current_machine)?;
        let types = self.structural_types();
        let same_element = types
            .get(&source_value.structural_type)
            .zip(types.get(&result.structural_type))
            .is_some_and(|(source, result)| {
                matches!((&source.shape, &result.shape),
            (StructuralTypeShape::ElementView { element: source, .. },
             StructuralTypeShape::ElementView { element: result, access: ceiling })
                if source == result && !ceiling.is_some_and(|ceiling| ceiling != access))
            });
        if result.place == source.place
            || !machine.structural_places.iter().any(|place| {
                place.id == result.place
                    && place.kind
                        == StructuralPlaceKind::OperationResult {
                            producer: operation.id,
                            structural_type: result.structural_type,
                        }
            })
            || view.len() != length
            || !same_element
            || !crate::storage::reference::access_covers(view.access, access)
            || !source_value.qualifications.is_empty()
            || (view.len() != 0
                && result
                    .projected_qualifications
                    .iter()
                    .any(|row| !source_value.projected_qualifications.contains(row)))
            || !result.qualifications.is_empty()
            || result
                .projected_qualifications
                .iter()
                .any(|row| !row.is_element_membership())
            || !result.qualification_establishments.is_empty()
            || !self
                .structural_types()
                .get(&result.structural_type)
                .is_some_and(|row| matches!(row.shape, StructuralTypeShape::ElementView { .. }))
            || !result.claims.is_empty()
            || crate::engine::custody::place_is_claimed(&self.live_claims, source.place)
            || crate::engine::custody::place_is_claimed(&self.live_claims, result.place)
            || self.live_affine_discard_at(result.place).is_some()
        {
            return Err(malformed());
        }
        let replacing = match (
            self.structural_values.get(&result.place),
            self.element_view_values.get(&result.place),
        ) {
            (None, None) => false,
            (Some(previous), Some(previous_view))
                if previous.structural_type == result.structural_type
                    && previous.qualifications.is_empty()
                    && previous.projected_qualifications == result.projected_qualifications
                    && previous.path.is_empty()
                    && previous_view.matches_bound_descriptor_home(previous, previous) =>
            {
                true
            }
            _ => return Err(malformed()),
        };
        let mut identity_cursor = self.local_structural_identities.cursor();
        let mut destination = self.mint_staged(&mut identity_cursor, result.structural_type)?;
        destination.projected_qualifications = result.projected_qualifications.to_vec();
        let window = view
            .subslice(start, end, access)
            .ok_or(malformed())?
            .with_descriptor_home(destination.clone());
        if replacing {
            self.element_view_values.insert(result.place, window)?;
            self.structural_values.insert(result.place, destination)?;
        } else {
            let mut view_row = crate::storage::runtime_rows::DensePlaceRows::from_rows_local(
                self.local_account.as_ref(),
                [(result.place, window)],
            )?;
            let mut value_row = crate::storage::runtime_rows::DensePlaceRows::from_rows_local(
                self.local_account.as_ref(),
                [(result.place, destination)],
            )?;
            self.element_view_values.validate_append(&view_row)?;
            self.structural_values.validate_append(&value_row)?;
            self.element_view_values.append(&mut view_row)?;
            self.structural_values.append(&mut value_row)?;
        }
        self.local_structural_identities
            .commit_cursor(identity_cursor);
        self.track_affine_result(result);
        Ok(())
    }
    pub(crate) fn execute_reclassify_storage(
        &mut self,
        operation: &Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let OperationKind::ReclassifyStorage { source } = &operation.kind else {
            return Err(malformed());
        };
        let result = operation.result.structural().ok_or(malformed())?;
        if self.structural_values.contains_key(&result.place)
            || self.scalar_array_values.contains_key(&result.place)
            || self.byte_sequence_values.contains_key(&result.place)
            || self.element_view_values.contains_key(&result.place)
        {
            return Err(malformed());
        }
        let root_type = self.live_structural_type(source.place)?;
        let source_type = crate::engine::custody::resolve_structural_path_type(
            &self.structural_types(),
            root_type,
            &source.path,
        )?;
        let source_shape = self
            .program
            .structural_declaration(source_type)?
            .shape
            .clone();
        let dest_shape = self
            .program
            .structural_declaration(result.structural_type)?
            .shape
            .clone();

        match (&source_shape, &dest_shape) {
            (StructuralTypeShape::ElementView { .. }, StructuralTypeShape::ElementView { .. })
                if source.access == StructuralAccess::SharedBorrow =>
            {
                let selected =
                    self.resolve_live_projection(source.place, &source.path, source.access)?;
                let view = self.element_view_argument(source, &selected)?;
                let reclassified = view
                    .subslice(0, view.len(), StructuralAccess::SharedBorrow)
                    .ok_or(malformed())?;
                let mut cursor = self.local_structural_identities.cursor();
                let descriptor_value = TerminalStructuralValue {
                    opaque_identity: self
                        .local_structural_identities
                        .allocate_staged(&mut cursor)?,
                    structural_type: result.structural_type,
                    qualifications: result.qualifications.to_vec(),
                    projected_qualifications: result.projected_qualifications.to_vec(),
                    path: Vec::new(),
                };
                let mut view_row = crate::storage::runtime_rows::DensePlaceRows::from_rows(
                    self.account.as_ref(),
                    [(
                        result.place,
                        reclassified.with_descriptor_home(descriptor_value.clone()),
                    )],
                )?;
                let mut value_row = crate::storage::runtime_rows::DensePlaceRows::from_rows_local(
                    self.local_account.as_ref(),
                    [(result.place, descriptor_value)],
                )?;
                self.element_view_values.validate_append(&view_row)?;
                self.structural_values.validate_append(&value_row)?;
                self.element_view_values.append(&mut view_row)?;
                self.structural_values.append(&mut value_row)?;
                self.local_structural_identities.commit_cursor(cursor);
                self.track_affine_result(result);
                Ok(OperationFlow::Advance)
            }
            (
                StructuralTypeShape::ByteSequence(carrier),
                StructuralTypeShape::ElementView {
                    element: dest_element,
                    ..
                },
            ) if source.access == StructuralAccess::SharedBorrow
                && carrier.is_shared_readable_view() =>
            {
                let (selected, binding) = self.readable_byte_descriptor(source)?;
                let shared = self.reborrow_byte_sequence_binding(
                    &binding,
                    &selected,
                    StructuralAccess::SharedBorrow,
                )?;
                let bytes = shared.snapshot(self)?;
                let layout = terminal_semantics::representation_element_layout(
                    self.structural_types(),
                    *dest_element,
                )
                .ok_or(malformed())?;
                let representation =
                    super::representation::RepresentationView::from_immutable_bytes(bytes, layout)?;
                let extent = representation.length;
                let mut cursor = self.local_structural_identities.cursor();
                let descriptor_value = TerminalStructuralValue {
                    opaque_identity: self
                        .local_structural_identities
                        .allocate_staged(&mut cursor)?,
                    structural_type: result.structural_type,
                    qualifications: result.qualifications.to_vec(),
                    projected_qualifications: result.projected_qualifications.to_vec(),
                    path: Vec::new(),
                };
                let mut view_row = crate::storage::runtime_rows::DensePlaceRows::from_rows(
                    self.account.as_ref(),
                    [(
                        result.place,
                        ElementView {
                            diagnostic_source: source.place,
                            backing: ElementViewBacking::Representation(Arc::new(representation)),
                            window: 0..extent,
                            home: None,
                            descriptor_home: Some(descriptor_value.clone()),
                            access: StructuralAccess::SharedBorrow,
                        },
                    )],
                )?;
                let mut value_row = crate::storage::runtime_rows::DensePlaceRows::from_rows_local(
                    self.local_account.as_ref(),
                    [(result.place, descriptor_value)],
                )?;
                self.element_view_values.validate_append(&view_row)?;
                self.structural_values.validate_append(&value_row)?;
                self.element_view_values.append(&mut view_row)?;
                self.structural_values.append(&mut value_row)?;
                self.local_structural_identities.commit_cursor(cursor);
                self.track_affine_result(result);
                Ok(OperationFlow::Advance)
            }
            (
                StructuralTypeShape::FixedArray {
                    length: src_len, ..
                },
                StructuralTypeShape::FixedArray {
                    length: dst_len, ..
                },
            ) if source.access == StructuralAccess::Owned && src_len == dst_len => {
                let mut copied = self.scalar_array_snapshot(source, source_type)?;
                copied.structural_type = result.structural_type;
                copied.qualifications = result.qualifications.to_vec();
                let mut frontier = self.live_affine_frontier.clone();
                let mut consumed = Vec::new();
                if self
                    .live_affine_frontier
                    .iter()
                    .any(|discard| discard.place == source.place)
                {
                    let transfers_custody =
                        self.stage_constructor_operand(source, &mut frontier, &mut consumed)?;
                    if !transfers_custody {
                        return Err(TerminalInterpretError::AffineFrontierMismatch);
                    }
                    let claims = self.stage_constructor_claims(
                        crate::storage::record::ResultClaimOrigin::Transfer,
                        result,
                        &[(source, Vec::new())],
                        &mut frontier,
                        &|_| None,
                    )?;
                    let retirement =
                        self.prepare_constructor_operands(frontier, &consumed, claims)?;
                    self.scalar_array_values.publish(result.place, copied)?;
                    retirement.commit(self)?;
                } else {
                    self.scalar_array_values.publish(result.place, copied)?;
                    if source.path.is_empty() {
                        self.scalar_array_values.remove(&source.place);
                        self.structural_values.remove(&source.place);
                    }
                }
                self.track_affine_result(result);
                Ok(OperationFlow::Advance)
            }
            _ => Err(malformed()),
        }
    }
}

fn is_unrestricted_unsigned_byte(declaration: &StructuralTypeDeclaration) -> bool {
    declaration.scalar_restriction.is_none()
        && !declaration.owns_linear_claim
        && declaration.requires.is_empty()
        && matches!(
            declaration.shape,
            StructuralTypeShape::PrimitiveScalar(ScalarType::Integer(integer))
                if integer.sign() == IntegerSign::Unsigned
                    && integer.bits() == Some(8)
                    && !integer.is_address()
        )
}

#[cfg(test)]
mod element_view_hardening_tests {
    use super::*;
    use crate::boundary::values::{StructuralRuntimePlace, StructuralScalarRuntimeField};
    use crate::engine::calls::frames::tests::empty_program;
    use crate::storage::structural_storage::HostStructuralPayload;
    use semantic_vocabulary::{PlaceId, StructuralFieldId, StructuralTypeId};
    use terminal_psi::{
        ArrayExtent, BindingRelevance, StructuralFieldDeclaration, StructuralFieldType,
        StructuralRecordStorage, TerminalIdentityIndex,
    };

    #[test]
    fn write_element_view_scalar_enforces_domain_guest_storage_and_provenance_invalidation() {
        let u8_type = IntegerType::new(IntegerSign::Unsigned, 8).unwrap();
        let u8_scalar = ScalarType::Integer(u8_type);
        let record_type = StructuralTypeId::new(1).unwrap();
        let array_type = StructuralTypeId::new(2).unwrap();
        let field_id = StructuralFieldId::new(1).unwrap();
        let field_name = TerminalIdentityIndex(1);

        let mut program = empty_program();
        let module = Arc::get_mut(&mut program).unwrap().fixture_module_mut();
        let mut ids = terminal_psi::TerminalIdentityTableBuilder::default();
        let _ = ids.intern("x");
        module.identities = ids.build();
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                id: record_type,
                identity: Default::default(),
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: true,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::Record {
                    fields: vec![StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        inline_carrier: None,
                        id: field_id,
                        identity: field_name,
                        relevance: BindingRelevance::Relevant,
                        field_type: StructuralFieldType::Scalar(u8_scalar),
                        storage: None,
                    }],
                    storage: StructuralRecordStorage::Packed,
                },
                scalar_restriction: None,
                requires: Vec::new(),
            });
        module
            .types
            .structural_types
            .push(StructuralTypeDeclaration {
                declaration_identity: Default::default(),
                id: array_type,
                identity: Default::default(),
                quotient_carrier: None,
                owns_linear_claim: false,
                multiplicity: StructuralMultiplicity::Unrestricted,
                no_code_affine_cleanup: true,
                descriptor_cleanup: true,
                has_erased_lifetimes: false,
                nominal_cleanup: None,
                shape: StructuralTypeShape::FixedArray {
                    element: record_type,
                    length: ArrayExtent::Literal(1),
                },
                scalar_restriction: None,
                requires: Vec::new(),
            });

        let mut execution = TerminalExecution::start_with_program(
            program,
            &[],
            crate::TerminalStructuralInputs::default(),
            None,
            None,
        )
        .unwrap();
        let collection = TerminalStructuralValue::minted(10, array_type, Vec::new());
        let element_parent = StructuralRuntimePlace {
            opaque_identity: 10,
            path: vec![StructuralPathSegment::FixedIndex(0)],
        };
        let field_cell = StructuralScalarRuntimeField::member(element_parent.clone(), field_id);
        execution
            .structural_scalar_fields
            .insert(
                field_cell.clone(),
                TerminalScalarValue::Integer {
                    scalar_type: u8_type,
                    value: IntegerValue::Unsigned(5),
                },
            )
            .unwrap();
        let view = ElementView::structural(
            collection,
            1,
            StructuralAccess::MutableBorrow,
            None,
            PlaceId::new(1).unwrap(),
        );
        let field_path = [StructuralPathSegment::Field(field_name)];

        // Negative 1: out-of-domain scalar value (256 for u8) is rejected before storage mutation.
        assert!(matches!(
            execution.write_element_view_scalar(
                &view,
                0,
                &field_path,
                TerminalScalarValue::Integer {
                    scalar_type: u8_type,
                    value: IntegerValue::Unsigned(256),
                },
            ),
            Err(TerminalInterpretError::VerifiedOperationMalformed { .. })
        ));

        // Negative 2: opaque host-lent storage refuses guest mutation via structural element view.
        execution
            .component_lent_host_atoms
            .insert(element_parent.clone(), ())
            .unwrap();
        assert!(matches!(
            execution.write_element_view_scalar(
                &view,
                0,
                &field_path,
                TerminalScalarValue::Integer {
                    scalar_type: u8_type,
                    value: IntegerValue::Unsigned(42),
                },
            ),
            Err(TerminalInterpretError::StructuralArgumentPreparation { .. })
        ));
        assert_eq!(
            execution.scalar_field_contents(&field_cell).unwrap(),
            Some(TerminalScalarValue::Integer {
                scalar_type: u8_type,
                value: IntegerValue::Unsigned(5),
            })
        );

        // Positive: guest-owned structural element write updates the scalar and invalidates provenance.
        execution.component_lent_host_atoms.remove(&element_parent);
        execution
            .structural_host_atoms
            .insert(element_parent.clone(), HostStructuralPayload::Opaque(1))
            .unwrap();
        execution
            .write_element_view_scalar(
                &view,
                0,
                &field_path,
                TerminalScalarValue::Integer {
                    scalar_type: u8_type,
                    value: IntegerValue::Unsigned(42),
                },
            )
            .unwrap();
        assert_eq!(
            execution.scalar_field_contents(&field_cell).unwrap(),
            Some(TerminalScalarValue::Integer {
                scalar_type: u8_type,
                value: IntegerValue::Unsigned(42),
            })
        );
        assert!(matches!(
            execution.structural_host_atoms.get(&element_parent),
            Some(HostStructuralPayload::Modified)
        ));
    }

    #[test]
    fn unrestricted_unsigned_byte_rejects_signed_bounded_linear_and_required_elements() {
        let u8_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).unwrap());
        let i8_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 8).unwrap());
        let plain = StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: StructuralTypeId::new(1).unwrap(),
            identity: Default::default(),
            quotient_carrier: None,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::PrimitiveScalar(u8_scalar),
            scalar_restriction: None,
            requires: Vec::new(),
        };
        assert!(is_unrestricted_unsigned_byte(&plain));

        let mut signed = plain.clone();
        signed.shape = StructuralTypeShape::PrimitiveScalar(i8_scalar);
        assert!(!is_unrestricted_unsigned_byte(&signed));

        let mut bounded = plain.clone();
        bounded.scalar_restriction =
            Some(StructuralFieldType::BoundedInteger(std::sync::Arc::new(
                semantic_vocabulary::BoundedIntegerType::new(
                    IntegerType::new(IntegerSign::Unsigned, 8).unwrap(),
                    IntegerValue::Unsigned(0),
                    IntegerValue::Unsigned(127),
                )
                .unwrap(),
            )));
        assert!(!is_unrestricted_unsigned_byte(&bounded));

        let mut linear = plain.clone();
        linear.owns_linear_claim = true;
        assert!(!is_unrestricted_unsigned_byte(&linear));

        let mut required = plain;
        required
            .requires
            .push(semantic_vocabulary::Proposition::Truth);
        assert!(!is_unrestricted_unsigned_byte(&required));
    }
}
