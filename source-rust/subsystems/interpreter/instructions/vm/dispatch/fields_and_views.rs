// Fast-VM byte-sequence views, scalar record fields, fixed-array elements,
// scalar sum cases, and inline stores.

use super::super::*;

#[derive(Clone, Copy)]
pub(super) struct FastByteSequenceReadOp {
    pub(super) dst: usize,
    pub(super) source: PlaceId,
    pub(super) expected_type: StructuralTypeId,
    pub(super) index_slot: usize,
    pub(super) length_slot: usize,
    pub(super) result_int_type: IntegerType,
    pub(super) width: u8,
}

#[derive(Clone, Copy)]
pub(super) struct FastFixedArrayReadOp<'a> {
    pub(super) dst: usize,
    pub(super) source: PlaceId,
    pub(super) expected_type: StructuralTypeId,
    pub(super) field_identity: Option<terminal_psi::TerminalIdentityIndex>,
    pub(super) index_slot: usize,
    pub(super) array_len: u64,
    pub(super) scalar_type: &'a ScalarType,
}

#[derive(Clone, Copy)]
pub(super) struct FastFixedArrayStoreOp<'a> {
    pub(super) destination: PlaceId,
    pub(super) expected_type: StructuralTypeId,
    pub(super) field_identity: Option<terminal_psi::TerminalIdentityIndex>,
    pub(super) index_slot: usize,
    pub(super) value_slot: usize,
    pub(super) array_len: u64,
    pub(super) scalar_type: &'a ScalarType,
}

#[derive(Clone, Copy)]
pub(super) struct FastStorePlainInlineOp<'a> {
    pub(super) destination: PlaceId,
    pub(super) expected_destination_type: StructuralTypeId,
    pub(super) steps: &'a [FastStorePathStep],
    pub(super) source: PlaceId,
    pub(super) expected_source_type: StructuralTypeId,
    pub(super) is_vacant: bool,
    pub(super) source_is_affine: bool,
}

impl TerminalExecution<'_> {
    #[inline]
    pub(super) fn identity_is_plain_inline_local(&self, place: PlaceId, identity: u64) -> bool {
        !crate::engine::custody::place_is_claimed(&self.live_claims, place)
            && !self.linear_homes.contains_key(&place)
            && !self.scalar_array_values.contains_key(&place)
            && !self.byte_sequence_values.contains_key(&place)
            && !self.element_view_values.contains_key(&place)
            && !self.primitive_loan_values.contains_key(&place)
            && !self.aggregate_argument_backings.contains_key(&place)
            && self.structural_primitive_entry_places.is_empty()
            && self.provider_storage.descriptors.is_empty()
            && self.provider_storage.completed_profiles.is_empty()
            && self.package_owner_storage.is_empty()
            && self.access_view_occurrences.is_empty()
            && self.component_byte_arrays.is_empty()
            && self.component_lent_host_atoms.is_empty()
            && self.original_storage_roots.is_empty()
            && !self.is_borrowed_entry_identity(identity)
            && !crate::storage::structural_storage::identity_has_cells(
                &self.reference_referents,
                identity,
            )
            && !crate::storage::structural_storage::identity_has_cells(
                &self.structural_host_atoms,
                identity,
            )
            && !crate::storage::structural_storage::identity_has_cells(
                &self.structural_byte_descriptors,
                identity,
            )
            && !crate::storage::structural_storage::identity_has_cells(
                &self.structural_byte_sequence_fields,
                identity,
            )
            && !crate::storage::structural_storage::identity_has_cells(
                &self.structural_element_view_fields,
                identity,
            )
            && !crate::storage::structural_storage::identity_has_cells(
                &self.structural_primitive_storage,
                identity,
            )
            && !(self.structural_scalar_fields.may_have_residents()
                && crate::storage::structural_storage::identity_has_cells(
                    &self.structural_scalar_fields,
                    identity,
                ))
            && !(self.byte_storage_may_have_residents
                && crate::storage::structural_storage::identity_has_cells(
                    &self.structural_byte_storage,
                    identity,
                ))
    }

    #[inline]
    pub(super) fn identity_is_plain_or_shared_bytes_local(
        &self,
        place: PlaceId,
        identity: u64,
    ) -> bool {
        !crate::engine::custody::place_is_claimed(&self.live_claims, place)
            && !self.linear_homes.contains_key(&place)
            && !self.scalar_array_values.contains_key(&place)
            && !self.byte_sequence_values.contains_key(&place)
            && !self.element_view_values.contains_key(&place)
            && !self.primitive_loan_values.contains_key(&place)
            && !self.aggregate_argument_backings.contains_key(&place)
            && self.structural_primitive_entry_places.is_empty()
            && self.provider_storage.descriptors.is_empty()
            && self.provider_storage.completed_profiles.is_empty()
            && self.package_owner_storage.is_empty()
            && self.access_view_occurrences.is_empty()
            && self.component_byte_arrays.is_empty()
            && self.component_lent_host_atoms.is_empty()
            && self.original_storage_roots.is_empty()
            && !self.is_borrowed_entry_identity(identity)
            && !crate::storage::structural_storage::identity_has_cells(
                &self.reference_referents,
                identity,
            )
            && !crate::storage::structural_storage::identity_has_cells(
                &self.structural_host_atoms,
                identity,
            )
            && !crate::storage::structural_storage::identity_has_cells(
                &self.structural_element_view_fields,
                identity,
            )
            && !crate::storage::structural_storage::identity_has_cells(
                &self.structural_primitive_storage,
                identity,
            )
            && !(self.structural_scalar_fields.may_have_residents()
                && crate::storage::structural_storage::identity_has_cells(
                    &self.structural_scalar_fields,
                    identity,
                ))
            && !(self.byte_storage_may_have_residents
                && crate::storage::structural_storage::identity_has_cells(
                    &self.structural_byte_storage,
                    identity,
                ))
    }

    #[inline]
    pub(super) fn subtree_is_plain_inline_local(
        &self,
        place: PlaceId,
        root: &StructuralRuntimePlace,
        allow_borrowed_entry: bool,
    ) -> bool {
        !crate::engine::custody::place_is_claimed(&self.live_claims, place)
            && !self.linear_homes.contains_key(&place)
            && !self.scalar_array_values.contains_key(&place)
            && !self.byte_sequence_values.contains_key(&place)
            && !self.element_view_values.contains_key(&place)
            && !self.primitive_loan_values.contains_key(&place)
            && !self.aggregate_argument_backings.contains_key(&place)
            && self.structural_primitive_entry_places.is_empty()
            && self.provider_storage.descriptors.is_empty()
            && self.provider_storage.completed_profiles.is_empty()
            && self.package_owner_storage.is_empty()
            && self.access_view_occurrences.is_empty()
            && self.component_byte_arrays.is_empty()
            && self.component_lent_host_atoms.is_empty()
            && self.original_storage_roots.is_empty()
            && (allow_borrowed_entry || !self.is_borrowed_entry_identity(root.opaque_identity))
            && !crate::storage::structural_storage::identity_has_cells(
                &self.structural_host_atoms,
                root.opaque_identity,
            )
            && !self.contains_resident_cells(root)
            && (self.reference_referents.is_empty()
                || crate::storage::structural_storage::cells(&self.reference_referents, root)
                    .next()
                    .is_none())
            && (self.structural_byte_descriptors.is_empty()
                || crate::storage::structural_storage::cells(
                    &self.structural_byte_descriptors,
                    root,
                )
                .next()
                .is_none())
            && (self.structural_byte_sequence_fields.is_empty()
                || crate::storage::structural_storage::cells(
                    &self.structural_byte_sequence_fields,
                    root,
                )
                .next()
                .is_none())
            && (self.structural_element_view_fields.is_empty()
                || crate::storage::structural_storage::cells(
                    &self.structural_element_view_fields,
                    root,
                )
                .next()
                .is_none())
            && (self.structural_primitive_storage.is_empty()
                || crate::storage::structural_storage::cells(
                    &self.structural_primitive_storage,
                    root,
                )
                .next()
                .is_none())
    }

    #[inline]
    pub(super) fn exec_fast_establish_primitive_local(
        &mut self,
        place: PlaceId,
        structural_type: StructuralTypeId,
        value_slot: usize,
        scalar_type: ScalarType,
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        if self.result_place_in_use(place) {
            return Ok(None);
        }
        let Some(scalar) = self.values.get_dense(value_slot) else {
            return Ok(None);
        };
        if scalar.scalar_type() != scalar_type || !terminal_scalar_belongs_to_type(scalar) {
            return Err(malformed());
        }
        let scalar = scalar.clone();
        let mut budget = self.reserve_cell_budget(2)?;
        let identity = self.local_structural_identities.allocate()?;
        let view = TerminalStructuralValue::minted(identity, structural_type, Vec::new());
        let storage_key = StructuralRuntimePlace {
            opaque_identity: identity,
            path: Vec::new(),
        };
        self.structural_primitive_storage
            .insert_funded(storage_key, scalar, &mut budget)?;
        self.structural_values
            .insert_funded(place, view, &mut budget)?;
        Ok(Some(OperationFlow::Advance))
    }

    #[inline]
    pub(super) fn exec_fast_establish_scalar_array(
        &mut self,
        place: PlaceId,
        structural_type: StructuralTypeId,
        scalar_type: ScalarType,
        element_slots: &[usize],
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        if self.structural_values.contains_key(&place)
            || self.scalar_array_values.contains_key(&place)
        {
            return Ok(None);
        }
        let contents = element_slots.iter().map(|slot| {
            let value = self.values.get_dense(*slot).ok_or_else(malformed)?;
            if value.scalar_type() != scalar_type {
                return Err(malformed());
            }
            Ok(value.clone())
        });
        let packed = crate::storage::scalar_array::PackedScalarArrayValue::collect(
            structural_type,
            Vec::new(),
            u64::try_from(element_slots.len()).map_err(|_| malformed())?,
            contents,
            self.account.as_ref(),
        )?;
        self.scalar_array_values.publish_packed(place, packed)?;
        Ok(Some(OperationFlow::Advance))
    }

    #[inline]
    pub(super) fn exec_fast_byte_sequence_length(
        &mut self,
        destination: &usize,
        source: &PlaceId,
        expected_type: &StructuralTypeId,
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        let Some(selected) = self.structural_values.get(source) else {
            return Ok(None);
        };
        if selected.structural_type != *expected_type {
            return Ok(None);
        }
        let length = match self.byte_sequence_values.get(source) {
            Some(crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                bytes,
            )) if bytes.matches_descriptor_home(selected) => bytes.len(),
            Some(crate::storage::byte_sequences::binding::ByteSequenceBinding::Representation(
                view,
            )) if view.matches_descriptor_home(selected) => view.len(),
            None
            | Some(
                crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(_)
                | crate::storage::byte_sequences::binding::ByteSequenceBinding::Representation(_)
                | crate::storage::byte_sequences::binding::ByteSequenceBinding::MutableArray {
                    ..
                }
                | crate::storage::byte_sequences::binding::ByteSequenceBinding::MutableField {
                    ..
                }
                | crate::storage::byte_sequences::binding::ByteSequenceBinding::MutableOwner {
                    ..
                },
            ) => return Ok(None),
        };
        let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is valid");
        self.values.set_dense(
            *destination,
            TerminalScalarValue::Integer {
                scalar_type: u64_type,
                value: IntegerValue::Unsigned(length as u128),
            },
        )?;
        Ok(Some(OperationFlow::Advance))
    }

    #[inline]
    pub(super) fn exec_fast_byte_sequence_read(
        &mut self,
        operation: FastByteSequenceReadOp,
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        let destination = &operation.dst;
        let source = &operation.source;
        let expected_type = &operation.expected_type;
        let index_slot = &operation.index_slot;
        let length_slot = &operation.length_slot;
        let result_int_type = &operation.result_int_type;
        let width = &operation.width;
        let Some(selected) = self.structural_values.get(source) else {
            return Ok(None);
        };
        if selected.structural_type != *expected_type {
            return Ok(None);
        }
        let Some(crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(bytes)) =
            self.byte_sequence_values.get(source)
        else {
            return Ok(None);
        };
        if !bytes.matches_descriptor_home(selected) {
            return Ok(None);
        }
        let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is valid");
        let (
            Some(TerminalScalarValue::Integer {
                scalar_type: index_ty,
                value: IntegerValue::Unsigned(raw_index),
            }),
            Some(TerminalScalarValue::Integer {
                scalar_type: length_ty,
                value: IntegerValue::Unsigned(raw_length),
            }),
        ) = (
            self.values.get_dense(*index_slot),
            self.values.get_dense(*length_slot),
        )
        else {
            return Ok(None);
        };
        if *index_ty != u64_type || *length_ty != u64_type {
            return Ok(None);
        }
        let slice = bytes.bytes();
        let Ok(start) = usize::try_from(*raw_index) else {
            return Ok(None);
        };
        let width_usize = usize::from(*width);
        if *raw_length != slice.len() as u128
            || start > slice.len()
            || width_usize > slice.len() - start
        {
            return Ok(None);
        }
        let assembled: u64 = if *width == 1 {
            u64::from(slice[start])
        } else if *width == 4 {
            u64::from(u32::from_le_bytes(
                slice[start..start + 4]
                    .try_into()
                    .expect("checked 4-byte window"),
            ))
        } else if *width == 8 {
            u64::from_le_bytes(
                slice[start..start + 8]
                    .try_into()
                    .expect("checked 8-byte window"),
            )
        } else {
            return Ok(None);
        };
        self.values.set_dense(
            *destination,
            TerminalScalarValue::Integer {
                scalar_type: *result_int_type,
                value: IntegerValue::Unsigned(u128::from(assembled)),
            },
        )?;
        Ok(Some(OperationFlow::Advance))
    }

    #[inline]
    pub(super) fn exec_fast_element_view_length(
        &mut self,
        destination: &usize,
        source: &PlaceId,
        expected_type: &StructuralTypeId,
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        let Some(selected) = self.structural_values.get(source) else {
            return Ok(None);
        };
        if selected.structural_type != *expected_type {
            return Ok(None);
        }
        let Some(view) = self.element_view_values.get(source) else {
            return Ok(None);
        };
        if !view.matches_descriptor_home(selected) {
            return Ok(None);
        }
        let u64_type = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is valid");
        self.values.set_dense(
            *destination,
            TerminalScalarValue::Integer {
                scalar_type: u64_type,
                value: IntegerValue::Unsigned(view.len() as u128),
            },
        )?;
        Ok(Some(OperationFlow::Advance))
    }

    #[inline]
    fn clone_scalar_fast(value: &TerminalScalarValue) -> TerminalScalarValue {
        match value {
            TerminalScalarValue::Integer { scalar_type, value } => TerminalScalarValue::Integer {
                scalar_type: *scalar_type,
                value: *value,
            },
            TerminalScalarValue::UnsizedBoolean(bits) => TerminalScalarValue::UnsizedBoolean(*bits),
            TerminalScalarValue::BooleanBits(bits, width) => {
                TerminalScalarValue::BooleanBits(*bits, *width)
            }
            TerminalScalarValue::IeeeFloat(float) => TerminalScalarValue::IeeeFloat(*float),
            TerminalScalarValue::UndeterminedNaN(format) => {
                TerminalScalarValue::UndeterminedNaN(*format)
            }
            TerminalScalarValue::Callable {
                contract,
                descriptor,
            } => TerminalScalarValue::Callable {
                contract: *contract,
                descriptor: *descriptor,
            },
            TerminalScalarValue::HostAddress {
                scalar_type,
                address,
            } => TerminalScalarValue::HostAddress {
                scalar_type: *scalar_type,
                address: *address,
            },
            TerminalScalarValue::WideInteger { .. } => Self::clone_wide_scalar_cold(value),
        }
    }

    #[cold]
    fn clone_wide_scalar_cold(value: &TerminalScalarValue) -> TerminalScalarValue {
        value.clone()
    }

    #[inline]
    fn scalar_matches_type(value: &TerminalScalarValue, expected: &ScalarType) -> bool {
        match (value, expected) {
            (TerminalScalarValue::Integer { scalar_type, .. }, ScalarType::Integer(exp)) => {
                *scalar_type == *exp
            }
            (TerminalScalarValue::UnsizedBoolean(_), ScalarType::UnsizedBoolean) => true,
            (TerminalScalarValue::BooleanBits(_, width), ScalarType::BooleanBits(exp)) => {
                *width == *exp
            }
            _ => Self::scalar_matches_type_cold(value, expected),
        }
    }

    #[cold]
    fn scalar_matches_type_cold(value: &TerminalScalarValue, expected: &ScalarType) -> bool {
        value.scalar_type() == *expected
    }

    #[inline(always)]
    fn resolve_verified_whole_place(
        &self,
        place: PlaceId,
        expected_type: StructuralTypeId,
        verified_place: &mut Option<(PlaceId, StructuralTypeId, u64)>,
    ) -> Option<u64> {
        if let Some((verified_id, verified_type, owner_identity)) = *verified_place
            && verified_id == place
            && verified_type == expected_type
        {
            return Some(owner_identity);
        }
        let sv = self.structural_values.get(&place)?;
        if sv.structural_type == expected_type && sv.path.is_empty() {
            let owner_identity = sv.opaque_identity;
            *verified_place = Some((place, expected_type, owner_identity));
            Some(owner_identity)
        } else {
            None
        }
    }

    #[cold]
    #[inline(never)]
    fn execute_hot_structural_op_cold(
        &mut self,
        operation: crate::embedding::program::body_view::LazyOperation<'_>,
    ) -> Result<(), TerminalInterpretError> {
        let operation = operation.resolve().ok_or_else(malformed)?;
        let operation = operation.as_ref();
        let selected = self.select_operation_projections(operation)?;
        crate::engine::execution::validate_projected_operation(operation, selected.as_ref())?;
        let operation = selected.as_ref();
        if Self::scalar_trace_enabled() {
            self.trace_scalar_state(format_args!("before operation {:?}", operation.kind));
        }
        if let OperationKind::PrimitiveScalarRead { source, ref path } = operation.kind {
            self.execute_primitive_read(operation, source, path)?;
            Ok(())
        } else if let OperationKind::WriteOnlyPrimitiveStore {
            destination,
            value,
            ref path,
            ..
        } = operation.kind
        {
            self.execute_primitive_store(operation, destination, value, path)?;
            Ok(())
        } else if matches!(
            operation.kind,
            OperationKind::StructuralScalarFieldStore { .. }
        ) {
            let _ = self.execute_structural_scalar_field_store(operation)?;
            Ok(())
        } else {
            Err(malformed())
        }
    }

    #[inline(always)]
    pub(super) fn exec_fast_record_field_read(
        &mut self,
        destination: &usize,
        source: &PlaceId,
        expected_type: &StructuralTypeId,
        field: &StructuralFieldId,
        scalar_type: &ScalarType,
        original_op: crate::embedding::program::body_view::LazyOperation<'_>,
        plain_env_clean: &mut bool,
        verified_place: &mut Option<(PlaceId, StructuralTypeId, u64)>,
    ) -> Result<(), TerminalInterpretError> {
        if (*plain_env_clean
            || (self.package_owner_storage.is_empty()
                && self.aggregate_argument_backings.is_empty()
                && self.reference_referents.is_empty()))
            && let Some(owner_identity) =
                self.resolve_verified_whole_place(*source, *expected_type, verified_place)
            && let Some((chunk_index, entry_index)) = self.fast_field_table.get(
                self.structural_scalar_fields.version(),
                owner_identity,
                field.get(),
            )
            && let Some(stored) = self
                .structural_scalar_fields
                .get_local_at(chunk_index, entry_index)
        {
            match (stored, scalar_type) {
                (
                    TerminalScalarValue::Integer {
                        scalar_type: st,
                        value: iv,
                    },
                    ScalarType::Integer(exp),
                ) if super::integer_types_equal(*st, *exp) => {
                    let (st, iv) = (*st, *iv);
                    self.values.set_dense_int_fast(*destination, st, iv)?;
                    return Ok(());
                }
                (TerminalScalarValue::BooleanBits(bits, width), ScalarType::BooleanBits(exp))
                    if *width == *exp =>
                {
                    let (bits, width) = (*bits, *width);
                    self.values.set_dense_bool_fast(*destination, bits, width)?;
                    return Ok(());
                }
                _ => {}
            }
        }
        *plain_env_clean = false;
        *verified_place = None;
        self.exec_fast_record_field_read_slow(
            destination,
            source,
            expected_type,
            field,
            scalar_type,
            original_op,
        )
    }

    #[cold]
    #[inline(never)]
    fn exec_fast_record_field_read_slow(
        &mut self,
        destination: &usize,
        source: &PlaceId,
        expected_type: &StructuralTypeId,
        field: &StructuralFieldId,
        scalar_type: &ScalarType,
        original_op: crate::embedding::program::body_view::LazyOperation<'_>,
    ) -> Result<(), TerminalInterpretError> {
        if !self.package_owner_storage.is_empty()
            || (!self.aggregate_argument_backings.is_empty()
                && self.aggregate_argument_backings.contains_key(source))
        {
            return self.execute_hot_structural_op_cold(original_op);
        }
        let Some(sv) = self.structural_values.get(source) else {
            return self.execute_hot_structural_op_cold(original_op);
        };
        if sv.structural_type != *expected_type
            || (!self.reference_referents.is_empty()
                && crate::storage::structural_storage::identity_has_cells(
                    &self.reference_referents,
                    sv.opaque_identity,
                ))
        {
            return self.execute_hot_structural_op_cold(original_op);
        }
        if sv.path.is_empty() {
            let version = self.structural_scalar_fields.version();
            let identity = sv.opaque_identity;
            if let Some((chunk_index, entry_index)) =
                self.fast_field_table.get(version, identity, field.get())
                && let Some(stored) = self
                    .structural_scalar_fields
                    .get_local_at(chunk_index, entry_index)
            {
                if !Self::scalar_matches_type(stored, scalar_type) {
                    return Err(malformed());
                }
                let value = Self::clone_scalar_fast(stored);
                self.values.set_dense_discard(*destination, value)?;
                return Ok(());
            }
            if let Some(position) = self
                .structural_scalar_fields
                .find_local_index_by_scalar_field(
                    identity,
                    &[],
                    crate::boundary::values::StructuralFieldNamespace::Member,
                    *field,
                )
                && let Some(stored) = self
                    .structural_scalar_fields
                    .get_local_at(position.0, position.1)
            {
                if !Self::scalar_matches_type(stored, scalar_type)
                    || !terminal_scalar_belongs_to_type(stored)
                {
                    return Err(malformed());
                }
                let value = Self::clone_scalar_fast(stored);
                self.fast_field_table
                    .set(version, identity, field.get(), position);
                self.values.set_dense_discard(*destination, value)?;
                return Ok(());
            }
            let Some(cell) = self.structural_scalar_fields.get_by_scalar_field(
                identity,
                &[],
                crate::boundary::values::StructuralFieldNamespace::Member,
                *field,
            ) else {
                return self.execute_hot_structural_op_cold(original_op);
            };
            let value = cell.read()?;
            if value.scalar_type() != *scalar_type || !terminal_scalar_belongs_to_type(&value) {
                return Err(malformed());
            }
            self.values.set_dense_discard(*destination, value)?;
            return Ok(());
        }
        let Some(cell) = self.structural_scalar_fields.get_by_scalar_field(
            sv.opaque_identity,
            &sv.path,
            crate::boundary::values::StructuralFieldNamespace::Member,
            *field,
        ) else {
            return self.execute_hot_structural_op_cold(original_op);
        };
        let value = cell.read()?;
        if value.scalar_type() != *scalar_type || !terminal_scalar_belongs_to_type(&value) {
            return Err(malformed());
        }
        self.values.set_dense_discard(*destination, value)?;
        Ok(())
    }

    #[inline(always)]
    pub(super) fn exec_fast_record_field_store(
        &mut self,
        destination: &PlaceId,
        expected_type: &StructuralTypeId,
        path: &std::sync::Arc<[StructuralPathSegment]>,
        field: &StructuralFieldId,
        value_slot: &usize,
        scalar_type: &ScalarType,
        original_op: crate::embedding::program::body_view::LazyOperation<'_>,
        plain_env_clean: &mut bool,
        verified_place: &mut Option<(PlaceId, StructuralTypeId, u64)>,
    ) -> Result<(), TerminalInterpretError> {
        if path.is_empty()
            && (*plain_env_clean
                || (self.package_owner_storage.is_empty()
                    && self.provider_storage.completed_profiles.is_empty()
                    && self.original_storage_roots.is_empty()
                    && self.component_lent_host_atoms.is_empty()
                    && self.aggregate_argument_backings.is_empty()
                    && self.reference_referents.is_empty()
                    && self.structural_host_atoms.is_empty()))
            && let Some(owner_identity) =
                self.resolve_verified_whole_place(*destination, *expected_type, verified_place)
            && let Some((chunk_index, entry_index)) = self.fast_field_table.get(
                self.structural_scalar_fields.version(),
                owner_identity,
                field.get(),
            )
            && let Some(val) = self.values.get_dense(*value_slot)
        {
            match (val, scalar_type) {
                (
                    TerminalScalarValue::Integer {
                        scalar_type: st,
                        value: iv,
                    },
                    ScalarType::Integer(exp),
                ) if super::integer_types_equal(*st, *exp)
                    && super::fast_int_belongs_to_type(*st, *iv, val) =>
                {
                    let (st, iv) = (*st, *iv);
                    if self.structural_scalar_fields.write_local_int_at(
                        chunk_index,
                        entry_index,
                        st,
                        iv,
                    ) {
                        return Ok(());
                    }
                }
                (TerminalScalarValue::BooleanBits(bits, width), ScalarType::BooleanBits(exp))
                    if *width == *exp =>
                {
                    let (bits, width) = (*bits, *width);
                    if self.structural_scalar_fields.write_local_bool_at(
                        chunk_index,
                        entry_index,
                        bits,
                        width,
                    ) {
                        return Ok(());
                    }
                }
                _ => {}
            }
        }
        *plain_env_clean = false;
        *verified_place = None;
        self.exec_fast_record_field_store_slow(
            destination,
            expected_type,
            path,
            field,
            value_slot,
            scalar_type,
            original_op,
        )
    }

    #[cold]
    #[inline(never)]
    fn exec_fast_record_field_store_slow(
        &mut self,
        destination: &PlaceId,
        expected_type: &StructuralTypeId,
        path: &std::sync::Arc<[StructuralPathSegment]>,
        field: &StructuralFieldId,
        value_slot: &usize,
        scalar_type: &ScalarType,
        original_op: crate::embedding::program::body_view::LazyOperation<'_>,
    ) -> Result<(), TerminalInterpretError> {
        if !self.package_owner_storage.is_empty()
            || !self.provider_storage.completed_profiles.is_empty()
            || !self.original_storage_roots.is_empty()
            || !self.component_lent_host_atoms.is_empty()
            || (!self.aggregate_argument_backings.is_empty()
                && self.aggregate_argument_backings.contains_key(destination))
        {
            return self.execute_hot_structural_op_cold(original_op);
        }
        let Some(parent) = self.structural_values.get(destination) else {
            return self.execute_hot_structural_op_cold(original_op);
        };
        if parent.structural_type != *expected_type
            || (!self.reference_referents.is_empty()
                && crate::storage::structural_storage::identity_has_cells(
                    &self.reference_referents,
                    parent.opaque_identity,
                ))
            || (!self.structural_host_atoms.is_empty()
                && crate::storage::structural_storage::identity_has_cells(
                    &self.structural_host_atoms,
                    parent.opaque_identity,
                ))
        {
            return self.execute_hot_structural_op_cold(original_op);
        }
        let Some(val) = self.values.get_dense(*value_slot) else {
            return self.execute_hot_structural_op_cold(original_op);
        };
        if !Self::scalar_matches_type(val, scalar_type) || !terminal_scalar_belongs_to_type(val) {
            return Err(malformed());
        }
        let identity = parent.opaque_identity;
        let val = Self::clone_scalar_fast(val);
        if path.is_empty() {
            if parent.path.is_empty() {
                let version = self.structural_scalar_fields.version();
                if let Some((chunk_index, entry_index)) =
                    self.fast_field_table.get(version, identity, field.get())
                    && self.structural_scalar_fields.write_local_at(
                        chunk_index,
                        entry_index,
                        Self::clone_scalar_fast(&val),
                    )
                {
                    return Ok(());
                }
                if let Some(position) = self
                    .structural_scalar_fields
                    .find_local_index_by_scalar_field(
                        identity,
                        &[],
                        crate::boundary::values::StructuralFieldNamespace::Member,
                        *field,
                    )
                    && self.structural_scalar_fields.write_local_at(
                        position.0,
                        position.1,
                        val.clone(),
                    )
                {
                    self.fast_field_table
                        .set(version, identity, field.get(), position);
                    return Ok(());
                }
            }
            if !self
                .structural_scalar_fields
                .write_local_in_place_by_scalar_field(
                    identity,
                    &parent.path,
                    crate::boundary::values::StructuralFieldNamespace::Member,
                    *field,
                    val.clone(),
                )
            {
                let parent_path = parent.path.clone();
                let key = StructuralScalarRuntimeField::member(
                    StructuralRuntimePlace {
                        opaque_identity: identity,
                        path: parent_path,
                    },
                    *field,
                );
                if let Some(cell) = self.structural_scalar_fields.get_mut(&key) {
                    cell.write(val)?;
                } else if self.array_initialization.rows.is_empty()
                    || !self
                        .program
                        .target_layouts
                        .as_ref()
                        .is_some_and(|layouts| !layouts.overlay_fields.is_empty())
                {
                    self.structural_scalar_fields.insert(key, val)?;
                } else {
                    return self.execute_hot_structural_op_cold(original_op);
                }
            }
        } else {
            let full_path = if parent.path.is_empty() {
                path.to_vec()
            } else {
                let mut combined = Vec::with_capacity(parent.path.len() + path.len());
                combined.extend_from_slice(&parent.path);
                combined.extend_from_slice(path);
                combined
            };
            if !self
                .structural_scalar_fields
                .write_local_in_place_by_scalar_field(
                    identity,
                    &full_path,
                    crate::boundary::values::StructuralFieldNamespace::Member,
                    *field,
                    val.clone(),
                )
            {
                let key = StructuralScalarRuntimeField::member(
                    StructuralRuntimePlace {
                        opaque_identity: identity,
                        path: full_path,
                    },
                    *field,
                );
                if let Some(cell) = self.structural_scalar_fields.get_mut(&key) {
                    cell.write(val)?;
                } else if self.array_initialization.rows.is_empty()
                    || !self
                        .program
                        .target_layouts
                        .as_ref()
                        .is_some_and(|layouts| !layouts.overlay_fields.is_empty())
                {
                    self.structural_scalar_fields.insert(key, val)?;
                } else {
                    return self.execute_hot_structural_op_cold(original_op);
                }
            }
        }
        Ok(())
    }

    #[inline(always)]
    pub(super) fn exec_fast_fixed_array_read(
        &mut self,
        operation: FastFixedArrayReadOp<'_>,
        original_op: crate::embedding::program::body_view::LazyOperation<'_>,
        plain_env_clean: &mut bool,
        verified_place: &mut Option<(PlaceId, StructuralTypeId, u64)>,
    ) -> Result<(), TerminalInterpretError> {
        if (*plain_env_clean
            || (self.aggregate_argument_backings.is_empty()
                && self.reference_referents.is_empty()
                && self.package_owner_storage.is_empty()
                && self.original_storage_roots.is_empty()
                && self.element_view_values.is_empty()))
            && (self.structural_byte_storage.is_empty()
                || !operation.scalar_type.as_integer().is_some_and(|int_ty| {
                    matches!(int_ty.sign(), IntegerSign::Unsigned) && int_ty.bits() == Some(8)
                }))
            && let Some(owner_identity) = self.resolve_verified_whole_place(
                operation.source,
                operation.expected_type,
                verified_place,
            )
            && let Some(TerminalScalarValue::Integer { value: raw_idx, .. }) =
                self.values.get_dense(operation.index_slot)
        {
            let element_index = match *raw_idx {
                IntegerValue::Unsigned(unsigned_index) => u64::try_from(unsigned_index).ok(),
                IntegerValue::Signed(signed_index) if signed_index >= 0 => {
                    u64::try_from(signed_index).ok()
                }
                IntegerValue::Signed(_) => None,
            };
            if let Some(element_index) = element_index
                && element_index < operation.array_len
                && let Some((chunk_index, entry_index)) = self.fast_array_table.get(
                    self.structural_primitive_storage.version(),
                    owner_identity,
                    operation.field_identity.map(|field| field.0),
                    element_index,
                )
                && let Some(stored) = self
                    .structural_primitive_storage
                    .get_local_at(chunk_index, entry_index)
            {
                match (stored, operation.scalar_type) {
                    (
                        TerminalScalarValue::Integer {
                            scalar_type: st,
                            value: iv,
                        },
                        ScalarType::Integer(exp),
                    ) if super::integer_types_equal(*st, *exp) => {
                        let (st, iv) = (*st, *iv);
                        self.values.set_dense_int_fast(operation.dst, st, iv)?;
                        return Ok(());
                    }
                    (
                        TerminalScalarValue::BooleanBits(bits, width),
                        ScalarType::BooleanBits(exp),
                    ) if *width == *exp => {
                        let (bits, width) = (*bits, *width);
                        self.values
                            .set_dense_bool_fast(operation.dst, bits, width)?;
                        return Ok(());
                    }
                    _ => {}
                }
            }
        }
        *plain_env_clean = false;
        *verified_place = None;
        self.exec_fast_fixed_array_read_slow(operation, original_op)
    }

    #[cold]
    #[inline(never)]
    fn exec_fast_fixed_array_read_slow(
        &mut self,
        operation: FastFixedArrayReadOp<'_>,
        original_op: crate::embedding::program::body_view::LazyOperation<'_>,
    ) -> Result<(), TerminalInterpretError> {
        let destination = &operation.dst;
        let source = &operation.source;
        let expected_type = &operation.expected_type;
        let field_identity = &operation.field_identity;
        let index_slot = &operation.index_slot;
        let array_len = &operation.array_len;
        let scalar_type = operation.scalar_type;
        let is_u8 = scalar_type.as_integer().is_some_and(|int_ty| {
            int_ty.sign() == IntegerSign::Unsigned && int_ty.bits() == Some(8)
        });
        if !self.aggregate_argument_backings.is_empty()
            || !self.reference_referents.is_empty()
            || !self.package_owner_storage.is_empty()
            || (is_u8 && !self.structural_byte_storage.is_empty())
            || self.element_view_values.contains_key(source)
            || !self.original_storage_roots.is_empty()
        {
            return self.execute_hot_structural_op_cold(original_op);
        }
        let Some(parent) = self.structural_values.get(source) else {
            return self.execute_hot_structural_op_cold(original_op);
        };
        if parent.structural_type != *expected_type || !parent.path.is_empty() {
            return self.execute_hot_structural_op_cold(original_op);
        }
        let Some(TerminalScalarValue::Integer { value: raw_idx, .. }) =
            self.values.get_dense(*index_slot)
        else {
            return self.execute_hot_structural_op_cold(original_op);
        };
        let element_index = match *raw_idx {
            IntegerValue::Unsigned(unsigned_index) => {
                let Ok(index) = u64::try_from(unsigned_index) else {
                    return self.execute_hot_structural_op_cold(original_op);
                };
                index
            }
            IntegerValue::Signed(signed_index) if signed_index >= 0 => {
                let Ok(index) = u64::try_from(signed_index) else {
                    return self.execute_hot_structural_op_cold(original_op);
                };
                index
            }
            IntegerValue::Signed(_) => return self.execute_hot_structural_op_cold(original_op),
        };
        if element_index >= *array_len {
            return self.execute_hot_structural_op_cold(original_op);
        }
        let identity = parent.opaque_identity;
        let version = self.structural_primitive_storage.version();
        if let Some((chunk_index, entry_index)) = self.fast_array_table.get(
            version,
            identity,
            field_identity.map(|field| field.0),
            element_index,
        ) && let Some(stored) = self
            .structural_primitive_storage
            .get_local_at(chunk_index, entry_index)
        {
            if !Self::scalar_matches_type(stored, scalar_type) {
                return Err(malformed());
            }
            let value = Self::clone_scalar_fast(stored);
            self.values.set_dense_discard(*destination, value)?;
            return Ok(());
        }
        self.scratch_array_place.opaque_identity = identity;
        self.scratch_array_place.path.clear();
        if let Some(field) = field_identity {
            self.scratch_array_place
                .path
                .push(StructuralPathSegment::Field(*field));
        }
        self.scratch_array_place
            .path
            .push(StructuralPathSegment::FixedIndex(element_index));
        if let Some(position) = self
            .structural_primitive_storage
            .find_local_index(&self.scratch_array_place)
            && let Some(stored) = self
                .structural_primitive_storage
                .get_local_at(position.0, position.1)
        {
            if stored.scalar_type() != *scalar_type || !terminal_scalar_belongs_to_type(stored) {
                return Err(malformed());
            }
            let value = Self::clone_scalar_fast(stored);
            self.fast_array_table.set(
                version,
                identity,
                field_identity.map(|field| field.0),
                *array_len,
                element_index,
                position,
            );
            self.values.set_dense_discard(*destination, value)?;
            return Ok(());
        }
        let Some(cell) = self
            .structural_primitive_storage
            .get(&self.scratch_array_place)
        else {
            return self.execute_hot_structural_op_cold(original_op);
        };
        let value = cell.read()?;
        if value.scalar_type() != *scalar_type || !terminal_scalar_belongs_to_type(&value) {
            return Err(malformed());
        }
        self.values.set_dense(*destination, value)?;
        Ok(())
    }

    #[inline(always)]
    pub(super) fn exec_fast_fixed_array_store(
        &mut self,
        operation: FastFixedArrayStoreOp<'_>,
        original_op: crate::embedding::program::body_view::LazyOperation<'_>,
        plain_env_clean: &mut bool,
        verified_place: &mut Option<(PlaceId, StructuralTypeId, u64)>,
    ) -> Result<(), TerminalInterpretError> {
        if (*plain_env_clean
            || (self.aggregate_argument_backings.is_empty()
                && self.reference_referents.is_empty()
                && self.package_owner_storage.is_empty()
                && self.element_view_values.is_empty()
                && self.original_storage_roots.is_empty()
                && self.component_lent_host_atoms.is_empty()
                && self.structural_host_atoms.is_empty()
                && self.provider_storage.completed_profiles.is_empty()))
            && (self.structural_byte_storage.is_empty()
                || !operation.scalar_type.as_integer().is_some_and(|int_ty| {
                    matches!(int_ty.sign(), IntegerSign::Unsigned) && int_ty.bits() == Some(8)
                }))
            && let Some(owner_identity) = self.resolve_verified_whole_place(
                operation.destination,
                operation.expected_type,
                verified_place,
            )
            && let Some(TerminalScalarValue::Integer { value: raw_idx, .. }) =
                self.values.get_dense(operation.index_slot)
        {
            let element_index = match *raw_idx {
                IntegerValue::Unsigned(unsigned_index) => u64::try_from(unsigned_index).ok(),
                IntegerValue::Signed(signed_index) if signed_index >= 0 => {
                    u64::try_from(signed_index).ok()
                }
                IntegerValue::Signed(_) => None,
            };
            if let Some(element_index) = element_index
                && element_index < operation.array_len
                && let Some((chunk_index, entry_index)) = self.fast_array_table.get(
                    self.structural_primitive_storage.version(),
                    owner_identity,
                    operation.field_identity.map(|field| field.0),
                    element_index,
                )
                && let Some(val) = self.values.get_dense(operation.value_slot)
            {
                match (val, operation.scalar_type) {
                    (
                        TerminalScalarValue::Integer {
                            scalar_type: st,
                            value: iv,
                        },
                        ScalarType::Integer(exp),
                    ) if super::integer_types_equal(*st, *exp)
                        && super::fast_int_belongs_to_type(*st, *iv, val) =>
                    {
                        let (st, iv) = (*st, *iv);
                        if self.structural_primitive_storage.write_local_int_at(
                            chunk_index,
                            entry_index,
                            st,
                            iv,
                        ) {
                            return Ok(());
                        }
                    }
                    (
                        TerminalScalarValue::BooleanBits(bits, width),
                        ScalarType::BooleanBits(exp),
                    ) if *width == *exp => {
                        let (bits, width) = (*bits, *width);
                        if self.structural_primitive_storage.write_local_bool_at(
                            chunk_index,
                            entry_index,
                            bits,
                            width,
                        ) {
                            return Ok(());
                        }
                    }
                    _ => {}
                }
            }
        }
        *plain_env_clean = false;
        *verified_place = None;
        self.exec_fast_fixed_array_store_slow(operation, original_op)
    }

    #[cold]
    #[inline(never)]
    fn exec_fast_fixed_array_store_slow(
        &mut self,
        operation: FastFixedArrayStoreOp<'_>,
        original_op: crate::embedding::program::body_view::LazyOperation<'_>,
    ) -> Result<(), TerminalInterpretError> {
        let destination = &operation.destination;
        let expected_type = &operation.expected_type;
        let field_identity = &operation.field_identity;
        let index_slot = &operation.index_slot;
        let value_slot = &operation.value_slot;
        let array_len = &operation.array_len;
        let scalar_type = operation.scalar_type;
        let is_u8 = scalar_type.as_integer().is_some_and(|int_ty| {
            int_ty.sign() == IntegerSign::Unsigned && int_ty.bits() == Some(8)
        });
        if !self.aggregate_argument_backings.is_empty()
            || !self.reference_referents.is_empty()
            || !self.package_owner_storage.is_empty()
            || (is_u8 && !self.structural_byte_storage.is_empty())
            || self.element_view_values.contains_key(destination)
            || !self.original_storage_roots.is_empty()
            || !self.component_lent_host_atoms.is_empty()
            || !self.structural_host_atoms.is_empty()
            || !self.provider_storage.completed_profiles.is_empty()
        {
            return self.execute_hot_structural_op_cold(original_op);
        }
        let Some(parent) = self.structural_values.get(destination) else {
            return self.execute_hot_structural_op_cold(original_op);
        };
        if parent.structural_type != *expected_type || !parent.path.is_empty() {
            return self.execute_hot_structural_op_cold(original_op);
        }
        let Some(TerminalScalarValue::Integer { value: raw_idx, .. }) =
            self.values.get_dense(*index_slot)
        else {
            return self.execute_hot_structural_op_cold(original_op);
        };
        let element_index = match *raw_idx {
            IntegerValue::Unsigned(unsigned_index) => {
                let Ok(index) = u64::try_from(unsigned_index) else {
                    return self.execute_hot_structural_op_cold(original_op);
                };
                index
            }
            IntegerValue::Signed(signed_index) if signed_index >= 0 => {
                let Ok(index) = u64::try_from(signed_index) else {
                    return self.execute_hot_structural_op_cold(original_op);
                };
                index
            }
            IntegerValue::Signed(_) => return self.execute_hot_structural_op_cold(original_op),
        };
        if element_index >= *array_len {
            return self.execute_hot_structural_op_cold(original_op);
        }
        let Some(val) = self.values.get_dense(*value_slot) else {
            return self.execute_hot_structural_op_cold(original_op);
        };
        if !Self::scalar_matches_type(val, scalar_type) || !terminal_scalar_belongs_to_type(val) {
            return Err(malformed());
        }
        let identity = parent.opaque_identity;
        let version = self.structural_primitive_storage.version();
        let val = Self::clone_scalar_fast(val);
        if let Some((chunk_index, entry_index)) = self.fast_array_table.get(
            version,
            identity,
            field_identity.map(|field| field.0),
            element_index,
        ) && self.structural_primitive_storage.write_local_at(
            chunk_index,
            entry_index,
            Self::clone_scalar_fast(&val),
        ) {
            return Ok(());
        }
        self.scratch_array_place.opaque_identity = identity;
        self.scratch_array_place.path.clear();
        if let Some(field) = field_identity {
            self.scratch_array_place
                .path
                .push(StructuralPathSegment::Field(*field));
        }
        self.scratch_array_place
            .path
            .push(StructuralPathSegment::FixedIndex(element_index));
        if let Some(position) = self
            .structural_primitive_storage
            .find_local_index(&self.scratch_array_place)
            && self
                .structural_primitive_storage
                .write_local_at(position.0, position.1, val.clone())
        {
            self.fast_array_table.set(
                version,
                identity,
                field_identity.map(|field| field.0),
                *array_len,
                element_index,
                position,
            );
        } else if let Some(cell) = self
            .structural_primitive_storage
            .get_mut(&self.scratch_array_place)
        {
            cell.write(val)?;
        } else if self.array_initialization.rows.is_empty() {
            self.structural_primitive_storage
                .insert(self.scratch_array_place.clone(), val)?;
        } else {
            return self.execute_hot_structural_op_cold(original_op);
        }
        Ok(())
    }

    #[inline]
    pub(super) fn exec_fast_establish_scalar_case(
        &mut self,
        place: &PlaceId,
        structural_type: &StructuralTypeId,
        result_case: &semantic_vocabulary::StructuralCaseId,
        is_affine: &bool,
        fields: &[(
            crate::boundary::values::StructuralFieldNamespace,
            StructuralFieldId,
            usize,
            ScalarType,
        )],
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        if self.structural_values.contains_key(place)
            || self.scalar_array_values.contains_key(place)
        {
            return Ok(None);
        }
        for &(_, _, source, expected) in fields {
            let Some(value) = self.values.get_dense(source) else {
                return Ok(None);
            };
            if value.scalar_type() != expected || !terminal_scalar_belongs_to_type(value) {
                return Err(malformed());
            }
        }
        let mut budget = self.reserve_cell_budget(2 + fields.len())?;
        let identity = self.local_structural_identities.allocate()?;
        let value = TerminalStructuralValue::minted(identity, *structural_type, Vec::new());
        let root = StructuralRuntimePlace {
            opaque_identity: identity,
            path: Vec::new(),
        };
        self.structural_cases.insert_funded(
            root.clone(),
            crate::embedding::boundary_inputs::case_membership::StructuralCaseContents {
                structural_type: *structural_type,
                case: *result_case,
            },
            &mut budget,
        )?;
        for &(namespace, field, source, _) in fields {
            let scalar = self.values.get_dense(source).ok_or_else(malformed)?;
            self.structural_scalar_fields.insert_funded(
                StructuralScalarRuntimeField {
                    parent: root.clone(),
                    namespace,
                    field,
                },
                scalar.clone(),
                &mut budget,
            )?;
        }
        self.structural_values
            .insert_funded(*place, value, &mut budget)?;
        if *is_affine {
            self.live_affine_frontier
                .insert(terminal_psi::StructuralAffineDiscard {
                    place: *place,
                    path: Vec::new(),
                    structural_type: *structural_type,
                });
        }
        Ok(Some(OperationFlow::Advance))
    }

    #[inline]
    pub(super) fn exec_fast_store_plain_inline(
        &mut self,
        operation: FastStorePlainInlineOp<'_>,
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        let destination = &operation.destination;
        let expected_destination_type = &operation.expected_destination_type;
        let steps = operation.steps;
        let source = &operation.source;
        let expected_source_type = &operation.expected_source_type;
        let is_vacant = &operation.is_vacant;
        let source_is_affine = &operation.source_is_affine;
        let (Some(dest_val), Some(source_val)) = (
            self.structural_values.get(destination),
            self.structural_values.get(source),
        ) else {
            return Ok(None);
        };
        if dest_val.structural_type != *expected_destination_type
            || !dest_val.qualifications.is_empty()
            || !dest_val.projected_qualifications.is_empty()
            || source_val.structural_type != *expected_source_type
            || !source_val.qualifications.is_empty()
            || !source_val.projected_qualifications.is_empty()
            || !source_val.path.is_empty()
            || dest_val.opaque_identity == source_val.opaque_identity
            || !self.identity_is_plain_inline_local(*source, source_val.opaque_identity)
        {
            return Ok(None);
        }
        let dest_frontier_range =
            crate::engine::custody::frontier_place_range(&self.live_affine_frontier, *destination);
        match dest_frontier_range.len() {
            0 => {}
            1 => {
                let entry = &self.live_affine_frontier.as_slice()[dest_frontier_range.start];
                if !entry.path.is_empty() || entry.structural_type != *expected_destination_type {
                    return Ok(None);
                }
            }
            2.. => return Ok(None),
        }
        let source_frontier_index = if *source_is_affine {
            let range =
                crate::engine::custody::frontier_place_range(&self.live_affine_frontier, *source);
            if range.len() != 1 {
                return Ok(None);
            }
            let entry = &self.live_affine_frontier.as_slice()[range.start];
            if !entry.path.is_empty() || entry.structural_type != *expected_source_type {
                return Ok(None);
            }
            Some(range.start)
        } else if !crate::engine::custody::frontier_place_range(&self.live_affine_frontier, *source)
            .is_empty()
        {
            return Ok(None);
        } else {
            None
        };
        let source_root = StructuralRuntimePlace::from(source_val);
        let mut target_path = Vec::with_capacity(dest_val.path.len() + steps.len());
        target_path.extend_from_slice(&dest_val.path);
        for step in steps.iter() {
            match *step {
                FastStorePathStep::Field(identity) => {
                    target_path.push(StructuralPathSegment::Field(identity));
                }
                FastStorePathStep::FixedIndex(index) => {
                    target_path.push(StructuralPathSegment::FixedIndex(index));
                }
                FastStorePathStep::RuntimeIndex {
                    index_slot,
                    array_len,
                } => {
                    let Some(TerminalScalarValue::Integer { value: raw_idx, .. }) =
                        self.values.get_dense(index_slot)
                    else {
                        return Ok(None);
                    };
                    let element_index = match *raw_idx {
                        IntegerValue::Unsigned(unsigned_index) => {
                            let Ok(index) = u64::try_from(unsigned_index) else {
                                return Ok(None);
                            };
                            index
                        }
                        IntegerValue::Signed(signed_index) if signed_index >= 0 => {
                            let Ok(index) = u64::try_from(signed_index) else {
                                return Ok(None);
                            };
                            index
                        }
                        IntegerValue::Signed(_) => return Ok(None),
                    };
                    if element_index >= array_len {
                        return Ok(None);
                    }
                    target_path.push(StructuralPathSegment::FixedIndex(element_index));
                }
            }
        }
        let target_place = StructuralRuntimePlace {
            opaque_identity: dest_val.opaque_identity,
            path: target_path,
        };
        if !self.subtree_is_plain_inline_local(*destination, &target_place, false) {
            return Ok(None);
        }
        if *is_vacant
            && (crate::storage::structural_storage::cells(&self.structural_cases, &target_place)
                .next()
                .is_some()
                || crate::storage::structural_storage::cells(
                    &self.structural_scalar_fields,
                    &target_place,
                )
                .next()
                .is_some()
                || crate::storage::structural_storage::cells(
                    &self.structural_primitive_storage,
                    &target_place,
                )
                .next()
                .is_some()
                || crate::storage::structural_storage::cells(
                    &self.structural_byte_storage,
                    &target_place,
                )
                .next()
                .is_some()
                || crate::storage::structural_storage::identity_has_cells(
                    &self.array_initialization.rows,
                    target_place.opaque_identity,
                ))
        {
            return Ok(None);
        }
        let mut relocated_cases = Vec::new();
        for (key, case_contents) in
            crate::storage::structural_storage::cells(&self.structural_cases, &source_root)
        {
            let mut new_path = Vec::with_capacity(target_place.path.len() + key.path.len());
            new_path.extend_from_slice(&target_place.path);
            new_path.extend_from_slice(&key.path);
            relocated_cases.push((
                StructuralRuntimePlace {
                    opaque_identity: target_place.opaque_identity,
                    path: new_path,
                },
                *case_contents,
            ));
        }
        let mut relocated_fields = Vec::new();
        for (key, cell) in
            crate::storage::structural_storage::cells(&self.structural_scalar_fields, &source_root)
        {
            let crate::storage::scalar_storage::ScalarCell::Local(val) = cell else {
                return Ok(None);
            };
            let mut new_path = Vec::with_capacity(target_place.path.len() + key.parent.path.len());
            new_path.extend_from_slice(&target_place.path);
            new_path.extend_from_slice(&key.parent.path);
            relocated_fields.push((
                StructuralScalarRuntimeField {
                    parent: StructuralRuntimePlace {
                        opaque_identity: target_place.opaque_identity,
                        path: new_path,
                    },
                    namespace: key.namespace,
                    field: key.field,
                },
                val.clone(),
            ));
        }
        let mut relocated_arrays = Vec::new();
        for (key, array_state) in
            crate::storage::structural_storage::cells(&self.array_initialization.rows, &source_root)
        {
            let mut new_path = Vec::with_capacity(target_place.path.len() + key.path.len());
            new_path.extend_from_slice(&target_place.path);
            new_path.extend_from_slice(&key.path);
            relocated_arrays.push((
                StructuralRuntimePlace {
                    opaque_identity: target_place.opaque_identity,
                    path: new_path,
                },
                *array_state,
            ));
        }
        let mut relocated_bytes = Vec::new();
        for (key, stored_bytes) in
            crate::storage::structural_storage::cells(&self.structural_byte_storage, &source_root)
        {
            let Some(view) = stored_bytes.local_view() else {
                return Ok(None);
            };
            let copied =
                crate::boundary::structural_inputs::byte_arrays::storage::StructuralByteArrayStorage::new(
                    stored_bytes.structural_type,
                    crate::storage::byte_sequences::ByteSequenceView::new(
                        crate::storage::byte_sequences::storage::ByteSequenceStorage::copy(
                            view.bytes(),
                            self.account.as_ref(),
                        )?,
                    ),
                    self.account.as_ref(),
                );
            let mut new_path = Vec::with_capacity(target_place.path.len() + key.path.len());
            new_path.extend_from_slice(&target_place.path);
            new_path.extend_from_slice(&key.path);
            relocated_bytes.push((
                StructuralRuntimePlace {
                    opaque_identity: target_place.opaque_identity,
                    path: new_path,
                },
                copied,
            ));
        }
        if relocated_cases.is_empty()
            && relocated_fields.is_empty()
            && relocated_arrays.is_empty()
            && relocated_bytes.is_empty()
        {
            return Ok(None);
        }
        let array_retirement = if !*is_vacant && !self.array_initialization.rows.is_empty() {
            Some(self.array_initialization.prepare_retirement(
                &self.structural_types(),
                self.account.as_ref(),
                &target_place,
            )?)
        } else {
            None
        };
        let mut budget = self.reserve_cell_budget(
            relocated_cases.len()
                + relocated_fields.len()
                + relocated_arrays.len()
                + relocated_bytes.len(),
        )?;
        if !*is_vacant {
            self.structural_scalar_fields.prune(&target_place);
            crate::storage::structural_storage::prune_rows(
                &mut self.structural_cases,
                &target_place,
            );
            self.structural_primitive_storage.prune(&target_place);
            crate::storage::structural_storage::prune_rows(
                &mut self.structural_byte_storage,
                &target_place,
            );
            if let Some(retirement) = array_retirement {
                self.array_initialization.retire(retirement)?;
            }
        }
        for (place_key, case_contents) in relocated_cases {
            self.structural_cases
                .insert_funded(place_key, case_contents, &mut budget)?;
        }
        for (field_key, val) in relocated_fields {
            self.structural_scalar_fields
                .insert_funded(field_key, val, &mut budget)?;
        }
        for (array_key, array_state) in relocated_arrays {
            self.array_initialization
                .rows
                .insert_funded(array_key, array_state, &mut budget)?;
        }
        for (byte_key, stored_bytes) in relocated_bytes {
            self.structural_byte_storage
                .insert_funded(byte_key, stored_bytes, &mut budget)?;
        }
        if let Some(index) = source_frontier_index {
            self.live_affine_frontier.remove_range(index..index + 1);
            self.structural_values.remove(source);
            crate::storage::structural_storage::prune_rows(
                &mut self.structural_cases,
                &source_root,
            );
            self.structural_scalar_fields.prune(&source_root);
            crate::storage::structural_storage::prune_rows(
                &mut self.array_initialization.rows,
                &source_root,
            );
            crate::storage::structural_storage::prune_rows(
                &mut self.structural_byte_storage,
                &source_root,
            );
            if source_root.opaque_identity < self.storage_lifetimes.issued {
                self.retired_storage_dirty = true;
            }
        }
        Ok(Some(OperationFlow::Advance))
    }

    #[inline]
    pub(super) fn exec_fast_establish_zeroed(
        &mut self,
        place: &PlaceId,
        structural_type: &StructuralTypeId,
        is_affine: &bool,
        plan: &PrecomputedZeroedPlan,
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        if self.result_place_in_use(*place) {
            return Ok(None);
        }
        let cell_count = 1 + plan.scalar_fields.len() + plan.cases.len() + plan.arrays.len();
        let mut budget = self.reserve_cell_budget(cell_count)?;
        let identity = self.local_structural_identities.allocate()?;
        let value = TerminalStructuralValue::minted(identity, *structural_type, Vec::new());
        for (path, namespace, field_id, zero_val) in plan.scalar_fields.iter() {
            self.structural_scalar_fields.insert_funded(
                StructuralScalarRuntimeField {
                    parent: StructuralRuntimePlace {
                        opaque_identity: identity,
                        path: path.to_vec(),
                    },
                    namespace: *namespace,
                    field: *field_id,
                },
                zero_val.clone(),
                &mut budget,
            )?;
        }
        for (path, case_type, case_id) in plan.cases.iter() {
            self.structural_cases.insert_funded(
                StructuralRuntimePlace {
                    opaque_identity: identity,
                    path: path.to_vec(),
                },
                crate::embedding::boundary_inputs::case_membership::StructuralCaseContents {
                    structural_type: *case_type,
                    case: *case_id,
                },
                &mut budget,
            )?;
        }
        for (path, array_type) in plan.arrays.iter() {
            self.array_initialization.establish_zeroed_elements_funded(
                StructuralRuntimePlace {
                    opaque_identity: identity,
                    path: path.to_vec(),
                },
                *array_type,
                &mut budget,
            )?;
        }
        self.structural_values
            .insert_funded(*place, value, &mut budget)?;
        if *is_affine {
            self.live_affine_frontier
                .insert(terminal_psi::StructuralAffineDiscard {
                    place: *place,
                    path: Vec::new(),
                    structural_type: *structural_type,
                });
        }
        Ok(Some(OperationFlow::Advance))
    }

    /// A whole move needs one complete affine owner with no companion storage.
    fn plain_move_root(&self, place: PlaceId, type_id: StructuralTypeId) -> Option<(usize, u64)> {
        let value = self.structural_values.get(&place)?;
        if value.structural_type != type_id
            || !value.path.is_empty()
            || !value.qualifications.is_empty()
            || !value.projected_qualifications.is_empty()
            || self.scalar_array_values.contains_key(&place)
            || self.byte_sequence_values.contains_key(&place)
            || self.element_view_values.contains_key(&place)
            || self.primitive_loan_values.contains_key(&place)
            || self.is_borrowed_entry_identity(value.opaque_identity)
        {
            return None;
        }
        let range = crate::engine::custody::frontier_place_range(&self.live_affine_frontier, place);
        let [owner] = &self.live_affine_frontier.as_slice()[range.clone()] else {
            return None;
        };
        (owner.path.is_empty() && owner.structural_type == type_id)
            .then_some((range.start, value.opaque_identity))
    }

    #[inline]
    pub(super) fn exec_fast_move_plain_value(
        &mut self,
        source: &PlaceId,
        target: PlainMoveTarget,
        structural_type: &StructuralTypeId,
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        let Some((index, from)) = self.plain_move_root(*source, *structural_type) else {
            return Ok(None);
        };
        if !self.identity_is_plain_inline_local(*source, from) {
            return Ok(None);
        }
        let mut budget = match target {
            PlainMoveTarget::Result(place) => {
                if self.result_place_in_use(place) {
                    return Ok(None);
                }
                self.reserve_cell_budget(1)?
            }
            PlainMoveTarget::VacantLocal(place) => {
                let Some((_, to)) = self.plain_move_root(place, *structural_type) else {
                    return Ok(None);
                };
                if !self.identity_is_plain_inline_local(place, to)
                    || !self.borrowed_entry_storage.is_empty()
                    || !self.exclusive_move_roots(*source, from, place, to)
                {
                    return Ok(None);
                }
                None
            }
        };
        let moved = self
            .structural_values
            .remove(source)
            .expect("checked live source");
        self.live_affine_frontier.remove_range(index..index + 1);
        match target {
            PlainMoveTarget::Result(place) => {
                self.structural_values
                    .insert_funded(place, moved, &mut budget)?;
                self.live_affine_frontier
                    .insert(terminal_psi::StructuralAffineDiscard {
                        place,
                        path: Vec::new(),
                        structural_type: *structural_type,
                    });
            }
            PlainMoveTarget::VacantLocal(place) => {
                // Keep the destination's paid row and whole frontier entry.
                let displaced = std::mem::replace(
                    self.structural_values
                        .get_mut(&place)
                        .expect("checked local"),
                    moved,
                );
                if displaced.opaque_identity < self.storage_lifetimes.issued {
                    self.retired_storage_dirty = true;
                }
            }
        }
        Ok(Some(OperationFlow::Advance))
    }

    #[inline]
    pub(super) fn exec_fast_copy_plain_inline(
        &mut self,
        source: &PlaceId,
        expected_source_type: &StructuralTypeId,
        parent_field: &Option<terminal_psi::TerminalIdentityIndex>,
        result_place: &PlaceId,
        result_type: &StructuralTypeId,
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        if self.result_place_in_use(*result_place) {
            return Ok(None);
        }
        let Some(source_val) = self.structural_values.get(source) else {
            return Ok(None);
        };
        if source_val.structural_type != *expected_source_type
            || !source_val.qualifications.is_empty()
            || !source_val.projected_qualifications.is_empty()
        {
            return Ok(None);
        }
        let mut source_path =
            Vec::with_capacity(source_val.path.len() + usize::from(parent_field.is_some()));
        source_path.extend_from_slice(&source_val.path);
        if let Some(field_identity) = *parent_field {
            source_path.push(StructuralPathSegment::Field(field_identity));
        }
        let prefix_len = source_path.len();
        let source_root = StructuralRuntimePlace {
            opaque_identity: source_val.opaque_identity,
            path: source_path,
        };
        if !self.subtree_is_plain_inline_local(*source, &source_root, true) {
            return Ok(None);
        }
        if !self.array_initialization.rows.is_empty()
            && self
                .array_initialization
                .zero_element_type(&self.structural_types(), &source_root)?
                .is_some()
        {
            return Ok(None);
        }
        let mut copied_cases = Vec::new();
        for (key, case_contents) in
            crate::storage::structural_storage::cells(&self.structural_cases, &source_root)
        {
            copied_cases.push((key.path[prefix_len..].to_vec(), *case_contents));
        }
        let mut copied_fields = Vec::new();
        for (key, cell) in
            crate::storage::structural_storage::cells(&self.structural_scalar_fields, &source_root)
        {
            let crate::storage::scalar_storage::ScalarCell::Local(val) = cell else {
                return Ok(None);
            };
            copied_fields.push((
                key.parent.path[prefix_len..].to_vec(),
                key.namespace,
                key.field,
                val.clone(),
            ));
        }
        let mut copied_arrays = Vec::new();
        for (key, array_state) in
            crate::storage::structural_storage::cells(&self.array_initialization.rows, &source_root)
        {
            copied_arrays.push((key.path[prefix_len..].to_vec(), *array_state));
        }
        let mut copied_bytes = Vec::new();
        for (key, stored_bytes) in
            crate::storage::structural_storage::cells(&self.structural_byte_storage, &source_root)
        {
            let Some(view) = stored_bytes.local_view() else {
                return Ok(None);
            };
            let copied =
                crate::boundary::structural_inputs::byte_arrays::storage::StructuralByteArrayStorage::new(
                    stored_bytes.structural_type,
                    crate::storage::byte_sequences::ByteSequenceView::new(
                        crate::storage::byte_sequences::storage::ByteSequenceStorage::copy(
                            view.bytes(),
                            self.account.as_ref(),
                        )?,
                    ),
                    self.account.as_ref(),
                );
            copied_bytes.push((key.path[prefix_len..].to_vec(), copied));
        }
        if copied_cases.is_empty()
            && copied_fields.is_empty()
            && copied_arrays.is_empty()
            && copied_bytes.is_empty()
        {
            return Ok(None);
        }
        let mut budget = self.reserve_cell_budget(
            1 + copied_cases.len() + copied_fields.len() + copied_arrays.len() + copied_bytes.len(),
        )?;
        let identity = self.local_structural_identities.allocate()?;
        let copied = TerminalStructuralValue::minted(identity, *result_type, Vec::new());
        for (suffix, case_contents) in copied_cases {
            self.structural_cases.insert_funded(
                StructuralRuntimePlace {
                    opaque_identity: identity,
                    path: suffix,
                },
                case_contents,
                &mut budget,
            )?;
        }
        for (suffix, namespace, field_id, val) in copied_fields {
            self.structural_scalar_fields.insert_funded(
                StructuralScalarRuntimeField {
                    parent: StructuralRuntimePlace {
                        opaque_identity: identity,
                        path: suffix,
                    },
                    namespace,
                    field: field_id,
                },
                val,
                &mut budget,
            )?;
        }
        for (suffix, array_state) in copied_arrays {
            self.array_initialization.rows.insert_funded(
                StructuralRuntimePlace {
                    opaque_identity: identity,
                    path: suffix,
                },
                array_state,
                &mut budget,
            )?;
        }
        for (suffix, stored_bytes) in copied_bytes {
            self.structural_byte_storage.insert_funded(
                StructuralRuntimePlace {
                    opaque_identity: identity,
                    path: suffix,
                },
                stored_bytes,
                &mut budget,
            )?;
        }
        self.structural_values
            .insert_funded(*result_place, copied, &mut budget)?;
        Ok(Some(OperationFlow::Advance))
    }

    pub(super) fn execute_fast_establish_plain_aggregate(
        &mut self,
        place: PlaceId,
        structural_type: StructuralTypeId,
        result_case: Option<semantic_vocabulary::StructuralCaseId>,
        is_affine: bool,
        fields: &[FastPlainFieldInit],
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        if self.result_place_in_use(place)
            || !self.provider_storage.descriptors.is_empty()
            || !self.provider_storage.completed_profiles.is_empty()
            || !self.package_owner_storage.is_empty()
            || !self.access_view_occurrences.is_empty()
            || !self.component_byte_arrays.is_empty()
            || !self.component_lent_host_atoms.is_empty()
            || !self.original_storage_roots.is_empty()
        {
            return Ok(None);
        }
        let mut scalar_entries = Vec::new();
        let mut relocated_cases = Vec::new();
        let mut relocated_fields = Vec::new();
        let mut relocated_arrays = Vec::new();
        let mut relocated_bytes = Vec::new();
        let mut relocated_byte_fields: Vec<(
            Vec<StructuralPathSegment>,
            crate::boundary::values::StructuralFieldNamespace,
            StructuralFieldId,
            crate::storage::byte_sequences::binding::ByteSequenceBinding,
        )> = Vec::new();
        let mut relocated_byte_descriptors: Vec<(
            Vec<StructuralPathSegment>,
            StructuralTypeId,
            crate::storage::byte_sequences::ByteSequenceView,
        )> = Vec::new();
        let mut affine_sources: Vec<(PlaceId, StructuralRuntimePlace)> = Vec::new();
        let mut affine_byte_sources: Vec<(PlaceId, u64)> = Vec::new();
        for field in fields {
            match field {
                FastPlainFieldInit::Scalar {
                    namespace,
                    field: field_id,
                    value_slot,
                    scalar_type,
                } => {
                    let Some(val) = self.values.get_dense(*value_slot) else {
                        return Ok(None);
                    };
                    if val.scalar_type() != *scalar_type || !terminal_scalar_belongs_to_type(val) {
                        return Err(malformed());
                    }
                    scalar_entries.push((*namespace, *field_id, val.clone()));
                }
                FastPlainFieldInit::RestrictedScalar {
                    namespace,
                    field: field_id,
                    value_slot,
                    scalar_type,
                    restriction,
                } => {
                    let Some(val) = self.values.get_dense(*value_slot) else {
                        return Ok(None);
                    };
                    if val.scalar_type() != *scalar_type
                        || !terminal_scalar_belongs_to_type(val)
                        || !val.satisfies_field(restriction)
                    {
                        return Err(malformed());
                    }
                    scalar_entries.push((*namespace, *field_id, val.clone()));
                }
                FastPlainFieldInit::ImmutableByteField {
                    namespace,
                    field: field_id,
                    source,
                    expected_type,
                    field_type,
                    source_is_affine,
                } => {
                    let Some(source_val) = self.structural_values.get(source) else {
                        return Ok(None);
                    };
                    if source_val.structural_type != *expected_type
                        || !source_val.path.is_empty()
                        || !source_val.qualifications.is_empty()
                        || !source_val.projected_qualifications.is_empty()
                        || crate::engine::custody::place_is_claimed(&self.live_claims, *source)
                        || self.linear_homes.contains_key(source)
                        || self.scalar_array_values.contains_key(source)
                        || self.element_view_values.contains_key(source)
                        || self.aggregate_argument_backings.contains_key(source)
                    {
                        return Ok(None);
                    }
                    let Some(
                        crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                            bytes,
                        ),
                    ) = self.byte_sequence_values.get(source)
                    else {
                        return Ok(None);
                    };
                    if !bytes.matches_descriptor_home(source_val) {
                        return Ok(None);
                    }
                    if !field_type.byte_predicates().holds_for(bytes.bytes()) {
                        return Err(malformed());
                    }
                    let range = crate::engine::custody::frontier_place_range(
                        &self.live_affine_frontier,
                        *source,
                    );
                    if *source_is_affine {
                        if range.len() != 1 {
                            return Ok(None);
                        }
                        let entry = &self.live_affine_frontier.as_slice()[range.start];
                        if !entry.path.is_empty() || entry.structural_type != *expected_type {
                            return Ok(None);
                        }
                    } else if !range.is_empty() {
                        return Ok(None);
                    }
                    relocated_byte_fields.push((
                        Vec::new(),
                        *namespace,
                        *field_id,
                        crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                            bytes.clone(),
                        ),
                    ));
                    if *source_is_affine {
                        affine_byte_sources.push((*source, source_val.opaque_identity));
                    }
                }
                FastPlainFieldInit::ImmutableByteDescriptor {
                    path,
                    source,
                    expected_type,
                    source_is_affine,
                } => {
                    let Some(source_val) = self.structural_values.get(source) else {
                        return Ok(None);
                    };
                    if source_val.structural_type != *expected_type
                        || !source_val.path.is_empty()
                        || !source_val.qualifications.is_empty()
                        || !source_val.projected_qualifications.is_empty()
                        || crate::engine::custody::place_is_claimed(&self.live_claims, *source)
                        || self.linear_homes.contains_key(source)
                        || self.scalar_array_values.contains_key(source)
                        || self.element_view_values.contains_key(source)
                        || self.primitive_loan_values.contains_key(source)
                        || self.aggregate_argument_backings.contains_key(source)
                        || crate::storage::structural_storage::identity_has_cells(
                            &self.structural_host_atoms,
                            source_val.opaque_identity,
                        )
                        || crate::storage::structural_storage::identity_has_cells(
                            &self.reference_referents,
                            source_val.opaque_identity,
                        )
                        || crate::storage::structural_storage::identity_has_cells(
                            &self.structural_element_view_fields,
                            source_val.opaque_identity,
                        )
                        || crate::storage::structural_storage::identity_has_cells(
                            &self.structural_primitive_storage,
                            source_val.opaque_identity,
                        )
                    {
                        return Ok(None);
                    }
                    let source_root = StructuralRuntimePlace::from(source_val);
                    let binding = if let Some(binding) = self.byte_sequence_values.get(source) {
                        binding
                    } else if let Some(binding) = self.structural_byte_descriptors.get(&source_root)
                    {
                        binding
                    } else {
                        return Ok(None);
                    };
                    let crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                        bytes,
                    ) = binding
                    else {
                        return Ok(None);
                    };
                    if !bytes.matches_descriptor_home(source_val) {
                        return Ok(None);
                    }
                    let range = crate::engine::custody::frontier_place_range(
                        &self.live_affine_frontier,
                        *source,
                    );
                    if *source_is_affine {
                        if range.len() != 1 {
                            return Ok(None);
                        }
                        let entry = &self.live_affine_frontier.as_slice()[range.start];
                        if !entry.path.is_empty() || entry.structural_type != *expected_type {
                            return Ok(None);
                        }
                    } else if !range.is_empty() {
                        return Ok(None);
                    }
                    relocated_byte_descriptors.push((path.to_vec(), *expected_type, bytes.clone()));
                    if *source_is_affine {
                        affine_sources.push((*source, source_root));
                    }
                }
                FastPlainFieldInit::ByteArray {
                    path,
                    source,
                    expected_type,
                    length,
                    source_is_affine,
                } => {
                    if self.byte_sequence_values.contains_key(source)
                        || self.element_view_values.contains_key(source)
                    {
                        return Ok(None);
                    }
                    if !*source_is_affine
                        && !self.structural_values.contains_key(source)
                        && let Some(packed) = self.scalar_array_values.get(source)
                    {
                        if packed.structural_type != *expected_type
                            || !packed.qualifications.is_empty()
                            || !packed.projected_qualifications.is_empty()
                            || packed.len() != *length
                            || crate::engine::custody::place_is_claimed(&self.live_claims, *source)
                            || self.linear_homes.contains_key(source)
                            || !crate::engine::custody::frontier_place_range(
                                &self.live_affine_frontier,
                                *source,
                            )
                            .is_empty()
                        {
                            return Ok(None);
                        }
                        let mut raw_bytes = Vec::with_capacity(*length);
                        for cell in packed.cells() {
                            let crate::storage::scalar_storage::ScalarCell::Local(
                                TerminalScalarValue::Integer {
                                    scalar_type: elem_ty,
                                    value: IntegerValue::Unsigned(byte_value),
                                },
                            ) = cell
                            else {
                                return Ok(None);
                            };
                            if elem_ty.bits() != Some(8)
                                || elem_ty.sign() != IntegerSign::Unsigned
                                || elem_ty.is_address()
                                || *byte_value > u128::from(u8::MAX)
                            {
                                return Ok(None);
                            }
                            raw_bytes.push(*byte_value as u8);
                        }
                        let copied =
                            crate::boundary::structural_inputs::byte_arrays::storage::StructuralByteArrayStorage::new(
                                *expected_type,
                                crate::storage::byte_sequences::ByteSequenceView::new(
                                    crate::storage::byte_sequences::storage::ByteSequenceStorage::copy(
                                        &raw_bytes,
                                        self.account.as_ref(),
                                    )?,
                                ),
                                self.account.as_ref(),
                            );
                        relocated_bytes.push((path.to_vec(), copied));
                        continue;
                    }
                    if self.scalar_array_values.contains_key(source) {
                        return Ok(None);
                    }
                    let Some(source_val) = self.structural_values.get(source) else {
                        return Ok(None);
                    };
                    if source_val.structural_type != *expected_type
                        || !source_val.path.is_empty()
                        || !source_val.qualifications.is_empty()
                        || !source_val.projected_qualifications.is_empty()
                        || !self.identity_is_plain_inline_local(*source, source_val.opaque_identity)
                    {
                        return Ok(None);
                    }
                    let range = crate::engine::custody::frontier_place_range(
                        &self.live_affine_frontier,
                        *source,
                    );
                    if *source_is_affine {
                        if range.len() != 1 {
                            return Ok(None);
                        }
                        let entry = &self.live_affine_frontier.as_slice()[range.start];
                        if !entry.path.is_empty() || entry.structural_type != *expected_type {
                            return Ok(None);
                        }
                    } else if !range.is_empty() {
                        return Ok(None);
                    }
                    let source_root = StructuralRuntimePlace::from(source_val);
                    let Some(stored_bytes) = self.structural_byte_storage.get(&source_root) else {
                        return Ok(None);
                    };
                    if stored_bytes.structural_type != *expected_type
                        || stored_bytes.len() != *length
                    {
                        return Ok(None);
                    }
                    let Some(view) = stored_bytes.local_view() else {
                        return Ok(None);
                    };
                    let copied =
                        crate::boundary::structural_inputs::byte_arrays::storage::StructuralByteArrayStorage::new(
                            *expected_type,
                            crate::storage::byte_sequences::ByteSequenceView::new(
                                crate::storage::byte_sequences::storage::ByteSequenceStorage::copy(
                                    view.bytes(),
                                    self.account.as_ref(),
                                )?,
                            ),
                            self.account.as_ref(),
                        );
                    relocated_bytes.push((path.to_vec(), copied));
                    if *source_is_affine {
                        affine_sources.push((*source, source_root));
                    }
                }
                FastPlainFieldInit::Structural {
                    path,
                    source,
                    expected_type,
                    source_is_affine,
                } => {
                    if self.scalar_array_values.contains_key(source)
                        || self.byte_sequence_values.contains_key(source)
                        || self.element_view_values.contains_key(source)
                    {
                        return Ok(None);
                    }
                    let Some(source_val) = self.structural_values.get(source) else {
                        return Ok(None);
                    };
                    if source_val.structural_type != *expected_type
                        || !source_val.path.is_empty()
                        || !source_val.qualifications.is_empty()
                        || !source_val.projected_qualifications.is_empty()
                        || !self.identity_is_plain_or_shared_bytes_local(
                            *source,
                            source_val.opaque_identity,
                        )
                    {
                        return Ok(None);
                    }
                    let range = crate::engine::custody::frontier_place_range(
                        &self.live_affine_frontier,
                        *source,
                    );
                    if *source_is_affine {
                        if range.len() != 1 {
                            return Ok(None);
                        }
                        let entry = &self.live_affine_frontier.as_slice()[range.start];
                        if !entry.path.is_empty() || entry.structural_type != *expected_type {
                            return Ok(None);
                        }
                    } else if !range.is_empty() {
                        return Ok(None);
                    }
                    let source_root = StructuralRuntimePlace::from(source_val);
                    let mut child_had_cells = false;
                    for (key, case_contents) in crate::storage::structural_storage::cells(
                        &self.structural_cases,
                        &source_root,
                    ) {
                        child_had_cells = true;
                        let mut new_path = Vec::with_capacity(path.len() + key.path.len());
                        new_path.extend_from_slice(path);
                        new_path.extend_from_slice(&key.path);
                        relocated_cases.push((new_path, *case_contents));
                    }
                    for (key, cell) in crate::storage::structural_storage::cells(
                        &self.structural_scalar_fields,
                        &source_root,
                    ) {
                        let crate::storage::scalar_storage::ScalarCell::Local(val) = cell else {
                            return Ok(None);
                        };
                        child_had_cells = true;
                        let mut new_path = Vec::with_capacity(path.len() + key.parent.path.len());
                        new_path.extend_from_slice(path);
                        new_path.extend_from_slice(&key.parent.path);
                        relocated_fields.push((new_path, key.namespace, key.field, val.clone()));
                    }
                    for (key, array_state) in crate::storage::structural_storage::cells(
                        &self.array_initialization.rows,
                        &source_root,
                    ) {
                        child_had_cells = true;
                        let mut new_path = Vec::with_capacity(path.len() + key.path.len());
                        new_path.extend_from_slice(path);
                        new_path.extend_from_slice(&key.path);
                        relocated_arrays.push((new_path, *array_state));
                    }
                    for (key, stored_bytes) in crate::storage::structural_storage::cells(
                        &self.structural_byte_storage,
                        &source_root,
                    ) {
                        let Some(view) = stored_bytes.local_view() else {
                            return Ok(None);
                        };
                        let copied =
                            crate::boundary::structural_inputs::byte_arrays::storage::StructuralByteArrayStorage::new(
                                stored_bytes.structural_type,
                                crate::storage::byte_sequences::ByteSequenceView::new(
                                    crate::storage::byte_sequences::storage::ByteSequenceStorage::copy(
                                        view.bytes(),
                                        self.account.as_ref(),
                                    )?,
                                ),
                                self.account.as_ref(),
                            );
                        child_had_cells = true;
                        let mut new_path = Vec::with_capacity(path.len() + key.path.len());
                        new_path.extend_from_slice(path);
                        new_path.extend_from_slice(&key.path);
                        relocated_bytes.push((new_path, copied));
                    }
                    for (key, binding) in crate::storage::structural_storage::cells(
                        &self.structural_byte_sequence_fields,
                        &source_root,
                    ) {
                        let crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                            view,
                        ) = binding
                        else {
                            return Ok(None);
                        };
                        child_had_cells = true;
                        let mut new_path = Vec::with_capacity(path.len() + key.parent.path.len());
                        new_path.extend_from_slice(path);
                        new_path.extend_from_slice(&key.parent.path);
                        relocated_byte_fields.push((
                            new_path,
                            key.namespace,
                            key.field,
                            crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                                view.clone(),
                            ),
                        ));
                    }
                    for (key, binding) in crate::storage::structural_storage::cells(
                        &self.structural_byte_descriptors,
                        &source_root,
                    ) {
                        let crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                            view,
                        ) = binding
                        else {
                            return Ok(None);
                        };
                        let Some(home) = view.descriptor_home() else {
                            return Ok(None);
                        };
                        child_had_cells = true;
                        let mut new_path = Vec::with_capacity(path.len() + key.path.len());
                        new_path.extend_from_slice(path);
                        new_path.extend_from_slice(&key.path);
                        relocated_byte_descriptors.push((
                            new_path,
                            home.structural_type,
                            view.clone(),
                        ));
                    }
                    if !child_had_cells {
                        return Ok(None);
                    }
                    if *source_is_affine {
                        affine_sources.push((*source, source_root));
                    }
                }
            }
        }
        let cell_count = 1
            + usize::from(result_case.is_some())
            + scalar_entries.len()
            + relocated_cases.len()
            + relocated_fields.len()
            + relocated_arrays.len()
            + relocated_bytes.len()
            + relocated_byte_fields.len()
            + relocated_byte_descriptors.len();
        let mut budget = self.reserve_cell_budget(cell_count)?;
        let identity = self.local_structural_identities.allocate()?;
        let value = TerminalStructuralValue::minted(identity, structural_type, Vec::new());
        let root = StructuralRuntimePlace {
            opaque_identity: identity,
            path: Vec::new(),
        };
        if let Some(case_id) = result_case {
            self.structural_cases.insert_funded(
                root.clone(),
                crate::embedding::boundary_inputs::case_membership::StructuralCaseContents {
                    structural_type,
                    case: case_id,
                },
                &mut budget,
            )?;
        }
        for (namespace, field_id, val) in scalar_entries {
            self.structural_scalar_fields.insert_funded(
                StructuralScalarRuntimeField {
                    parent: root.clone(),
                    namespace,
                    field: field_id,
                },
                val,
                &mut budget,
            )?;
        }
        for (new_path, case_contents) in relocated_cases {
            self.structural_cases.insert_funded(
                StructuralRuntimePlace {
                    opaque_identity: identity,
                    path: new_path,
                },
                case_contents,
                &mut budget,
            )?;
        }
        for (new_path, namespace, field_id, val) in relocated_fields {
            self.structural_scalar_fields.insert_funded(
                StructuralScalarRuntimeField {
                    parent: StructuralRuntimePlace {
                        opaque_identity: identity,
                        path: new_path,
                    },
                    namespace,
                    field: field_id,
                },
                val,
                &mut budget,
            )?;
        }
        for (new_path, array_state) in relocated_arrays {
            self.array_initialization.rows.insert_funded(
                StructuralRuntimePlace {
                    opaque_identity: identity,
                    path: new_path,
                },
                array_state,
                &mut budget,
            )?;
        }
        for (new_path, stored_bytes) in relocated_bytes {
            self.structural_byte_storage.insert_funded(
                StructuralRuntimePlace {
                    opaque_identity: identity,
                    path: new_path,
                },
                stored_bytes,
                &mut budget,
            )?;
        }
        for (new_path, namespace, field_id, binding) in relocated_byte_fields {
            self.structural_byte_sequence_fields.insert_funded(
                crate::boundary::values::StructuralByteSequenceRuntimeField {
                    parent: StructuralRuntimePlace {
                        opaque_identity: identity,
                        path: new_path,
                    },
                    namespace,
                    field: field_id,
                },
                binding,
                &mut budget,
            )?;
        }
        for (new_path, desc_type, view) in relocated_byte_descriptors {
            let new_home = TerminalStructuralValue {
                opaque_identity: identity,
                structural_type: desc_type,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                path: new_path.clone(),
            };
            self.structural_byte_descriptors.insert_funded(
                StructuralRuntimePlace {
                    opaque_identity: identity,
                    path: new_path,
                },
                crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                    view.with_descriptor_home(new_home),
                ),
                &mut budget,
            )?;
        }
        self.structural_values
            .insert_funded(place, value, &mut budget)?;
        for (source_place, source_root) in affine_sources {
            let range = crate::engine::custody::frontier_place_range(
                &self.live_affine_frontier,
                source_place,
            );
            self.live_affine_frontier
                .remove_range(range.start..range.start + 1);
            self.structural_values.remove(&source_place);
            self.byte_sequence_values.remove(&source_place);
            crate::storage::structural_storage::prune_rows(
                &mut self.structural_cases,
                &source_root,
            );
            self.structural_scalar_fields.prune(&source_root);
            crate::storage::structural_storage::prune_rows(
                &mut self.array_initialization.rows,
                &source_root,
            );
            crate::storage::structural_storage::prune_rows(
                &mut self.structural_byte_storage,
                &source_root,
            );
            crate::storage::structural_storage::prune_rows(
                &mut self.structural_byte_sequence_fields,
                &source_root,
            );
            crate::storage::structural_storage::prune_rows(
                &mut self.structural_byte_descriptors,
                &source_root,
            );
            if source_root.opaque_identity < self.storage_lifetimes.issued {
                self.retired_storage_dirty = true;
            }
        }
        for (source_place, source_identity) in affine_byte_sources {
            let range = crate::engine::custody::frontier_place_range(
                &self.live_affine_frontier,
                source_place,
            );
            self.live_affine_frontier
                .remove_range(range.start..range.start + 1);
            self.structural_values.remove(&source_place);
            self.byte_sequence_values.remove(&source_place);
            if source_identity < self.storage_lifetimes.issued {
                self.retired_storage_dirty = true;
            }
        }
        if is_affine {
            self.live_affine_frontier
                .insert(terminal_psi::StructuralAffineDiscard {
                    place,
                    path: Vec::new(),
                    structural_type,
                });
        }
        Ok(Some(OperationFlow::Advance))
    }
}
