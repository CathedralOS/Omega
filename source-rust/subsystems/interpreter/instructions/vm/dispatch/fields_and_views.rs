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
pub(super) struct FastRecordFixedArrayReadOp<'a> {
    pub(super) dst: usize,
    pub(super) source: PlaceId,
    pub(super) expected_type: StructuralTypeId,
    pub(super) field_identity: terminal_psi::TerminalIdentityIndex,
    pub(super) index_slot: usize,
    pub(super) array_len: u64,
    pub(super) scalar_type: &'a ScalarType,
}

#[derive(Clone, Copy)]
pub(super) struct FastRecordFixedArrayStoreOp<'a> {
    pub(super) destination: PlaceId,
    pub(super) expected_type: StructuralTypeId,
    pub(super) field_identity: terminal_psi::TerminalIdentityIndex,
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
    pub(super) fn exec_fast_byte_sequence_length(
        &mut self,
        dst: &usize,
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
            *dst,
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
        op: FastByteSequenceReadOp,
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        let dst = &op.dst;
        let source = &op.source;
        let expected_type = &op.expected_type;
        let index_slot = &op.index_slot;
        let length_slot = &op.length_slot;
        let result_int_type = &op.result_int_type;
        let width = &op.width;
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
            *dst,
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
        dst: &usize,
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
            *dst,
            TerminalScalarValue::Integer {
                scalar_type: u64_type,
                value: IntegerValue::Unsigned(view.len() as u128),
            },
        )?;
        Ok(Some(OperationFlow::Advance))
    }

    #[inline]
    pub(super) fn exec_fast_record_field_read(
        &mut self,
        dst: &usize,
        source: &PlaceId,
        expected_type: &StructuralTypeId,
        field: &StructuralFieldId,
        scalar_type: &ScalarType,
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        if !self.aggregate_argument_backings.is_empty()
            || !self.reference_referents.is_empty()
            || !self.package_owner_storage.is_empty()
        {
            return Ok(None);
        }
        let Some(sv) = self.structural_values.get(source) else {
            return Ok(None);
        };
        if sv.structural_type != *expected_type {
            return Ok(None);
        }
        if sv.path.is_empty() {
            let version = self.structural_scalar_fields.version();
            let identity = sv.opaque_identity;
            if let Some(cached) = self.fast_field_table.get(version, identity, *field) {
                if cached.scalar_type() != *scalar_type {
                    return Err(malformed());
                }
                self.values.set_dense(*dst, cached.clone())?;
                return Ok(Some(OperationFlow::Advance));
            }
            let Some(cell) = self.structural_scalar_fields.get_by_scalar_field(
                identity,
                &[],
                crate::boundary::values::StructuralFieldNamespace::Member,
                *field,
            ) else {
                return Ok(None);
            };
            let is_local = matches!(cell, crate::storage::scalar_storage::ScalarCell::Local(_));
            let value = cell.read()?;
            if value.scalar_type() != *scalar_type || !terminal_scalar_belongs_to_type(&value) {
                return Err(malformed());
            }
            if is_local {
                self.fast_field_table
                    .set(version, identity, *field, value.clone());
            }
            self.values.set_dense(*dst, value)?;
            return Ok(Some(OperationFlow::Advance));
        }
        let Some(cell) = self.structural_scalar_fields.get_by_scalar_field(
            sv.opaque_identity,
            &sv.path,
            crate::boundary::values::StructuralFieldNamespace::Member,
            *field,
        ) else {
            return Ok(None);
        };
        let value = cell.read()?;
        if value.scalar_type() != *scalar_type || !terminal_scalar_belongs_to_type(&value) {
            return Err(malformed());
        }
        self.values.set_dense(*dst, value)?;
        Ok(Some(OperationFlow::Advance))
    }

    #[inline]
    pub(super) fn exec_fast_record_field_store(
        &mut self,
        destination: &PlaceId,
        expected_type: &StructuralTypeId,
        path: &std::sync::Arc<[StructuralPathSegment]>,
        field: &StructuralFieldId,
        value_slot: &usize,
        scalar_type: &ScalarType,
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        if !self.aggregate_argument_backings.is_empty()
            || !self.reference_referents.is_empty()
            || !self.package_owner_storage.is_empty()
            || !self.component_lent_host_atoms.is_empty()
            || !self.structural_host_atoms.is_empty()
            || !self.provider_storage.completed_profiles.is_empty()
            || !self.original_storage_roots.is_empty()
        {
            return Ok(None);
        }
        let Some(parent) = self.structural_values.get(destination) else {
            return Ok(None);
        };
        if parent.structural_type != *expected_type {
            return Ok(None);
        }
        let Some(val) = self.values.get_dense(*value_slot) else {
            return Ok(None);
        };
        if val.scalar_type() != *scalar_type || !terminal_scalar_belongs_to_type(val) {
            return Err(malformed());
        }
        let identity = parent.opaque_identity;
        let has_overlays = self
            .program
            .target_layouts
            .as_ref()
            .is_some_and(|layouts| !layouts.overlay_fields.is_empty());
        let val = val.clone();
        if path.is_empty() {
            let empty_path = parent.path.is_empty();
            let should_update_fast_field = empty_path
                && usize::try_from(field.get())
                    .is_ok_and(|field_index| field_index < FastFieldTable::MAX_FIELD_INDEX);
            if self
                .structural_scalar_fields
                .write_local_in_place_by_scalar_field(
                    identity,
                    &parent.path,
                    crate::boundary::values::StructuralFieldNamespace::Member,
                    *field,
                    val.clone(),
                )
            {
                if should_update_fast_field {
                    let version = self.structural_scalar_fields.version();
                    self.fast_field_table.set(version, identity, *field, val);
                }
            } else {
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
                } else if self.array_initialization.rows.is_empty() || !has_overlays {
                    self.structural_scalar_fields.insert(key, val)?;
                } else {
                    return Ok(None);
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
                } else if self.array_initialization.rows.is_empty() || !has_overlays {
                    self.structural_scalar_fields.insert(key, val)?;
                } else {
                    return Ok(None);
                }
            }
        }
        Ok(Some(OperationFlow::Advance))
    }

    #[inline]
    pub(super) fn exec_fast_record_fixed_array_read(
        &mut self,
        op: FastRecordFixedArrayReadOp<'_>,
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        let dst = &op.dst;
        let source = &op.source;
        let expected_type = &op.expected_type;
        let field_identity = &op.field_identity;
        let index_slot = &op.index_slot;
        let array_len = &op.array_len;
        let scalar_type = op.scalar_type;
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
            return Ok(None);
        }
        let Some(parent) = self.structural_values.get(source) else {
            return Ok(None);
        };
        if parent.structural_type != *expected_type || !parent.path.is_empty() {
            return Ok(None);
        }
        let Some(TerminalScalarValue::Integer { value: raw_idx, .. }) =
            self.values.get_dense(*index_slot)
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
        if element_index >= *array_len {
            return Ok(None);
        }
        let identity = parent.opaque_identity;
        let version = self.structural_primitive_storage.version();
        if let Ok(index_usize) = usize::try_from(element_index)
            && let Some(cached) =
                self.fast_array_table
                    .get(version, identity, *field_identity, index_usize)
        {
            if cached.scalar_type() != *scalar_type {
                return Err(malformed());
            }
            self.values.set_dense(*dst, cached.clone())?;
            return Ok(Some(OperationFlow::Advance));
        }
        self.scratch_array_place.opaque_identity = identity;
        self.scratch_array_place.path.clear();
        self.scratch_array_place
            .path
            .push(StructuralPathSegment::Field(*field_identity));
        self.scratch_array_place
            .path
            .push(StructuralPathSegment::FixedIndex(element_index));
        let Some(cell) = self
            .structural_primitive_storage
            .get(&self.scratch_array_place)
        else {
            return Ok(None);
        };
        let is_local = matches!(cell, crate::storage::scalar_storage::ScalarCell::Local(_));
        let value = cell.read()?;
        if value.scalar_type() != *scalar_type || !terminal_scalar_belongs_to_type(&value) {
            return Err(malformed());
        }
        if is_local
            && let (Ok(index_usize), Ok(len_usize)) =
                (usize::try_from(element_index), usize::try_from(*array_len))
        {
            self.fast_array_table.set(
                version,
                identity,
                *field_identity,
                index_usize,
                len_usize,
                value.clone(),
            );
        }
        self.values.set_dense(*dst, value)?;
        Ok(Some(OperationFlow::Advance))
    }

    #[inline]
    pub(super) fn exec_fast_record_fixed_array_store(
        &mut self,
        op: FastRecordFixedArrayStoreOp<'_>,
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        let destination = &op.destination;
        let expected_type = &op.expected_type;
        let field_identity = &op.field_identity;
        let index_slot = &op.index_slot;
        let value_slot = &op.value_slot;
        let array_len = &op.array_len;
        let scalar_type = op.scalar_type;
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
            return Ok(None);
        }
        let Some(parent) = self.structural_values.get(destination) else {
            return Ok(None);
        };
        if parent.structural_type != *expected_type || !parent.path.is_empty() {
            return Ok(None);
        }
        let Some(TerminalScalarValue::Integer { value: raw_idx, .. }) =
            self.values.get_dense(*index_slot)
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
        if element_index >= *array_len {
            return Ok(None);
        }
        let Some(val) = self.values.get_dense(*value_slot) else {
            return Ok(None);
        };
        if val.scalar_type() != *scalar_type || !terminal_scalar_belongs_to_type(val) {
            return Err(malformed());
        }
        let identity = parent.opaque_identity;
        self.scratch_array_place.opaque_identity = identity;
        self.scratch_array_place.path.clear();
        self.scratch_array_place
            .path
            .push(StructuralPathSegment::Field(*field_identity));
        self.scratch_array_place
            .path
            .push(StructuralPathSegment::FixedIndex(element_index));
        let val = val.clone();
        if self
            .structural_primitive_storage
            .write_local_in_place(&self.scratch_array_place, val.clone())
        {
            if let (Ok(index_usize), Ok(len_usize)) =
                (usize::try_from(element_index), usize::try_from(*array_len))
            {
                let version = self.structural_primitive_storage.version();
                self.fast_array_table.set(
                    version,
                    identity,
                    *field_identity,
                    index_usize,
                    len_usize,
                    val,
                );
            }
        } else if let Some(cell) = self
            .structural_primitive_storage
            .get_mut(&self.scratch_array_place)
        {
            cell.write(val)?;
        } else if self.array_initialization.rows.is_empty() {
            self.structural_primitive_storage
                .insert(self.scratch_array_place.clone(), val)?;
        } else {
            return Ok(None);
        }
        Ok(Some(OperationFlow::Advance))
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
        let mut inline_vals: [Option<TerminalScalarValue>; 4] = [const { None }; 4];
        let mut overflow_vals = Vec::new();
        if fields.len() <= 4 {
            for (slot_out, &(_, _, value_slot, scalar_type)) in
                inline_vals[..fields.len()].iter_mut().zip(fields.iter())
            {
                let Some(val) = self.values.get_dense(value_slot) else {
                    return Ok(None);
                };
                if val.scalar_type() != scalar_type || !terminal_scalar_belongs_to_type(val) {
                    return Err(malformed());
                }
                *slot_out = Some(val.clone());
            }
        } else {
            overflow_vals.reserve(fields.len());
            for &(_, _, value_slot, scalar_type) in fields.iter() {
                let Some(val) = self.values.get_dense(value_slot) else {
                    return Ok(None);
                };
                if val.scalar_type() != scalar_type || !terminal_scalar_belongs_to_type(val) {
                    return Err(malformed());
                }
                overflow_vals.push(val.clone());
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
        if fields.len() <= 4 {
            for (&(namespace, field_id, _, _), slot_in) in
                fields.iter().zip(inline_vals[..fields.len()].iter_mut())
            {
                if let Some(val) = slot_in.take() {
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
            }
        } else {
            for (&(namespace, field_id, _, _), val) in fields.iter().zip(overflow_vals) {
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
        op: FastStorePlainInlineOp<'_>,
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        let destination = &op.destination;
        let expected_destination_type = &op.expected_destination_type;
        let steps = op.steps;
        let source = &op.source;
        let expected_source_type = &op.expected_source_type;
        let is_vacant = &op.is_vacant;
        let source_is_affine = &op.source_is_affine;
        if !self.live_claims.is_empty()
            || !self.linear_homes.is_empty()
            || self.may_have_descriptor_cells()
            || !self.reference_referents.is_empty()
            || !self.original_storage_roots.is_empty()
            || !self.structural_primitive_entry_places.is_empty()
            || !self.provider_storage.descriptors.is_empty()
            || !self.provider_storage.completed_profiles.is_empty()
            || !self.structural_host_atoms.is_empty()
            || !self.package_owner_storage.is_empty()
            || !self.component_byte_arrays.is_empty()
            || !self.component_lent_host_atoms.is_empty()
            || !self.access_view_occurrences.is_empty()
            || !self.aggregate_argument_backings.is_empty()
            || !self.structural_byte_descriptors.is_empty()
            || self.scalar_array_values.contains_key(destination)
            || self.scalar_array_values.contains_key(source)
            || self.byte_sequence_values.contains_key(destination)
            || self.byte_sequence_values.contains_key(source)
            || self.element_view_values.contains_key(destination)
            || self.element_view_values.contains_key(source)
        {
            return Ok(None);
        }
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
            || self.is_borrowed_entry_identity(dest_val.opaque_identity)
            || self.is_borrowed_entry_identity(source_val.opaque_identity)
            || crate::storage::structural_storage::identity_has_cells(
                &self.structural_primitive_storage,
                source_val.opaque_identity,
            )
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
        let source_frontier_idx = if *source_is_affine {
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
        if relocated_cases.is_empty() && relocated_fields.is_empty() && relocated_arrays.is_empty()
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
            relocated_cases.len() + relocated_fields.len() + relocated_arrays.len(),
        )?;
        if !*is_vacant {
            self.structural_scalar_fields.prune(&target_place);
            crate::storage::structural_storage::prune_rows(
                &mut self.structural_cases,
                &target_place,
            );
            self.structural_primitive_storage.prune(&target_place);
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
        if let Some(index) = source_frontier_idx {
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
    fn plain_move_root(&self, place: PlaceId, ty: StructuralTypeId) -> Option<(usize, u64)> {
        let value = self.structural_values.get(&place)?;
        if value.structural_type != ty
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
        (owner.path.is_empty() && owner.structural_type == ty)
            .then_some((range.start, value.opaque_identity))
    }

    #[inline]
    pub(super) fn exec_fast_move_plain_value(
        &mut self,
        source: &PlaceId,
        target: PlainMoveTarget,
        structural_type: &StructuralTypeId,
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        if !self.live_claims.is_empty()
            || !self.linear_homes.is_empty()
            || self.may_have_descriptor_cells()
            || !self.reference_referents.is_empty()
            || !self.original_storage_roots.is_empty()
            || !self.structural_primitive_entry_places.is_empty()
            || !self.provider_storage.descriptors.is_empty()
            || !self.provider_storage.completed_profiles.is_empty()
            || !self.structural_host_atoms.is_empty()
            || !self.package_owner_storage.is_empty()
            || !self.component_byte_arrays.is_empty()
            || !self.component_lent_host_atoms.is_empty()
            || !self.access_view_occurrences.is_empty()
            || !self.aggregate_argument_backings.is_empty()
            || !self.structural_byte_descriptors.is_empty()
        {
            return Ok(None);
        }
        let Some((index, from)) = self.plain_move_root(*source, *structural_type) else {
            return Ok(None);
        };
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
                if !self.borrowed_entry_storage.is_empty()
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
                *self
                    .structural_values
                    .get_mut(&place)
                    .expect("checked local") = moved;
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
        if self.result_place_in_use(*result_place)
            || !self.live_claims.is_empty()
            || !self.linear_homes.is_empty()
            || self.may_have_descriptor_cells()
            || !self.reference_referents.is_empty()
            || !self.original_storage_roots.is_empty()
            || !self.structural_primitive_entry_places.is_empty()
            || !self.provider_storage.descriptors.is_empty()
            || !self.provider_storage.completed_profiles.is_empty()
            || !self.structural_host_atoms.is_empty()
            || !self.package_owner_storage.is_empty()
            || !self.component_byte_arrays.is_empty()
            || !self.component_lent_host_atoms.is_empty()
            || !self.access_view_occurrences.is_empty()
            || !self.aggregate_argument_backings.is_empty()
            || !self.structural_byte_descriptors.is_empty()
            || self.scalar_array_values.contains_key(source)
            || self.byte_sequence_values.contains_key(source)
            || self.element_view_values.contains_key(source)
        {
            return Ok(None);
        }
        let Some(source_val) = self.structural_values.get(source) else {
            return Ok(None);
        };
        if source_val.structural_type != *expected_source_type
            || !source_val.qualifications.is_empty()
            || !source_val.projected_qualifications.is_empty()
            || crate::storage::structural_storage::identity_has_cells(
                &self.structural_primitive_storage,
                source_val.opaque_identity,
            )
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
        if copied_cases.is_empty() && copied_fields.is_empty() && copied_arrays.is_empty() {
            return Ok(None);
        }
        let mut budget = self.reserve_cell_budget(
            1 + copied_cases.len() + copied_fields.len() + copied_arrays.len(),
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
            || !self.live_claims.is_empty()
            || !self.linear_homes.is_empty()
            || self.may_have_descriptor_cells()
            || !self.reference_referents.is_empty()
            || !self.original_storage_roots.is_empty()
            || !self.structural_primitive_entry_places.is_empty()
            || !self.provider_storage.descriptors.is_empty()
            || !self.provider_storage.completed_profiles.is_empty()
            || !self.structural_host_atoms.is_empty()
            || !self.package_owner_storage.is_empty()
            || !self.component_byte_arrays.is_empty()
            || !self.component_lent_host_atoms.is_empty()
            || !self.access_view_occurrences.is_empty()
            || !self.aggregate_argument_backings.is_empty()
            || !self.structural_byte_descriptors.is_empty()
        {
            return Ok(None);
        }
        let mut scalar_entries = Vec::new();
        let mut relocated_cases = Vec::new();
        let mut relocated_fields = Vec::new();
        let mut relocated_arrays = Vec::new();
        let mut affine_sources: Vec<(PlaceId, StructuralRuntimePlace)> = Vec::new();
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
                        || self.is_borrowed_entry_identity(source_val.opaque_identity)
                        || crate::storage::structural_storage::identity_has_cells(
                            &self.structural_primitive_storage,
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
            + relocated_arrays.len();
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
            crate::storage::structural_storage::prune_rows(
                &mut self.structural_cases,
                &source_root,
            );
            self.structural_scalar_fields.prune(&source_root);
            crate::storage::structural_storage::prune_rows(
                &mut self.array_initialization.rows,
                &source_root,
            );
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
