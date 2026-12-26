// Fast-VM scalar record establishment, copying, storing, and descriptor operations.

use super::super::*;

#[derive(Clone, Copy)]
pub(super) struct FastSharedDescriptorCopyOp<'a> {
    pub(super) source: PlaceId,
    pub(super) expected_source_type: StructuralTypeId,
    pub(super) field: Option<terminal_psi::TerminalIdentityIndex>,
    pub(super) result_place: PlaceId,
    pub(super) result_type: StructuralTypeId,
    pub(super) result_qualifications: &'a [semantic_vocabulary::StructuralDomainId],
    pub(super) is_affine: bool,
    pub(super) kind: FastDescriptorKind,
}

#[derive(Clone, Copy)]
pub(super) struct FastCopyScalarRecordOp<'a> {
    pub(super) source: PlaceId,
    pub(super) expected_source_type: StructuralTypeId,
    pub(super) parent_field: Option<terminal_psi::TerminalIdentityIndex>,
    pub(super) result_place: PlaceId,
    pub(super) result_type: StructuralTypeId,
    pub(super) is_affine: bool,
    pub(super) fields: &'a [StructuralFieldId],
}

#[derive(Clone, Copy)]
pub(super) struct FastStoreScalarRecordOp<'a> {
    pub(super) destination: PlaceId,
    pub(super) expected_destination_type: StructuralTypeId,
    pub(super) parent_field: Option<terminal_psi::TerminalIdentityIndex>,
    pub(super) source: PlaceId,
    pub(super) expected_source_type: StructuralTypeId,
    pub(super) is_vacant: bool,
    pub(super) destination_is_affine: bool,
    pub(super) source_is_affine: bool,
    pub(super) fields: &'a [StructuralFieldId],
}

#[derive(Clone, Copy)]
pub(super) struct FastByteSequenceSubsliceOp {
    pub(super) source: PlaceId,
    pub(super) expected_source_type: StructuralTypeId,
    pub(super) start_slot: usize,
    pub(super) end_slot: usize,
    pub(super) length_slot: usize,
    pub(super) result_place: PlaceId,
    pub(super) result_type: StructuralTypeId,
    pub(super) is_affine: bool,
}

impl TerminalExecution<'_> {
    #[inline]
    pub(super) fn exec_fast_establish_scalar_record(
        &mut self,
        place: &PlaceId,
        structural_type: &StructuralTypeId,
        is_affine: &bool,
        fields: &[(StructuralFieldId, usize, ScalarType)],
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        if self.structural_values.contains_key(place)
            || self.scalar_array_values.contains_key(place)
            || (*is_affine
                && !crate::engine::custody::frontier_place_range(
                    &self.live_affine_frontier,
                    *place,
                )
                .is_empty())
        {
            return Ok(None);
        }
        let mut inline_vals: [Option<TerminalScalarValue>; 8] = [const { None }; 8];
        let mut overflow_vals = Vec::new();
        if fields.len() <= 8 {
            for (slot_out, &(_, value_slot, expected_ty)) in
                inline_vals[..fields.len()].iter_mut().zip(fields.iter())
            {
                let Some(val) = self.values.get_dense(value_slot) else {
                    return Ok(None);
                };
                if val.scalar_type() != expected_ty || !terminal_scalar_belongs_to_type(val) {
                    return Ok(None);
                }
                *slot_out = Some(val.clone());
            }
        } else {
            overflow_vals.reserve(fields.len());
            for &(_, value_slot, expected_ty) in fields.iter() {
                let Some(val) = self.values.get_dense(value_slot) else {
                    return Ok(None);
                };
                if val.scalar_type() != expected_ty || !terminal_scalar_belongs_to_type(val) {
                    return Ok(None);
                };
                overflow_vals.push(val.clone());
            }
        }
        let mut budget = self.reserve_cell_budget(1 + fields.len())?;
        let identity = self.local_structural_identities.allocate()?;
        let value = TerminalStructuralValue::minted(identity, *structural_type, Vec::new());
        let root = StructuralRuntimePlace::from(&value);
        if fields.len() <= 8 {
            for (&(field_id, _, _), slot_in) in
                fields.iter().zip(inline_vals[..fields.len()].iter_mut())
            {
                if let Some(val) = slot_in.take() {
                    self.structural_scalar_fields.insert_funded(
                        StructuralScalarRuntimeField::member(root.clone(), field_id),
                        val,
                        &mut budget,
                    )?;
                }
            }
        } else {
            for (&(field_id, _, _), val) in fields.iter().zip(overflow_vals) {
                self.structural_scalar_fields.insert_funded(
                    StructuralScalarRuntimeField::member(root.clone(), field_id),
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
    pub(super) fn exec_fast_shared_descriptor_copy(
        &mut self,
        op: FastSharedDescriptorCopyOp<'_>,
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        let source = &op.source;
        let expected_source_type = &op.expected_source_type;
        let field = &op.field;
        let result_place = &op.result_place;
        let result_type = &op.result_type;
        let result_qualifications = op.result_qualifications;
        let is_affine = &op.is_affine;
        let kind = &op.kind;
        if self.structural_values.contains_key(result_place)
            || !crate::engine::custody::frontier_place_range(
                &self.live_affine_frontier,
                *result_place,
            )
            .is_empty()
        {
            return Ok(None);
        }
        let Some(source_val) = self.structural_values.get(source) else {
            return Ok(None);
        };
        let qualifications_match = if field.is_none() {
            source_val.qualifications.as_slice() == result_qualifications
        } else {
            source_val.qualifications.is_empty() && result_qualifications.is_empty()
        };
        if source_val.structural_type != *expected_source_type
            || !qualifications_match
            || !source_val.projected_qualifications.is_empty()
            || !source_val.path.is_empty()
        {
            return Ok(None);
        }
        match kind {
            FastDescriptorKind::ByteSequence => {
                if self.byte_sequence_values.contains_key(result_place) {
                    return Ok(None);
                }
                let copied_bytes = if let Some(field_id) = field {
                    let field_segment = [StructuralPathSegment::Field(*field_id)];
                    let Some(
                        crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                            bytes,
                        ),
                    ) = self.structural_byte_descriptors.get_by(|existing| {
                        crate::storage::flat_ordered_map::cmp_runtime_place(
                            existing,
                            source_val.opaque_identity,
                            &field_segment,
                        )
                    })
                    else {
                        return Ok(None);
                    };
                    bytes.clone()
                } else {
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
                    bytes.clone()
                };
                let mut budget = self.reserve_cell_budget(2)?;
                let identity = self.local_structural_identities.allocate()?;
                let copied = TerminalStructuralValue::minted(
                    identity,
                    *result_type,
                    result_qualifications.to_vec(),
                );
                self.byte_sequence_values.insert_funded(
                    *result_place,
                    crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                        copied_bytes.with_descriptor_home(copied.clone()),
                    ),
                    &mut budget,
                )?;
                self.structural_values
                    .insert_funded(*result_place, copied, &mut budget)?;
            }
            FastDescriptorKind::ElementView => {
                if self.element_view_values.contains_key(result_place) {
                    return Ok(None);
                }
                let copied_view = if let Some(field_id) = field {
                    let field_segment = [StructuralPathSegment::Field(*field_id)];
                    let Some(view) = self.structural_element_view_fields.get_by(|existing| {
                        crate::storage::flat_ordered_map::cmp_runtime_place(
                            existing,
                            source_val.opaque_identity,
                            &field_segment,
                        )
                    }) else {
                        return Ok(None);
                    };
                    if view.access() != StructuralAccess::SharedBorrow {
                        return Ok(None);
                    }
                    view.clone()
                } else {
                    let Some(view) = self.element_view_values.get(source) else {
                        return Ok(None);
                    };
                    if view.access() != StructuralAccess::SharedBorrow
                        || !view.matches_descriptor_home(source_val)
                    {
                        return Ok(None);
                    }
                    view.clone()
                };
                let mut budget = self.reserve_cell_budget(2)?;
                let identity = self.local_structural_identities.allocate()?;
                let copied = TerminalStructuralValue::minted(
                    identity,
                    *result_type,
                    result_qualifications.to_vec(),
                );
                self.element_view_values.insert_funded(
                    *result_place,
                    copied_view.with_descriptor_home(copied.clone()),
                    &mut budget,
                )?;
                self.structural_values
                    .insert_funded(*result_place, copied, &mut budget)?;
            }
        }
        if *is_affine {
            self.live_affine_frontier
                .insert(terminal_psi::StructuralAffineDiscard {
                    place: *result_place,
                    path: Vec::new(),
                    structural_type: *result_type,
                });
        }
        Ok(Some(OperationFlow::Advance))
    }

    #[inline]
    pub(super) fn exec_fast_copy_scalar_record(
        &mut self,
        op: FastCopyScalarRecordOp<'_>,
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        let source = &op.source;
        let expected_source_type = &op.expected_source_type;
        let parent_field = &op.parent_field;
        let result_place = &op.result_place;
        let result_type = &op.result_type;
        let is_affine = &op.is_affine;
        let fields = op.fields;
        if self.may_have_descriptor_cells()
            || !self.original_storage_roots.is_empty()
            || !self.structural_primitive_entry_places.is_empty()
            || !self.provider_storage.descriptors.is_empty()
            || !self.structural_host_atoms.is_empty()
            || !self.package_owner_storage.is_empty()
            || !self.component_byte_arrays.is_empty()
            || !self.component_lent_host_atoms.is_empty()
            || !self.access_view_occurrences.is_empty()
            || !self.aggregate_argument_backings.is_empty()
            || !self.structural_byte_descriptors.is_empty()
            || self.structural_values.contains_key(result_place)
            || self.scalar_array_values.contains_key(result_place)
            || !crate::engine::custody::frontier_place_range(
                &self.live_affine_frontier,
                *result_place,
            )
            .is_empty()
        {
            return Ok(None);
        }
        let Some(source_val) = self.structural_values.get(source) else {
            return Ok(None);
        };
        if source_val.structural_type != *expected_source_type
            || !source_val.qualifications.is_empty()
            || !source_val.projected_qualifications.is_empty()
            || !source_val.path.is_empty()
            || self.is_borrowed_entry_identity(source_val.opaque_identity)
        {
            return Ok(None);
        }
        let parent_segment;
        let source_path: &[StructuralPathSegment] = match parent_field {
            None => source_val.path.as_slice(),
            Some(field_id) => {
                parent_segment = [StructuralPathSegment::Field(*field_id)];
                &parent_segment
            }
        };
        let mut inline_vals: [Option<TerminalScalarValue>; 8] = [const { None }; 8];
        let mut overflow_vals = Vec::new();
        if fields.len() <= 8 {
            for (slot_out, &field_id) in inline_vals[..fields.len()].iter_mut().zip(fields.iter()) {
                let Some(crate::storage::scalar_storage::ScalarCell::Local(val)) =
                    self.structural_scalar_fields.get_by_scalar_field(
                        source_val.opaque_identity,
                        source_path,
                        crate::boundary::values::StructuralFieldNamespace::Member,
                        field_id,
                    )
                else {
                    return Ok(None);
                };
                *slot_out = Some(val.clone());
            }
        } else {
            overflow_vals.reserve(fields.len());
            for &field_id in fields.iter() {
                let Some(crate::storage::scalar_storage::ScalarCell::Local(val)) =
                    self.structural_scalar_fields.get_by_scalar_field(
                        source_val.opaque_identity,
                        source_path,
                        crate::boundary::values::StructuralFieldNamespace::Member,
                        field_id,
                    )
                else {
                    return Ok(None);
                };
                overflow_vals.push(val.clone());
            }
        }
        let mut budget = self.reserve_cell_budget(1 + fields.len())?;
        let identity = self.local_structural_identities.allocate()?;
        let copied = TerminalStructuralValue::minted(identity, *result_type, Vec::new());
        let dest_root = StructuralRuntimePlace::from(&copied);
        if fields.len() <= 8 {
            for (&field_id, slot_in) in fields.iter().zip(inline_vals[..fields.len()].iter_mut()) {
                if let Some(val) = slot_in.take() {
                    self.structural_scalar_fields.insert_funded(
                        StructuralScalarRuntimeField::member(dest_root.clone(), field_id),
                        val,
                        &mut budget,
                    )?;
                }
            }
        } else {
            for (&field_id, val) in fields.iter().zip(overflow_vals) {
                self.structural_scalar_fields.insert_funded(
                    StructuralScalarRuntimeField::member(dest_root.clone(), field_id),
                    val,
                    &mut budget,
                )?;
            }
        }
        self.structural_values
            .insert_funded(*result_place, copied, &mut budget)?;
        if *is_affine {
            self.live_affine_frontier
                .insert(terminal_psi::StructuralAffineDiscard {
                    place: *result_place,
                    path: Vec::new(),
                    structural_type: *result_type,
                });
        }
        Ok(Some(OperationFlow::Advance))
    }

    #[inline]
    pub(super) fn exec_fast_store_scalar_record(
        &mut self,
        op: FastStoreScalarRecordOp<'_>,
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        let destination = &op.destination;
        let expected_destination_type = &op.expected_destination_type;
        let parent_field = &op.parent_field;
        let source = &op.source;
        let expected_source_type = &op.expected_source_type;
        let is_vacant = &op.is_vacant;
        let destination_is_affine = &op.destination_is_affine;
        let source_is_affine = &op.source_is_affine;
        let fields = op.fields;
        if !self.live_claims.is_empty()
            || !self.linear_homes.is_empty()
            || self.may_have_descriptor_cells()
            || !self.original_storage_roots.is_empty()
            || !self.structural_primitive_entry_places.is_empty()
            || !self.provider_storage.descriptors.is_empty()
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
        let Some(source_val) = self.structural_values.get(source) else {
            return Ok(None);
        };
        if source_val.structural_type != *expected_source_type
            || !source_val.qualifications.is_empty()
            || !source_val.projected_qualifications.is_empty()
            || !source_val.path.is_empty()
            || self.is_borrowed_entry_identity(source_val.opaque_identity)
        {
            return Ok(None);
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
        } else {
            None
        };
        let existing_dest = self.structural_values.get(destination);
        let existing_dest_identity = match (existing_dest, *is_vacant, parent_field) {
            (Some(dest_val), _, _) => {
                if dest_val.structural_type != *expected_destination_type
                    || !dest_val.qualifications.is_empty()
                    || !dest_val.projected_qualifications.is_empty()
                    || !dest_val.path.is_empty()
                    || self.is_borrowed_entry_identity(dest_val.opaque_identity)
                {
                    return Ok(None);
                }
                if *is_vacant {
                    // Vacant store into an affine home must restore and coalesce
                    // `live_affine_frontier` via the full `StoreStructuralField` path.
                    if *destination_is_affine {
                        return Ok(None);
                    }
                    // Vacant store into a live home must not already have a live
                    // frontier entry for the destination's target path.
                    let range = crate::engine::custody::frontier_place_range(
                        &self.live_affine_frontier,
                        *destination,
                    );
                    if !range.is_empty() {
                        return Ok(None);
                    }
                }
                Some(dest_val.opaque_identity)
            }
            (None, true, None) => {
                if !crate::engine::custody::frontier_place_range(
                    &self.live_affine_frontier,
                    *destination,
                )
                .is_empty()
                {
                    return Ok(None);
                }
                None
            }
            (None, false, _) | (None, true, Some(_)) => return Ok(None),
        };
        let source_root = StructuralRuntimePlace::from(source_val);
        let mut inline_vals: [Option<TerminalScalarValue>; 8] = [const { None }; 8];
        let mut overflow_vals = Vec::new();
        if fields.len() <= 8 {
            for (slot_out, &field_id) in inline_vals[..fields.len()].iter_mut().zip(fields.iter()) {
                let Some(crate::storage::scalar_storage::ScalarCell::Local(val)) = self
                    .structural_scalar_fields
                    .get(&StructuralScalarRuntimeField::member(
                        source_root.clone(),
                        field_id,
                    ))
                else {
                    return Ok(None);
                };
                *slot_out = Some(val.clone());
            }
        } else {
            overflow_vals.reserve(fields.len());
            for &field_id in fields.iter() {
                let Some(crate::storage::scalar_storage::ScalarCell::Local(val)) = self
                    .structural_scalar_fields
                    .get(&StructuralScalarRuntimeField::member(
                        source_root.clone(),
                        field_id,
                    ))
                else {
                    return Ok(None);
                };
                overflow_vals.push(val.clone());
            }
        }
        let needed_cells = if self.account.is_some() {
            match existing_dest_identity {
                None => 1 + fields.len(),
                Some(dest_identity) => {
                    let probe_segment;
                    let probe_path: &[StructuralPathSegment] = match parent_field {
                        None => &[],
                        Some(field_id) => {
                            probe_segment = [StructuralPathSegment::Field(*field_id)];
                            &probe_segment
                        }
                    };
                    fields
                        .iter()
                        .filter(|&&field_id| {
                            !self.structural_scalar_fields.contains_key_by_scalar_field(
                                dest_identity,
                                probe_path,
                                crate::boundary::values::StructuralFieldNamespace::Member,
                                field_id,
                            )
                        })
                        .count()
                }
            }
        } else {
            0
        };
        let mut budget = self.reserve_cell_budget(needed_cells)?;
        let dest_identity = match existing_dest_identity {
            None => {
                let id = self.local_structural_identities.allocate()?;
                let minted =
                    TerminalStructuralValue::minted(id, *expected_destination_type, Vec::new());
                self.structural_values
                    .insert_funded(*destination, minted, &mut budget)?;
                if *destination_is_affine {
                    self.live_affine_frontier
                        .insert(terminal_psi::StructuralAffineDiscard {
                            place: *destination,
                            path: Vec::new(),
                            structural_type: *expected_destination_type,
                        });
                }
                id
            }
            Some(id) => id,
        };
        let dest_root = match parent_field {
            None => StructuralRuntimePlace {
                opaque_identity: dest_identity,
                path: Vec::new(),
            },
            Some(field_id) => StructuralRuntimePlace {
                opaque_identity: dest_identity,
                path: vec![StructuralPathSegment::Field(*field_id)],
            },
        };
        if fields.len() <= 8 {
            for (&field_id, slot_in) in fields.iter().zip(inline_vals[..fields.len()].iter_mut()) {
                if let Some(val) = slot_in.take() {
                    self.structural_scalar_fields.insert_funded(
                        StructuralScalarRuntimeField::member(dest_root.clone(), field_id),
                        val,
                        &mut budget,
                    )?;
                }
            }
        } else {
            for (&field_id, val) in fields.iter().zip(overflow_vals) {
                self.structural_scalar_fields.insert_funded(
                    StructuralScalarRuntimeField::member(dest_root.clone(), field_id),
                    val,
                    &mut budget,
                )?;
            }
        }
        if let Some(index) = source_frontier_idx {
            self.live_affine_frontier.remove_range(index..index + 1);
            self.structural_values.remove(source);
        }
        Ok(Some(OperationFlow::Advance))
    }

    #[inline]
    pub(super) fn exec_fast_byte_sequence_subslice(
        &mut self,
        op: FastByteSequenceSubsliceOp,
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        let source = &op.source;
        let expected_source_type = &op.expected_source_type;
        let start_slot = &op.start_slot;
        let end_slot = &op.end_slot;
        let length_slot = &op.length_slot;
        let result_place = &op.result_place;
        let result_type = &op.result_type;
        let is_affine = &op.is_affine;
        if crate::engine::custody::place_is_claimed(&self.live_claims, *source)
            || crate::engine::custody::place_is_claimed(&self.live_claims, *result_place)
            || !crate::engine::custody::frontier_place_range(
                &self.live_affine_frontier,
                *result_place,
            )
            .is_empty()
            || self.structural_values.contains_key(result_place)
            || self.byte_sequence_values.contains_key(result_place)
        {
            return Ok(None);
        }
        let Some(TerminalScalarValue::Integer {
            scalar_type: start_ty,
            value: IntegerValue::Unsigned(start_u128),
        }) = self.values.get_dense(*start_slot)
        else {
            return Ok(None);
        };
        let Some(TerminalScalarValue::Integer {
            scalar_type: end_ty,
            value: IntegerValue::Unsigned(end_u128),
        }) = self.values.get_dense(*end_slot)
        else {
            return Ok(None);
        };
        let Some(TerminalScalarValue::Integer {
            scalar_type: len_ty,
            value: IntegerValue::Unsigned(len_u128),
        }) = self.values.get_dense(*length_slot)
        else {
            return Ok(None);
        };
        if start_ty.bits() != Some(64)
            || end_ty.bits() != Some(64)
            || len_ty.bits() != Some(64)
            || start_ty.sign() != IntegerSign::Unsigned
            || end_ty.sign() != IntegerSign::Unsigned
            || len_ty.sign() != IntegerSign::Unsigned
        {
            return Ok(None);
        }
        let (Ok(start), Ok(end), Ok(length)) = (
            usize::try_from(*start_u128),
            usize::try_from(*end_u128),
            usize::try_from(*len_u128),
        ) else {
            return Ok(None);
        };
        let Some(source_val) = self.structural_values.get(source) else {
            return Ok(None);
        };
        if source_val.structural_type != *expected_source_type || !source_val.path.is_empty() {
            return Ok(None);
        }
        let Some(crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(bytes)) =
            self.byte_sequence_values.get(source)
        else {
            return Ok(None);
        };
        if !bytes.matches_descriptor_home(source_val)
            || bytes.len() != length
            || start > end
            || end > length
        {
            return Ok(None);
        }
        let Some(narrowed) = bytes.subslice(start, end) else {
            return Ok(None);
        };
        let mut budget = self.reserve_cell_budget(2)?;
        let identity = self.local_structural_identities.allocate()?;
        let destination = TerminalStructuralValue::minted(identity, *result_type, Vec::new());
        self.byte_sequence_values.insert_funded(
            *result_place,
            crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                narrowed.with_descriptor_home(destination.clone()),
            ),
            &mut budget,
        )?;
        self.structural_values
            .insert_funded(*result_place, destination, &mut budget)?;
        if *is_affine {
            self.live_affine_frontier
                .insert(terminal_psi::StructuralAffineDiscard {
                    place: *result_place,
                    path: Vec::new(),
                    structural_type: *result_type,
                });
        }
        Ok(Some(OperationFlow::Advance))
    }

    #[inline]
    pub(super) fn exec_fast_establish_structural_local(
        &mut self,
        place: &PlaceId,
        structural_type: &StructuralTypeId,
        is_affine: &bool,
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        if self.result_place_in_use(*place) {
            return Ok(None);
        }
        let mut budget = self.reserve_cell_budget(1)?;
        let identity = self.local_structural_identities.allocate()?;
        let home = TerminalStructuralValue::minted(identity, *structural_type, Vec::new());
        self.structural_values
            .insert_funded(*place, home, &mut budget)?;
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
    pub(super) fn exec_fast_release_descriptor(
        &mut self,
        source: &PlaceId,
        expected_type: &StructuralTypeId,
        kind: &FastDescriptorKind,
        owns_unrestricted: &bool,
        records_retired_home: &bool,
    ) -> Result<Option<OperationFlow>, TerminalInterpretError> {
        if *records_retired_home {
            return Ok(None);
        }
        let Some(owner) = self.structural_values.get(source) else {
            return Ok(None);
        };
        if owner.structural_type != *expected_type
            || !owner.path.is_empty()
            || self.needs_descriptor_retirement(owner)
        {
            return Ok(None);
        }
        match kind {
            FastDescriptorKind::ByteSequence => {
                let Some(crate::storage::byte_sequences::binding::ByteSequenceBinding::Immutable(
                    bytes,
                )) = self.byte_sequence_values.get(source)
                else {
                    return Ok(None);
                };
                if !bytes.matches_descriptor_home(owner) {
                    return Ok(None);
                }
            }
            FastDescriptorKind::ElementView => {
                let Some(view) = self.element_view_values.get(source) else {
                    return Ok(None);
                };
                if !view.matches_descriptor_home(owner) {
                    return Ok(None);
                }
            }
        }
        let range =
            crate::engine::custody::frontier_place_range(&self.live_affine_frontier, *source);
        let remove_frontier_index = match range.len() {
            0 => {
                if !*owns_unrestricted {
                    return Ok(None);
                }
                None
            }
            1 => {
                let entry = &self.live_affine_frontier.as_slice()[range.start];
                if !entry.path.is_empty() || entry.structural_type != *expected_type {
                    return Ok(None);
                }
                Some(range.start)
            }
            2.. => return Ok(None),
        };
        if let Some(index) = remove_frontier_index {
            self.live_affine_frontier.remove_range(index..index + 1);
        }
        let mut removed = self.structural_values.remove(source).is_some();
        match kind {
            FastDescriptorKind::ByteSequence => {
                removed |= self.byte_sequence_values.remove(source).is_some();
            }
            FastDescriptorKind::ElementView => {
                removed |= self.element_view_values.remove(source).is_some();
            }
        }
        removed |= self.aggregate_argument_backings.remove(source).is_some();
        removed |= self.primitive_loan_values.remove(source).is_some();
        if removed {
            self.mark_retired_storage_dirty_if_needed();
        }
        Ok(Some(OperationFlow::Advance))
    }
}
