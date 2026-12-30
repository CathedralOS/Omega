// Executes read-only structural case membership, scalar field observations, and byte-sequence length and read operations.

use super::*;

impl TerminalExecution<'_> {
    pub(crate) fn execute_structural_case_membership(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => StructuralCaseMembership { source, ref path, case });
        let active_case = self.observe_structural_case(source, path)?;
        self.store_scalar(
            operation,
            TerminalScalarValue::BooleanBits(
                active_case == case,
                semantic_vocabulary::BooleanWidth::BYTE,
            ),
        )
    }

    pub(crate) fn observed_field_cell_in(
        &self,
        structural_value: &crate::boundary::values::TerminalStructuralValue,
        view: Option<AggregateViewTip>,
        path: &[CanonicalStructuralPathSegment],
        field: semantic_vocabulary::StructuralFieldId,
    ) -> Result<StructuralScalarRuntimeField, TerminalInterpretError> {
        let translated;
        let (path, field) = match view {
            None => (path, field),
            Some(AggregateViewTip::Aggregate { view, backing })
                if backing == structural_value.structural_type =>
            {
                let (backing_path, backing_field) = translate_aggregate_view_field(
                    &self.structural_types(),
                    view,
                    backing,
                    path,
                    field,
                )
                .ok_or(malformed())?;
                translated = backing_path;
                (translated.as_slice(), backing_field)
            }
            Some(_) => return Err(malformed()),
        };
        let mut parent = StructuralRuntimePlace::from(structural_value);
        let types = self.structural_types();
        if let Some(carrier) =
            terminal_semantics::case_payload_carrier(types, structural_value.structural_type, path)
        {
            parent.path.extend(carrier.path);
            let contents = self.require_case(&parent)?;
            if contents.structural_type != carrier.sum || contents.case != carrier.case {
                return Err(malformed());
            }
            return Ok(StructuralScalarRuntimeField::case_payload(parent, field));
        }
        let carrier = record_field_carrier(types, structural_value.structural_type, path)
            .ok_or(malformed())?;
        parent.path.extend(carrier.path);
        // A projected nominal owner may have different field IDs on the stored
        // concrete record. Its retained home identifies the actual backing row.
        let field = self.package_owner_member(&parent, carrier.structural_type, field)?;
        Ok(StructuralScalarRuntimeField::member(parent, field))
    }

    fn package_owner_member(
        &self,
        parent: &StructuralRuntimePlace,
        public: semantic_vocabulary::StructuralTypeId,
        field: semantic_vocabulary::StructuralFieldId,
    ) -> Result<semantic_vocabulary::StructuralFieldId, TerminalInterpretError> {
        let Some((owner, &stored)) = StructuralRuntimePlace::nearest_prefix_in(
            self.package_owner_storage.as_map(),
            parent.opaque_identity,
            &parent.path,
        ) else {
            return Ok(field);
        };
        let suffix = &parent.path[owner.path.len()..];
        let actual = terminal_semantics::runtime_structural_path_tip(
            self.structural_types(),
            stored,
            suffix,
        )
        .ok_or_else(malformed)?;
        if actual.id == public {
            return Ok(field);
        }
        let expected = self.structural_declaration(public)?;
        let member = expected
            .shape
            .fields()
            .find(|member| member.id == field)
            .ok_or_else(malformed)?;
        if expected.declaration_identity.is_absent()
            || expected.declaration_identity != actual.declaration_identity
            || member.declaration_identity.is_absent()
        {
            return Err(malformed());
        }
        let mut matches = actual.shape.fields().filter(|candidate| {
            candidate.declaration_identity == member.declaration_identity
                && candidate.identity == member.identity
                && candidate.relevance == member.relevance
                && candidate.field_type == member.field_type
        });
        matches
            .next()
            .map(|member| member.id)
            .filter(|_| matches.next().is_none())
            .ok_or_else(malformed)
    }

    pub(crate) fn execute_boolean_structural_field(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => BooleanStructuralField { source, ref path, field });
        self.require_boolean_result(operation)?;
        let value = self.read_observed_field(
            source,
            path,
            field,
            ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE),
        )?;
        self.store_scalar(operation, value)
    }

    pub(crate) fn execute_scalar_structural_field(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => ScalarStructuralField { source, ref path, field });
        let scalar_type = operation.result.scalar().ok_or_else(malformed)?.scalar_type;
        let value = self.read_observed_field(source, path, field, scalar_type)?;
        self.store_scalar(operation, value)
    }

    fn read_observed_field(
        &self,
        source: semantic_vocabulary::PlaceId,
        path: &[CanonicalStructuralPathSegment],
        field: semantic_vocabulary::StructuralFieldId,
        scalar_type: ScalarType,
    ) -> Result<TerminalScalarValue, TerminalInterpretError> {
        let projection = self.observation_storage_root(source)?;
        let (structural_value, view) = (projection.value, projection.view_tip);
        let declared_root = match view {
            Some(AggregateViewTip::Aggregate { view, .. }) => view.structural_type,
            Some(AggregateViewTip::Scalar { .. } | AggregateViewTip::ScalarRegion { .. }) => {
                return Err(malformed());
            }
            None => structural_value.structural_type,
        };
        let types = self.structural_types();
        let declaration =
            observed_field_declaration(types, declared_root, path, field).ok_or(malformed())?;
        if declaration.field_type.scalar_type() != Some(scalar_type) {
            return Err(malformed());
        }
        if path.contains(&CanonicalStructuralPathSegment::Referent) {
            let mut selected = Vec::with_capacity(path.len() + 1);
            selected.extend_from_slice(path);
            selected.push(CanonicalStructuralPathSegment::Field(field));
            let physical = terminal_semantics::canonical_structural_storage_path(
                types,
                declared_root,
                &selected,
            )
            .ok_or(malformed())?;
            let (storage, actual, shared) = self.primitive_access(source, false, &physical)?;
            return self.read_primitive_storage(source, storage, actual, scalar_type, shared);
        }
        if let Some(view) = view {
            let carrier = record_field_carrier(types, declared_root, path).ok_or(malformed())?;
            let mut logical = carrier.path;
            logical.push(StructuralPathSegment::Field(declaration.identity));
            let (storage, logical_scalar, shared_view) = self.aggregate_view_primitive_access(
                &structural_value,
                view,
                &logical,
                self.aggregate_argument_backings
                    .get(&source)
                    .and_then(|backing| backing.collection_home.as_ref()),
                false,
            )?;
            return self.read_primitive_storage(
                source,
                storage,
                logical_scalar,
                scalar_type,
                shared_view,
            );
        }
        let cell = self.observed_field_cell_in(&structural_value, None, path, field)?;
        if let Some(region) = &projection.byte_region {
            let mut leaf_path = Vec::with_capacity(cell.parent.path.len() + 1);
            leaf_path.extend_from_slice(&cell.parent.path);
            leaf_path.push(StructuralPathSegment::Field(declaration.identity));
            let relative = leaf_path
                .strip_prefix(structural_value.path.as_slice())
                .ok_or(malformed())?;
            let (storage, logical_scalar) =
                self.captured_byte_region_access(&structural_value, region, relative)?;
            return self.read_primitive_storage(
                source,
                storage,
                logical_scalar,
                scalar_type,
                false,
            );
        }
        if self.has_reference_byte_region_for(structural_value.opaque_identity) {
            let mut leaf_path = Vec::with_capacity(cell.parent.path.len() + 1);
            leaf_path.extend_from_slice(&cell.parent.path);
            leaf_path.push(StructuralPathSegment::Field(declaration.identity));
            if let Some((storage, logical_scalar)) =
                self.reference_byte_region_access_at_path(&structural_value, &leaf_path)?
            {
                return self.read_primitive_storage(
                    source,
                    storage,
                    logical_scalar,
                    scalar_type,
                    false,
                );
            }
        }
        let value = self.scalar_field_contents(&cell)?.ok_or(
            if scalar_type == ScalarType::BooleanBits(semantic_vocabulary::BooleanWidth::BYTE) {
                TerminalInterpretError::StructuralBooleanFieldMissing { source, field }
            } else {
                TerminalInterpretError::StructuralScalarFieldMissing { source, field }
            },
        )?;
        if value.scalar_type() != scalar_type {
            return Err(malformed());
        }
        Ok(value)
    }

    pub(crate) fn execute_byte_sequence_read(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        dispatched_operation!(operation => ByteSequenceRead { ref source, index, length, .. });
        let result = operation.result.scalar().ok_or_else(malformed)?;
        let ScalarType::Integer(result_int_type) = result.scalar_type else {
            return Err(malformed());
        };
        if result.qualifications != Default::default()
            || result_int_type.sign() != IntegerSign::Unsigned
            || result_int_type.is_address()
        {
            return Err(malformed());
        }
        let width = match result_int_type.bits() {
            Some(8) => 1,
            Some(32) => 4,
            Some(64) => 8,
            _ => return Err(malformed()),
        };
        let count_type = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is valid");
        let count = |operand| -> Result<u64, TerminalInterpretError> {
            let value = self.values.get(&operand).ok_or_else(malformed)?;
            let TerminalScalarValue::Integer {
                scalar_type,
                value: IntegerValue::Unsigned(value),
            } = *value
            else {
                return Err(malformed());
            };
            if scalar_type != count_type {
                return Err(malformed());
            }
            u64::try_from(value).map_err(|_| malformed())
        };
        let byte_index = count(index)?;
        let byte_length = count(length)?;
        let assembled = self.byte_sequence_read(source, byte_index, byte_length, width)?;
        self.values.insert(
            result.id,
            TerminalScalarValue::Integer {
                scalar_type: result_int_type,
                value: IntegerValue::Unsigned(u128::from(assembled)),
            },
        )?;
        Ok(OperationFlow::Advance)
    }

    pub(crate) fn execute_byte_sequence_length(
        &mut self,
        operation: &terminal_psi::Operation,
    ) -> Result<OperationFlow, TerminalInterpretError> {
        let OperationKind::ByteSequenceLength { source } = &operation.kind else {
            unreachable!("dispatched execute_byte_sequence_length")
        };
        let result = operation.result.scalar().ok_or_else(malformed)?;
        let integer_type = IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is valid");
        if result.scalar_type != ScalarType::Integer(integer_type) {
            return Err(malformed());
        }
        if let Some(bytes) = self.fixed_byte_array_observation(source)? {
            self.values.insert(
                result.id,
                TerminalScalarValue::Integer {
                    scalar_type: integer_type,
                    value: IntegerValue::Unsigned(bytes.len() as u128),
                },
            )?;
            return Ok(OperationFlow::Advance);
        }
        let (selected, binding) = self.readable_byte_descriptor(source)?;
        let length = self.byte_descriptor_length(&binding, &selected)?;
        self.values.insert(
            result.id,
            TerminalScalarValue::Integer {
                scalar_type: integer_type,
                value: IntegerValue::Unsigned(u128::from(length)),
            },
        )?;
        Ok(OperationFlow::Advance)
    }
}
