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
            let copied = TerminalStructuralValue::minted(
                self.local_structural_identities.allocate()?,
                result.structural_type,
                result.qualifications.clone(),
            );
            self.byte_sequence_values.insert(
                result.place,
                ByteSequenceBinding::Immutable(bytes.owned_snapshot()),
            )?;
            self.structural_values.insert(result.place, copied)?;
            return Ok(OperationFlow::Advance);
        }
        let shared_descriptor =
            is_copyable_carrier(self.structural_types().values(), result.structural_type);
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
        let scalar_array_result =
            scalar_array_leaf_shape(self.structural_types().values(), result.structural_type)
                .is_some();
        let primitive_result = self
            .structural_types()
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
                storage.publish(self)?;
                self.structural_values.insert(result.place, copied)?;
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
            _ => return Err(malformed()),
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
                self.structural_types().values(),
                leaf.structural_type,
                occurrence_access,
                result.structural_type,
                result.multiplicity,
            )
        {
            return self.byte_carrier_leaf_copy(&leaf, result);
        }
        if result.is_unrestricted_plain()
            && scalar_array_leaf_shape(self.structural_types().values(), result.structural_type)
                .is_some()
        {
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
        if self
            .structural_types()
            .get(&result.structural_type)
            .is_some_and(|declaration| {
                matches!(declaration.shape, StructuralTypeShape::Reference { .. })
            })
            && !self.reference_referents.contains_key(&source_place)
        {
            return Err(malformed());
        }
        for carrier in self.reference_referents.keys().filter(|carrier| {
            carrier.opaque_identity == source_place.opaque_identity
                && carrier.path.starts_with(&source_place.path)
        }) {
            let reference_type = self.actual_storage_type(&leaf, carrier)?;
            if !self
                .structural_types()
                .get(&reference_type)
                .is_some_and(|declaration| {
                    matches!(
                        declaration.shape,
                        StructuralTypeShape::Reference {
                            access: StructuralAccess::SharedBorrow,
                            ..
                        }
                    )
                })
            {
                return Err(malformed());
            }
        }
        let copied = TerminalStructuralValue {
            opaque_identity: self.local_structural_identities.allocate()?,
            structural_type: result.structural_type,
            qualifications: result.qualifications.clone(),
            projected_qualifications: result.projected_qualifications.clone(),
            path: Vec::new(),
        };
        if self
            .structural_types()
            .get(&result.structural_type)
            .is_some_and(|declaration| {
                matches!(declaration.shape, StructuralTypeShape::ByteSequence(_))
            })
        {
            let argument = StructuralArgument {
                place: source,
                path: copy_path.clone(),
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
            if self.byte_sequence_values.contains_key(&result.place) {
                return Err(malformed());
            }
            self.byte_sequence_values
                .insert(result.place, bytes.with_descriptor_home(copied.clone()))?;
        }
        if self
            .structural_types()
            .get(&result.structural_type)
            .is_some_and(|declaration| {
                matches!(declaration.shape, StructuralTypeShape::ElementView { .. })
            })
        {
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
            let descriptor = descriptor.detached_descriptor();
            if self.element_view_values.contains_key(&result.place) {
                return Err(malformed());
            }
            self.element_view_values.insert(result.place, descriptor)?;
        }
        self.transplant_subtree(
            &StructuralRuntimePlace::from(&leaf),
            &StructuralRuntimePlace::from(&copied),
            false,
        )?;
        self.structural_values.insert(result.place, copied)?;
        self.track_affine_result(result);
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
