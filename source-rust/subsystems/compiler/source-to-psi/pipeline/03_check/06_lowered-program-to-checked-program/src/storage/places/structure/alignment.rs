// Translates `align_of` observations, `fxsave` buffer alignment goals, and call-site reborrowed alignments into stable `ScalarTerm`s.

use super::super::*;
use semantic_vocabulary::{
    CanonicalStructuralPathSegment as Static, ScalarReadProjection as Projection,
};

impl<'a> Storage<'a> {
    /// Builds the 16-byte buffer alignment goal (`16 <= align_of(buffer)`) for
    /// `fxsave64` / `fxrstor64` (`wiki/spec/language/assembly.md#privilege-and-trap-frame-instructions`).
    pub(crate) fn fx_state_buffer_alignment_goal(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        tables: &MachineTables,
        operation: OperationId,
        concerns: Construct,
    ) -> Checked<Proposition> {
        let Some(lowered_op) = self.lowered.operation(operation) else {
            return Err(self.foreign(concerns, "fx-state obligation names no operation"));
        };
        let OperationKind::FxState { source, .. } = &lowered_op.kind else {
            return Err(self.foreign(
                concerns,
                "fx-state alignment obligation does not name an fx-state operation",
            ));
        };
        let (block, after) = self.graph.locate(ProgramPoint::AfterOperation(operation))?;
        let up_to = after.saturating_sub(1);
        let actual = self.argument(source, concerns)?;
        let backed = self.backing(references, &actual, block, up_to, concerns)?;
        let u64_ty =
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .expect("u64 is a supported carrier");
        let scalar_u64 = ScalarType::Integer(u64_ty);
        let min_term = ScalarTerm::integer(
            u64_ty,
            semantic_vocabulary::IntegerValue::Unsigned(u128::from(
                language_core::inline_assembly::X86_FXSAVE_ALIGNMENT,
            )),
        )
        .expect("16 fits in u64");
        if let Some(backed_place) = backed.single_place() {
            if let Some(steps) = backed_place
                .segments
                .iter()
                .map(|segment| match segment {
                    Segment::Field(field) => Some(Static::Field(*field)),
                    Segment::Case(case) => Some(Static::Case(*case)),
                    Segment::FixedIndex(index) => Some(Static::FixedIndex(*index)),
                    Segment::Referent => Some(Static::Referent),
                    Segment::FixedRange { .. }
                    | Segment::RuntimeIndex { .. }
                    | Segment::Extent
                    | Segment::RepresentationView { .. }
                    | Segment::AnyElement
                    | Segment::UnknownContents => None,
                })
                .collect::<Option<Vec<_>>>()
                && let Ok(root_type) = self.root_type(backed_place.root, concerns)
                && let Some(path) = terminal_semantics::canonical_structural_storage_path(
                    self.type_index,
                    root_type,
                    &steps,
                )
            {
                let (bound_minimum, _) = terminal_semantics::storage_alignment_bounds(
                    self.types,
                    self.lowered,
                    backed_place.root,
                    &path,
                );
                let layout_minimum = terminal_semantics::guaranteed_module_storage_alignment(
                    self.module,
                    root_type,
                    &path,
                )
                .unwrap_or(1);
                let minimum = bound_minimum.max(layout_minimum);
                if minimum >= language_core::inline_assembly::X86_FXSAVE_ALIGNMENT {
                    let proven = ScalarTerm::integer(
                        u64_ty,
                        semantic_vocabulary::IntegerValue::Unsigned(u128::from(minimum)),
                    )
                    .expect("alignment fits in u64");
                    return Ok(Proposition::LessOrEqual(min_term, proven));
                }
                if let Some(known) = self.known_alignment_term(backed_place.root, &path, scalar_u64)
                {
                    return Ok(Proposition::LessOrEqual(min_term, known));
                }
            }
            if let Some(term) = self.alignment_term(tables, backed_place, &[], scalar_u64)? {
                return Ok(Proposition::LessOrEqual(min_term, term));
            }
        }
        if let Some(term) = self.alignment_term(tables, &actual, &[], scalar_u64)? {
            return Ok(Proposition::LessOrEqual(min_term, term));
        }
        // Fail closed to 1-byte alignment when no static layout, known bound, or
        // stable observation can prove the 16-byte `fxsave`/`fxrstor` requirement.
        let fallback_alignment =
            ScalarTerm::integer(u64_ty, semantic_vocabulary::IntegerValue::Unsigned(1))
                .expect("1 fits in u64");
        Ok(Proposition::LessOrEqual(min_term, fallback_alignment))
    }

    pub(in crate::storage::places) fn bind_alignment(
        &self,
        tables: &MachineTables,
        actual: &Lineage,
        path: &[Projection],
        value_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        self.alignment_term(tables, actual, path, value_type)
            .map_err(crate::Unbound::Refused)?
            .ok_or(crate::Unbound::Unproved(
                "the observed alignment has no stable correspondence to this storage",
            ))
    }

    /// Reborrowing a field starts with the geometry of the formal. Even the
    /// same address can yield different observations if enclosing storage
    /// imposes a smaller cap (for example, a packed record field).
    pub(in crate::storage::places) fn alignment_at_call(
        &self,
        tables: &MachineTables,
        actual: &Lineage,
        formal: &terminal_psi::StructuralParameterDeclaration,
        path: &[Projection],
        value_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        if formal.access == StructuralAccess::Owned {
            return Err(crate::Unbound::Unproved(
                "an owned parameter gets its own storage at the call",
            ));
        }
        let concerns = Construct::Machine;
        let same_type = match self
            .shape(actual, concerns)
            .map_err(crate::Unbound::Refused)?
        {
            Shape::Typed(current) => {
                current == formal.structural_type
                    || self.reads_as_lent_view(current, formal.structural_type)
            }
            Shape::Scalar(current) => matches!(
                self.declaration(formal.structural_type, concerns).map_err(crate::Unbound::Refused)?.shape,
                StructuralTypeShape::PrimitiveScalar(carrier) if carrier == current
            ),
            Shape::ArrayWindow { .. } | Shape::Atomic(_) | Shape::View | Shape::Payload(_) => false,
        };
        if !same_type {
            return Err(crate::Unbound::Unproved(
                "the borrowed alignment subject needs the same carrier at the call",
            ));
        }
        let observed = self
            .alignment_path(tables, actual, path, value_type)
            .map_err(crate::Unbound::Refused)?
            .ok_or(crate::Unbound::Unproved(
                "the observed alignment has no stable correspondence to this storage",
            ))?;
        let root = self
            .root_type(actual.root, concerns)
            .map_err(crate::Unbound::Refused)?;
        let (_, location) = observed
            .split_last()
            .expect("alignment is a terminal observation");
        let actual_path = self.static_alignment_path(root, location);
        if !actual.segments.is_empty() {
            let mut geometry =
                terminal_semantics::ReferenceStorageGeometry::new(self.type_index, |id| {
                    Err(terminal_semantics::StorageGeometryError::UnresolvedExtent(
                        id,
                    ))
                });
            let actual_cap = actual_path
                .as_deref()
                .and_then(|path| geometry.location_alignment_limit(root, path));
            let formal_cap = self
                .static_alignment_path(formal.structural_type, path)
                .and_then(|path| geometry.location_alignment_limit(formal.structural_type, &path));
            if !actual_cap
                .zip(formal_cap)
                .is_some_and(|(left, right)| left == right)
            {
                return Err(crate::Unbound::Unproved(
                    "the projected actual and formal need corresponding alignment guarantees",
                ));
            }
        }
        let term =
            ScalarTerm::structural_read(actual.root, observed, value_type).map_err(|_| {
                crate::Unbound::Unproved(
                    "the observed alignment has no stable correspondence to this storage",
                )
            })?;
        Ok(actual_path
            .as_deref()
            .and_then(|path| self.known_alignment_term(actual.root, path, value_type))
            .unwrap_or(term))
    }

    fn static_alignment_path(
        &self,
        root: StructuralTypeId,
        path: &[Projection],
    ) -> Option<Vec<StructuralPathSegment>> {
        let steps = path
            .iter()
            .map(|step| match step {
                Projection::Static(step) => Some(*step),
                Projection::Referent => Some(Static::Referent),
                Projection::Extent | Projection::Alignment | Projection::Index(_) => None,
            })
            .collect::<Option<Vec<_>>>()?;
        terminal_semantics::canonical_structural_storage_path(self.type_index, root, &steps)
    }

    pub(in crate::storage::places) fn known_alignment_term(
        &self,
        place: PlaceId,
        path: &[StructuralPathSegment],
        value_type: ScalarType,
    ) -> Option<ScalarTerm> {
        let alignment =
            terminal_semantics::known_storage_alignment(self.types, self.lowered, place, path)?;
        Some(ScalarTerm::Integer {
            scalar_type: value_type.as_integer()?,
            value: semantic_vocabulary::IntegerValue::Unsigned(u128::from(alignment)),
        })
    }

    /// Writes to inline bytes preserve their location. A shared input loan
    /// keeps a descriptor's backing fixed when a projection crosses it.
    pub(in crate::storage::places) fn alignment_term(
        &self,
        tables: &MachineTables,
        actual: &Lineage,
        path: &[Projection],
        value_type: ScalarType,
    ) -> Checked<Option<ScalarTerm>> {
        let Some(observed) = self.alignment_path(tables, actual, path, value_type)? else {
            return Ok(None);
        };
        Ok(ScalarTerm::structural_read(actual.root, observed, value_type).ok())
    }

    fn alignment_path(
        &self,
        tables: &MachineTables,
        actual: &Lineage,
        path: &[Projection],
        value_type: ScalarType,
    ) -> Checked<Option<Vec<Projection>>> {
        let concerns = Construct::Machine;
        let kind = self.root_kind(actual.root, concerns)?;
        let (input_access, producer) = match kind {
            StructuralPlaceKind::Parameter { .. } => (
                terminal_psi::StructuralParameterDeclaration::find_by_place(
                    &self.lowered.structural_parameters,
                    actual.root,
                )
                .map(|input| input.access),
                None,
            ),
            // A new iteration can establish the same local name at a new location.
            StructuralPlaceKind::OperationResult { producer, .. } => {
                let (block, _) = self.graph.locate(ProgramPoint::AfterOperation(producer))?;
                if self.graph.in_cycle(block)? {
                    return Ok(None);
                }
                (None, Some(producer))
            }
            StructuralPlaceKind::BlockParameter { block, .. } if !self.graph.in_cycle(block)? => {
                (None, None)
            }
            StructuralPlaceKind::BlockParameter { .. }
            | StructuralPlaceKind::Result
            | StructuralPlaceKind::ByteSequenceLiteral { .. }
            | StructuralPlaceKind::ProviderAttachment { .. }
            | StructuralPlaceKind::TrivialAffineLocal { .. } => return Ok(None),
        };

        let mut observed = Vec::with_capacity(actual.segments.len() + path.len() + 1);
        for segment in &actual.segments {
            observed.push(match *segment {
                Segment::Field(field) => Static::Field(field).into(),
                Segment::Case(case) => Static::Case(case).into(),
                Segment::FixedIndex(index) => Static::FixedIndex(index).into(),
                Segment::Referent => Projection::Referent,
                Segment::RuntimeIndex { selector } => {
                    let scalar_type = tables
                        .values
                        .checked(selector, self.machine, concerns)?
                        .scalar_type;
                    Projection::Index(Box::new(ScalarTerm::value(selector, scalar_type)))
                }
                Segment::FixedRange { .. }
                | Segment::Extent
                | Segment::RepresentationView { .. }
                | Segment::AnyElement
                | Segment::UnknownContents => return Ok(None),
            });
        }
        observed.extend_from_slice(path);
        observed.push(Projection::Alignment);
        let root_type = self.root_type(actual.root, concerns)?;
        let mut view_elements = Vec::new();
        let mut references = Vec::new();
        let scalar_type = terminal_semantics::structural_read_type_with_crossings(
            self.type_index,
            root_type,
            &observed,
            |position, extent| {
                if extent.is_none() {
                    view_elements.push(position);
                }
            },
            |position, access| references.push((position, access)),
        );
        if scalar_type != Some(value_type) {
            return Ok(None);
        }
        let crossings = view_elements.len() + references.len();
        if crossings != 0 && input_access != Some(StructuralAccess::SharedBorrow) {
            // A write anywhere that may reach this mutable or owned input can
            // replace a descriptor. If the first descriptor leads into exclusive
            // storage, bytes beyond that crossing may also contain a replaceable
            // descriptor.
            let behind_shared_reference = references.first().is_some_and(|(position, access)| {
                *access == StructuralAccess::SharedBorrow
                    && !view_elements.first().is_some_and(|first| position >= first)
            });
            let replaceable = match producer {
                // The producer establishes this descriptor once. Releasing or
                // moving it ends that value's lifetime without supplying a new
                // backing. A later initialization is a separate logged store.
                Some(producer) => self.writes_reaching_root(actual.root).any(|write| {
                    write.operation != producer && !matches!(write.stored, Stored::Vacated)
                }),
                None => {
                    if let Some(access) = input_access {
                        match access {
                            StructuralAccess::MutableBorrow => {
                                self.storage_ever_written(actual.root)
                            }
                            StructuralAccess::Owned => self
                                .writes_reaching_root(actual.root)
                                .any(|write| !matches!(write.stored, Stored::Vacated)),
                            StructuralAccess::SharedBorrow | StructuralAccess::WriteOnlyBorrow => {
                                true
                            }
                        }
                    } else {
                        true
                    }
                }
            };
            if (crossings > 1 && !behind_shared_reference) || replaceable {
                return Ok(None);
            }
        }
        // Element views start a new geometry region at the selected element.
        // A captured literal zero therefore has the same cap as a first-element
        // clause. Inline arrays retain their original selector and its geometry.
        for position in view_elements {
            if let Projection::Index(index) = &observed[position]
                && let Some(index) = index_literal(self, tables, index)
                && let Some(index) = match index {
                    semantic_vocabulary::IntegerValue::Unsigned(unsigned) => {
                        u64::try_from(unsigned).ok()
                    }
                    semantic_vocabulary::IntegerValue::Signed(signed) => u64::try_from(signed).ok(),
                }
            {
                observed[position] = Static::FixedIndex(index).into();
            }
        }
        Ok(Some(observed))
    }
}

impl AtCall<'_, '_> {
    pub(in crate::storage::places) fn bind_call_alignment(
        &mut self,
        actual: &Lineage,
        formal: &terminal_psi::StructuralParameterDeclaration,
        location: &[Projection],
        value_type: ScalarType,
    ) -> Result<ScalarTerm, crate::Unbound> {
        // Lending a shared view captures its descriptor. Indexing that copy
        // still measures the backing of the original descriptor.
        if actual.segments.is_empty()
            && matches!(
                location.first(),
                Some(Projection::Index(_) | Projection::Static(Static::FixedIndex(_)))
            )
            && is_shared_view(
                &self
                    .storage
                    .declaration(formal.structural_type, self.concerns)
                    .map_err(crate::Unbound::Refused)?
                    .shape,
            )
            && let Reached::Input(source) = self.reaching_whole_root(actual.root)?
            && source != actual.root
        {
            let term = self.storage.alignment_at_call(
                self.tables,
                &Lineage {
                    root: source,
                    segments: Vec::new(),
                },
                formal,
                location,
                value_type,
            );
            if !matches!(term, Err(crate::Unbound::Unproved(_))) {
                return term;
            }
        }
        self.storage
            .alignment_at_call(self.tables, actual, formal, location, value_type)
    }
}
