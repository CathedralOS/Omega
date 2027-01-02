// Resolves `Lineage` paths segment-by-segment into `Shape`s, enforces read permissions, and validates operation-safety and collection-contract goals.

use super::super::*;

impl<'a> Storage<'a> {
    /// Reading through a pointer depends on its stored binding as well as
    /// its referent. Rebinding that pointer cannot preserve the old read.
    pub(in crate::storage::places) fn backing_access(
        &self,
        references: &mut DescriptorAnalysis<'a>,
        place: &Lineage,
        block: BlockId,
        before: usize,
        concerns: Construct,
    ) -> Checked<BackingAccess> {
        let storage = self.backing(references, place, block, before, concerns)?;
        let mut pointers = Vec::new();
        for (position, segment) in place.segments.iter().enumerate() {
            if *segment == Segment::Referent {
                let prefix = Lineage {
                    root: place.root,
                    segments: place.segments[..position].to_vec(),
                };
                pointers.push(self.backing(references, &prefix, block, before, concerns)?);
            }
        }
        Ok(BackingAccess { storage, pointers })
    }

    pub(in crate::storage::places) fn unsupported(
        &self,
        concerns: Construct,
        detail: &str,
    ) -> terminal_check_tables::Refusal {
        refusal(RefusalReason::Unsupported, self.machine, concerns, detail)
    }

    pub(in crate::storage::places) fn foreign(
        &self,
        concerns: Construct,
        detail: &str,
    ) -> terminal_check_tables::Refusal {
        refusal(
            RefusalReason::ForeignIdentity,
            self.machine,
            concerns,
            detail,
        )
    }

    pub(in crate::storage::places) fn declaration(
        &self,
        id: StructuralTypeId,
        concerns: Construct,
    ) -> Checked<&'a StructuralTypeDeclaration> {
        self.types
            .get(index(id.get()))
            .filter(|declaration| declaration.id == id)
            .ok_or_else(|| self.foreign(concerns, "a structural type is not at its position"))
    }

    pub(in crate::storage::places) fn root_kind(
        &self,
        root: PlaceId,
        concerns: Construct,
    ) -> Checked<StructuralPlaceKind> {
        self.lowered
            .structural_places
            .get(index(root.get()))
            .filter(|declaration| declaration.id == root)
            .map(|declaration| declaration.kind)
            .ok_or_else(|| self.foreign(concerns, "a root place is not declared at its position"))
    }

    pub(in crate::storage::places) fn root_type(
        &self,
        root: PlaceId,
        concerns: Construct,
    ) -> Checked<StructuralTypeId> {
        match self.root_kind(root, concerns)? {
            StructuralPlaceKind::OperationResult {
                structural_type, ..
            }
            | StructuralPlaceKind::ByteSequenceLiteral {
                structural_type, ..
            } => Ok(structural_type),
            StructuralPlaceKind::Parameter { position } => self
                .lowered
                .structural_parameters
                .get(usize::try_from(position).unwrap_or(usize::MAX))
                .filter(|parameter| parameter.position == position && parameter.place == root)
                .or_else(|| {
                    let slot = self.plan.formal_slots.get((position, root.get()))?;
                    self.lowered
                        .structural_parameters
                        .get(*slot)
                        .filter(|parameter| {
                            parameter.position == position && parameter.place == root
                        })
                })
                .map(|parameter| parameter.structural_type)
                .ok_or_else(|| self.foreign(concerns, "a formal's place has no declaration")),
            StructuralPlaceKind::Result => match &self.lowered.result {
                TerminalMachineResult::Structural(result) if result.place == root => {
                    Ok(result.structural_type)
                }
                TerminalMachineResult::Unit
                | TerminalMachineResult::Scalar(_)
                | TerminalMachineResult::Structural(_) => {
                    Err(self.foreign(concerns, "a result place on a machine with none"))
                }
            },
            StructuralPlaceKind::BlockParameter { block, position } => self
                .block(block)?
                .structural_parameters
                .get(usize::try_from(position).unwrap_or(usize::MAX))
                .filter(|parameter| parameter.position == position && parameter.place == root)
                .map(|parameter| parameter.structural_type)
                .ok_or_else(|| self.foreign(concerns, "a block formal's place has no declaration")),
            StructuralPlaceKind::TrivialAffineLocal {
                structural_type, ..
            } => Ok(structural_type),
            StructuralPlaceKind::ProviderAttachment { .. } => Err(self.foreign(
                concerns,
                "a provider attachment place has no machine storage type",
            )),
        }
    }

    pub(in crate::storage::places) fn field_shape(
        &self,
        owner: StructuralTypeId,
        case: Option<semantic_vocabulary::StructuralCaseId>,
        fields: &'a [StructuralFieldDeclaration],
        field: semantic_vocabulary::StructuralFieldId,
        concerns: Construct,
    ) -> Checked<Shape<'a>> {
        let declared = fields
            .get(index(field.get()))
            .filter(|declared| declared.id == field)
            .or_else(|| {
                let slots = &self.plan.type_clauses.field_slots;
                let key = (owner, case, field);
                let position = slots.partition_point(|entry| entry.0 < key);
                let &(_, slot) = slots.get(position).filter(|entry| entry.0 == key)?;
                fields.get(slot).filter(|declared| declared.id == field)
            })
            .ok_or_else(|| self.foreign(concerns, "a field is not of the type it projects"))?;
        match &declared.field_type {
            StructuralFieldType::Atomic(_) | StructuralFieldType::AtomicBoundedInteger(_) => {
                declared
                    .field_type
                    .atomic_cell_type()
                    .map(Shape::Atomic)
                    .ok_or_else(|| {
                        self.foreign(concerns, "an atomic field has an unsupported resident type")
                    })
            }
            StructuralFieldType::Scalar(scalar_type)
            | StructuralFieldType::Erased {
                scalar: Some(scalar_type),
                ..
            } => Ok(Shape::Scalar(*scalar_type)),
            StructuralFieldType::BoundedInteger(integer) => {
                Ok(Shape::Scalar(ScalarType::Integer(integer.integer_type())))
            }
            StructuralFieldType::RefinedScalar(refinement) => {
                Ok(Shape::Scalar(refinement.carrier()))
            }
            StructuralFieldType::IeeeFloat(format) => {
                Ok(Shape::Scalar(ScalarType::IeeeFloat(*format)))
            }
            StructuralFieldType::Structural(nested) => Ok(Shape::Typed(*nested)),
            stored if is_stored_view(stored) => Ok(Shape::View),
            StructuralFieldType::ByteSequence(_)
            | StructuralFieldType::PredicateByteSequence { .. } => Err(self.foreign(
                concerns,
                "a stored byte sequence field must be a shared borrowed view",
            )),
            StructuralFieldType::Erased { scalar: None, .. } => {
                Err(self.foreign(concerns, "an erased non-scalar field has no scalar shape"))
            }
        }
    }

    /// What the place at `lineage` is: resolved segment by segment against
    /// the type the previous segment reached. A `Case` segment must name a
    /// declared case of the exact sum it is applied to.
    pub(in crate::storage::places) fn shape(
        &self,
        place: &Lineage,
        concerns: Construct,
    ) -> Checked<Shape<'a>> {
        self.shape_with(place.root, &place.segments, concerns, |_, _| Ok(true))?
            .ok_or_else(|| self.foreign(concerns, "an unfiltered shape omitted a segment"))
    }

    pub(in crate::storage::places) fn projection_type(
        &self,
        place: &Lineage,
        concerns: Construct,
    ) -> Option<StructuralTypeId> {
        if place.segments.is_empty() {
            return self.root_type(place.root, concerns).ok();
        }
        match self.shape(place, concerns).ok()? {
            Shape::Typed(ty) => Some(ty),
            Shape::ArrayWindow { .. }
            | Shape::Scalar(_)
            | Shape::Atomic(_)
            | Shape::View
            | Shape::Payload(_) => None,
        }
    }

    pub(in crate::storage::places) fn actual_projection(
        &self,
        actual: &Lineage,
        formal_type: StructuralTypeId,
        path: &[CanonicalStructuralPathSegment],
        concerns: Construct,
    ) -> Result<Lineage, crate::Unbound> {
        if path.is_empty() {
            return Ok(actual.clone());
        }
        let path = self
            .projection_type(actual, concerns)
            .and_then(|actual_type| {
                terminal_semantics::call_projection::translate(
                    self.types,
                    formal_type,
                    actual_type,
                    path,
                )
            })
            .ok_or_else(|| {
                crate::Unbound::Refused(self.foreign(
                    concerns,
                    "a contract projection has no corresponding field on the actual storage",
                ))
            })?;
        extended(actual.clone(), &path)
    }

    /// Resolves the `(Shape, root PlaceId)` of an interned `ExactPlaceId` using a
    /// machine-scoped dense per-place table so scanning many sibling or nested
    /// owner places visits each tree node at most once and allocates zero
    /// `Lineage` vectors.
    pub(in crate::storage::places) fn shape_of_place_indexed(
        &self,
        tables: &MachineTables,
        place: ExactPlaceId,
        concerns: Construct,
        resolved: &mut PlaceShapeTable<'a>,
    ) -> Checked<(Shape<'a>, PlaceId)> {
        let slot = index(place.get());
        if let Some(Some(existing)) = resolved.entries.get(slot).copied() {
            return Ok(existing);
        }
        let row = tables.places.checked(place, self.machine, concerns)?;
        let computed = match row.origin {
            terminal_check_tables::bindings::PlaceOrigin::Root(root) => {
                (self.root_shape(root, concerns)?, root)
            }
            terminal_check_tables::bindings::PlaceOrigin::Projection { parent, segment } => {
                let (parent_shape, root) =
                    self.shape_of_place_indexed(tables, parent, concerns, resolved)?;
                (self.step_shape(parent_shape, &segment, concerns)?, root)
            }
        };
        if resolved.entries.len() <= slot {
            resolved.entries.resize(slot + 1, None);
        }
        resolved.entries[slot] = Some(computed);
        Ok(computed)
    }

    #[inline]
    fn root_shape(&self, root: PlaceId, concerns: Construct) -> Checked<Shape<'a>> {
        let root = self.root_type(root, concerns)?;
        Ok(match &self.declaration(root, concerns)?.shape {
            StructuralTypeShape::AtomicCell(cell) => Shape::Atomic(*cell),
            StructuralTypeShape::PrimitiveScalar(scalar_type) => Shape::Scalar(*scalar_type),
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::Reference { .. }
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::ElementView { .. }
            | StructuralTypeShape::Record { .. }
            | StructuralTypeShape::FixedArray { .. }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. }
            | StructuralTypeShape::TargetSum { .. }
            | StructuralTypeShape::TypeParameter => Shape::Typed(root),
        })
    }

    /// Resolve each typed segment once. A consumer may restrict the meanings
    /// it observes, after the ordinary step is validated; zero cannot turn an
    /// extent or a reference into scalar contents merely by sharing its type.
    pub(in crate::storage::places) fn shape_with(
        &self,
        root: PlaceId,
        segments: &[Segment],
        concerns: Construct,
        mut accepts: impl FnMut(&Shape<'a>, &Segment) -> Checked<bool>,
    ) -> Checked<Option<Shape<'a>>> {
        // A root of a primitive type (a scalar home, a borrowed scalar
        // formal) is itself a scalar leaf.
        let mut at = self.root_shape(root, concerns)?;
        for segment in segments {
            let accepted = accepts(&at, segment)?;
            at = self.step_shape(at, segment, concerns)?;
            // Check `accepted` only after validating the segment against `at`,
            // so a caller's filter can never mask a malformed projection.
            if !accepted {
                return Ok(None);
            }
        }
        Ok(Some(at))
    }

    pub(in crate::storage::places) fn shape_from_typed(
        &self,
        start: StructuralTypeId,
        path: &[CanonicalStructuralPathSegment],
        append_extent: bool,
        concerns: Construct,
    ) -> Checked<Shape<'a>> {
        let mut at = Shape::Typed(start);
        for segment in path {
            let step = match segment {
                CanonicalStructuralPathSegment::Field(field) => Segment::Field(*field),
                CanonicalStructuralPathSegment::Case(case) => Segment::Case(*case),
                CanonicalStructuralPathSegment::FixedIndex(position) => {
                    Segment::FixedIndex(*position)
                }
                CanonicalStructuralPathSegment::Referent => Segment::Referent,
            };
            at = self.step_shape(at, &step, concerns)?;
        }
        if append_extent {
            at = self.step_shape(at, &Segment::Extent, concerns)?;
        }
        Ok(at)
    }

    fn step_shape(
        &self,
        at: Shape<'a>,
        segment: &Segment,
        concerns: Construct,
    ) -> Checked<Shape<'a>> {
        Ok(match (at, segment) {
            (
                Shape::Typed(_) | Shape::Scalar(_) | Shape::ArrayWindow { .. },
                Segment::RepresentationView {
                    structural_type,
                    stored_scalar,
                },
            ) => {
                let view = terminal_semantics::StructuralDeclarations::representation_view(
                    &self.type_index,
                    *structural_type,
                    *stored_scalar,
                )
                .ok_or_else(|| {
                    self.foreign(
                        concerns,
                        "a storage view has no matching presentation and codec",
                    )
                })?;
                match view.shape {
                    StructuralTypeShape::AtomicCell(cell) => Shape::Atomic(cell),
                    StructuralTypeShape::PrimitiveScalar(scalar) => Shape::Scalar(scalar),
                    StructuralTypeShape::Opaque
                    | StructuralTypeShape::BorrowingOpaque { .. }
                    | StructuralTypeShape::Reference { .. }
                    | StructuralTypeShape::ByteSequence(_)
                    | StructuralTypeShape::ElementView { .. }
                    | StructuralTypeShape::Record { .. }
                    | StructuralTypeShape::FixedArray { .. }
                    | StructuralTypeShape::Sum { .. }
                    | StructuralTypeShape::Mixed { .. }
                    | StructuralTypeShape::TargetSum { .. }
                    | StructuralTypeShape::TypeParameter => Shape::Typed(view.id),
                }
            }
            (Shape::Payload(_), Segment::RepresentationView { .. }) => {
                return Err(self.foreign(concerns, "a storage view is applied to a case namespace"));
            }
            (Shape::Atomic(_), _) => {
                return Err(self.foreign(concerns, "a place lies beneath an atomic cell"));
            }
            (Shape::Scalar(_), _) => {
                return Err(self.foreign(concerns, "a place lies beneath a scalar field"));
            }
            (Shape::View, Segment::Extent) => Shape::Scalar(ScalarType::Integer(
                semantic_vocabulary::IntegerType::new(
                    semantic_vocabulary::IntegerSign::Unsigned,
                    64,
                )
                .expect("u64 is valid"),
            )),
            (
                Shape::View,
                Segment::FixedIndex(_) | Segment::RuntimeIndex { .. } | Segment::AnyElement,
            ) => Shape::Scalar(ScalarType::Integer(
                semantic_vocabulary::IntegerType::new(
                    semantic_vocabulary::IntegerSign::Unsigned,
                    8,
                )
                .expect("u8 is valid"),
            )),
            (Shape::View, _) => {
                return Err(self.foreign(concerns, "a place lies beneath a stored view"));
            }
            (Shape::Typed(owner), Segment::FixedRange { start, end }) => {
                let element = self
                    .declaration(owner, concerns)?
                    .shape
                    .fixed_range_element(*start, *end)
                    .ok_or_else(|| {
                        self.foreign(concerns, "a range exceeds its fixed backing array")
                    })?;
                Shape::ArrayWindow {
                    element,
                    start: *start,
                    end: *end,
                }
            }
            (Shape::ArrayWindow { .. }, _) => {
                return Err(self.foreign(
                    concerns,
                    "an array window needs a presentation before a further projection",
                ));
            }
            (Shape::Payload(_), Segment::FixedRange { .. }) => {
                return Err(self.foreign(
                    concerns,
                    "a range has no matching fixed array and presentation",
                ));
            }
            (Shape::Typed(owner), Segment::Referent) => {
                let StructuralTypeShape::Reference { referent, .. } =
                    self.declaration(owner, concerns)?.shape
                else {
                    return Err(self.foreign(
                        concerns,
                        "a referent crossing without a reference descriptor",
                    ));
                };
                match self.declaration(referent, concerns)?.shape {
                    StructuralTypeShape::AtomicCell(cell) => Shape::Atomic(cell),
                    StructuralTypeShape::PrimitiveScalar(scalar) => Shape::Scalar(scalar),
                    StructuralTypeShape::Opaque
                    | StructuralTypeShape::BorrowingOpaque { .. }
                    | StructuralTypeShape::Reference { .. }
                    | StructuralTypeShape::ByteSequence(_)
                    | StructuralTypeShape::ElementView { .. }
                    | StructuralTypeShape::Record { .. }
                    | StructuralTypeShape::FixedArray { .. }
                    | StructuralTypeShape::Sum { .. }
                    | StructuralTypeShape::Mixed { .. }
                    | StructuralTypeShape::TargetSum { .. }
                    | StructuralTypeShape::TypeParameter => Shape::Typed(referent),
                }
            }
            (Shape::Payload(_), Segment::Referent) => {
                return Err(self.foreign(concerns, "a referent crossing on a case namespace"));
            }
            (Shape::Typed(owner), Segment::Extent) => {
                let shape = &self.declaration(owner, concerns)?.shape;
                if !shape.is_borrowed_byte_view()
                    && !matches!(
                        shape,
                        StructuralTypeShape::ElementView {
                            access: None
                                | Some(
                                    StructuralAccess::SharedBorrow
                                        | StructuralAccess::MutableBorrow
                                ),
                            ..
                        } | StructuralTypeShape::FixedArray {
                            length: terminal_psi::ArrayExtent::Literal(_),
                            ..
                        }
                    )
                {
                    return Err(self.foreign(
                        concerns,
                        "an extent requires a readable descriptor or a closed array",
                    ));
                }
                Shape::Scalar(ScalarType::Integer(
                    semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Unsigned,
                        64,
                    )
                    .expect("u64 is valid"),
                ))
            }
            (Shape::Payload(_), Segment::Extent) => {
                return Err(self.foreign(concerns, "an extent is applied to a case namespace"));
            }
            (Shape::Typed(owner), Segment::Field(field)) => {
                let Some(fields) = self.declaration(owner, concerns)?.shape.direct_fields() else {
                    return Err(self.foreign(concerns, "a field of storage that is no record"));
                };
                self.field_shape(owner, None, fields, *field, concerns)?
            }
            (Shape::Typed(owner), Segment::Case(case)) => {
                let Some(cases) = self.declaration(owner, concerns)?.shape.sum_cases() else {
                    return Err(self.foreign(concerns, "a case of storage that is no sum"));
                };
                Shape::Payload((
                    owner,
                    cases
                        .iter()
                        .find(|declared| declared.id == *case)
                        .ok_or_else(|| {
                            self.foreign(concerns, "a case is not of the sum it is applied to")
                        })?,
                ))
            }
            (Shape::Payload((owner, case)), Segment::Field(field)) => {
                self.field_shape(owner, Some(case.id), &case.fields, *field, concerns)?
            }
            (Shape::Payload(_), Segment::Case(_)) => {
                return Err(self.foreign(concerns, "a case beneath a case"));
            }
            (
                Shape::Typed(owner),
                Segment::FixedIndex(_) | Segment::RuntimeIndex { .. } | Segment::AnyElement,
            ) if matches!(
                self.declaration(owner, concerns)?.shape,
                StructuralTypeShape::ByteSequence(_)
            ) =>
            {
                let StructuralTypeShape::ByteSequence(carrier) =
                    self.declaration(owner, concerns)?.shape
                else {
                    unreachable!()
                };
                if let Segment::FixedIndex(index) = segment {
                    match carrier {
                        terminal_psi::ByteSequenceCarrier::BoundedView { capacity, .. } => {
                            if *index >= capacity {
                                return Err(self.foreign(
                                    concerns,
                                    "a literal byte index exceeds its declared extent",
                                ));
                            }
                        }
                        terminal_psi::ByteSequenceCarrier::BorrowedView { .. } => {}
                        _ => {
                            return Err(self.foreign(
                                concerns,
                                "a fixed byte index needs a declared fixed extent",
                            ));
                        }
                    }
                }
                Shape::Scalar(ScalarType::Integer(
                    semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Unsigned,
                        8,
                    )
                    .expect("u8 is valid"),
                ))
            }
            (
                Shape::Typed(owner),
                Segment::FixedIndex(_) | Segment::RuntimeIndex { .. } | Segment::AnyElement,
            ) => {
                let element = match self.declaration(owner, concerns)?.shape {
                    StructuralTypeShape::FixedArray {
                        element,
                        length: terminal_psi::ArrayExtent::Literal(length),
                    } => {
                        if matches!(segment, Segment::FixedIndex(index) if *index >= length) {
                            return Err(
                                self.foreign(concerns, "a literal index exceeds its array extent")
                            );
                        }
                        element
                    }
                    StructuralTypeShape::FixedArray {
                        element,
                        length:
                            terminal_psi::ArrayExtent::Parameter { .. }
                            | terminal_psi::ArrayExtent::Application(_),
                    } if matches!(segment, Segment::RuntimeIndex { .. } | Segment::AnyElement) => {
                        element
                    }
                    StructuralTypeShape::ElementView { element, .. } => element,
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
                    | StructuralTypeShape::TypeParameter => {
                        return Err(self.foreign(
                            concerns,
                            "an index needs a closed array or a live view bound",
                        ));
                    }
                };
                match self.declaration(element, concerns)?.shape {
                    StructuralTypeShape::AtomicCell(cell) => Shape::Atomic(cell),
                    StructuralTypeShape::PrimitiveScalar(scalar) => Shape::Scalar(scalar),
                    StructuralTypeShape::Opaque
                    | StructuralTypeShape::BorrowingOpaque { .. }
                    | StructuralTypeShape::Reference { .. }
                    | StructuralTypeShape::ByteSequence(_)
                    | StructuralTypeShape::ElementView { .. }
                    | StructuralTypeShape::Record { .. }
                    | StructuralTypeShape::FixedArray { .. }
                    | StructuralTypeShape::Sum { .. }
                    | StructuralTypeShape::Mixed { .. }
                    | StructuralTypeShape::TargetSum { .. }
                    | StructuralTypeShape::TypeParameter => Shape::Typed(element),
                }
            }
            (
                Shape::Payload(_),
                Segment::FixedIndex(_) | Segment::RuntimeIndex { .. } | Segment::AnyElement,
            ) => {
                return Err(self.foreign(concerns, "an index is applied to a case namespace"));
            }
            (_, Segment::UnknownContents) => {
                return Err(self.foreign(
                    concerns,
                    "unknown contents are not a physical storage projection",
                ));
            }
        })
    }

    /// The place a Terminal Psi storage path names beneath a root. Each
    /// field segment is resolved by the lowered form itself against the type
    /// the previous segment reached (`runtime_structural_field`); this
    /// module compares no identity of its own.
    pub(in crate::storage::places) fn stored_at(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        concerns: Construct,
    ) -> Checked<Lineage> {
        self.stored_beneath(root, path, &[], concerns)
    }

    /// `stored_at` followed by `beneath`, with one shape walk over the
    /// whole place. The walk visits the stored prefix first, so a prefix
    /// that does not resolve fails with the same refusal either way.
    pub(in crate::storage::places) fn stored_beneath(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        beneath: &[Segment],
        concerns: Construct,
    ) -> Checked<Lineage> {
        let mut segments = if path.is_empty() {
            Vec::with_capacity(beneath.len())
        } else {
            terminal_semantics::resolved_structural_path(
                self.type_index,
                self.root_type(root, concerns)?,
                path,
            )
            .map_err(|detail| self.foreign(concerns, detail))?
        };
        segments.extend_from_slice(beneath);
        let place = Lineage { root, segments };
        // Resolving the shape checks each case against the sum it is
        // applied to.
        self.shape(&place, concerns)?;
        Ok(place)
    }

    pub(in crate::storage::places) fn argument(
        &self,
        argument: &StructuralArgument,
        concerns: Construct,
    ) -> Checked<Lineage> {
        self.stored_at(argument.place, &argument.path, concerns)
    }

    pub(in crate::storage::places) fn storage_access(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        concerns: Construct,
        requested: StructuralAccess,
    ) -> Checked<bool> {
        let (multiplicity, authority) = if matches!(
            self.root_kind(root, concerns)?,
            StructuralPlaceKind::ByteSequenceLiteral { .. }
        ) {
            (
                terminal_psi::StructuralMultiplicity::Unrestricted,
                StructuralAccess::SharedBorrow,
            )
        } else {
            let source = terminal_semantics::structural_argument_source(self.lowered, root, 0)
                .ok_or_else(|| {
                    self.foreign(concerns, "a storage operand has no actual declaration")
                })?;
            (source.multiplicity, source.access)
        };
        Ok(terminal_semantics::reference_source_projection_accessible(
            self.type_index,
            self.root_type(root, concerns)?,
            multiplicity,
            authority,
            path,
            requested,
        ))
    }

    /// An operation reading a value needs permission for every reference or
    /// view it crosses, even if a previous store established that value.
    pub(in crate::storage::places) fn require_readable(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        at: Construct,
    ) -> Checked<()> {
        // A read within a produced value or literal uses its own storage.
        // Only arrivals or a crossing into borrowed storage change authority.
        let owns_contents = matches!(
            self.root_kind(root, at)?,
            StructuralPlaceKind::OperationResult { .. }
                | StructuralPlaceKind::TrivialAffineLocal { .. }
                | StructuralPlaceKind::ByteSequenceLiteral { .. }
        ) && !path.iter().any(|step| {
            matches!(
                step,
                StructuralPathSegment::Referent
                    | StructuralPathSegment::RuntimeIndex { .. }
                    | StructuralPathSegment::FixedIndex(_)
            )
        });
        if !owns_contents && !self.storage_access(root, path, at, StructuralAccess::SharedBorrow)? {
            return Err(refusal(
                RefusalReason::Violation,
                self.machine,
                at,
                "cannot read stored contents through write-only access",
            ));
        }
        Ok(())
    }

    pub(in crate::storage::places) fn canonical_stored_at(
        &self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        concerns: Construct,
    ) -> Checked<Lineage> {
        let place = extended(
            Lineage {
                root,
                segments: Vec::new(),
            },
            path,
        )
        .map_err(|unbound| unbound.refusal(self.machine, concerns))?;
        self.shape(&place, concerns)?;
        Ok(place)
    }

    pub(in crate::storage::places) fn canonical_observed(
        &self,
        root: PlaceId,
        path: &[CanonicalStructuralPathSegment],
        concerns: Construct,
    ) -> Checked<Lineage> {
        let place = self.canonical_stored_at(root, path, concerns)?;
        let crosses = path.iter().any(|step| {
            matches!(
                step,
                CanonicalStructuralPathSegment::Referent
                    | CanonicalStructuralPathSegment::FixedIndex(_)
            )
        });
        if crosses {
            let runtime = self
                .type_index
                .descriptor_path(self.root_type(root, concerns)?, &place.segments)
                .ok_or_else(|| {
                    self.foreign(concerns, "a canonical storage read has no storage path")
                })?;
            self.require_readable(root, &runtime, concerns)?;
        } else {
            self.require_readable(root, &[], concerns)?;
        }
        Ok(place)
    }

    pub(in crate::storage::places) fn observed(
        &self,
        root: PlaceId,
        path: &[StructuralPathSegment],
        at: Construct,
    ) -> Checked<Lineage> {
        self.require_readable(root, path, at)?;
        self.stored_at(root, path, at)
    }

    pub(in crate::storage::places) fn observed_argument(
        &self,
        source: &StructuralArgument,
        at: Construct,
    ) -> Checked<Lineage> {
        self.observed(source.place, &source.path, at)
    }

    /// The scalar leaf a read operation observes, or `None` for any other
    /// operation.
    pub(in crate::storage::places) fn read_leaf(
        &self,
        operation: &Operation,
    ) -> Checked<Option<Lineage>> {
        let concerns = Construct::Operation(operation.id);
        let leaf = match &operation.kind {
            OperationKind::ByteSequenceLength { source }
            | OperationKind::ElementViewLength { source } => Some(self.argument(source, concerns)?),
            OperationKind::StructuralByteSequenceFieldLength {
                source,
                path,
                field,
            } => Some(self.argument(
                &self.byte_field_argument(*source, path, *field, concerns)?,
                concerns,
            )?),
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
            | OperationKind::ByteSequenceRead { .. }
            | OperationKind::ByteSequenceWrite { .. }
            | OperationKind::ByteSequenceSubslice { .. }
            | OperationKind::ByteSequencePredicate { .. }
            | OperationKind::ByteSequenceEqual { .. }
            | OperationKind::EstablishElementView { .. }
            | OperationKind::EstablishMutableElementView { .. }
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
            | OperationKind::AtomicFence { .. } => None,
        };
        if let Some(leaf) = leaf {
            return self.descriptor_length_leaf(operation, leaf).map(Some);
        }
        match &operation.kind {
            OperationKind::ScalarStructuralField {
                source,
                path,
                field,
            } => {
                let mut leaf = self.canonical_observed(*source, path, concerns)?;
                leaf.segments.push(Segment::Field(*field));
                if !matches!(self.shape(&leaf, concerns)?, Shape::Scalar(_)) {
                    return Err(
                        self.foreign(concerns, "a scalar read of storage that is no scalar")
                    );
                }
                Ok(Some(leaf))
            }
            OperationKind::PrimitiveScalarRead { source, path } => {
                self.observed(*source, path, concerns).map(Some)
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
            | OperationKind::AtomicFence { .. } => Ok(None),
        }
    }

    /// The interned row of a lineage, when the place table holds one.
    pub(in crate::storage::places) fn interned(
        &self,
        tables: &MachineTables,
        place: &Lineage,
        concerns: Construct,
    ) -> Checked<Option<ExactPlaceId>> {
        let mut at =
            *terminal_check_tables::row(&tables.roots, place.root, self.machine, concerns)?;
        for segment in &place.segments {
            let row = tables.places.checked(at, self.machine, concerns)?;
            let Some(child) = row.child(&tables.places, *segment) else {
                return Ok(None);
            };
            at = child;
        }
        Ok(Some(at))
    }

    /// Whole and stored descriptors expose the same extent leaf. Keeping
    /// one observation rule lets guards and later indexed reads agree on it.
    pub(in crate::storage::places) fn descriptor_length_leaf(
        &self,
        operation: &Operation,
        mut leaf: Lineage,
    ) -> Checked<Lineage> {
        let concerns = Construct::Operation(operation.id);
        let element_count = matches!(operation.kind, OperationKind::ElementViewLength { .. });
        let descriptor = match self.shape(&leaf, concerns)? {
            Shape::View => !element_count,
            Shape::Typed(owner) => {
                let shape = &self.declaration(owner, concerns)?.shape;
                if element_count {
                    matches!(shape, StructuralTypeShape::ElementView { .. })
                } else {
                    shape.is_borrowed_byte_view()
                }
            }
            Shape::ArrayWindow { .. } | Shape::Scalar(_) | Shape::Atomic(_) | Shape::Payload(_) => {
                false
            }
        };
        if !descriptor {
            let reason = if element_count {
                "an element length operation requires an element descriptor"
            } else {
                "a byte length operation requires a byte descriptor"
            };
            return Err(self.foreign(concerns, reason));
        }
        leaf.segments.push(Segment::Extent);
        let Shape::Scalar(scalar_type) = self.shape(&leaf, concerns)? else {
            return Err(self.foreign(concerns, "an extent has no scalar carrier"));
        };
        if !operation
            .result
            .scalar_ref()
            .is_some_and(|result| result.scalar_type == scalar_type)
        {
            return Err(self.foreign(
                concerns,
                "a length result has another scalar carrier than its descriptor extent",
            ));
        }
        Ok(leaf)
    }

    pub(in crate::storage::places) fn operation(
        &self,
        id: OperationId,
        concerns: Construct,
    ) -> Checked<&'a Operation> {
        let (block, after) = self.graph.locate(ProgramPoint::AfterOperation(id))?;
        self.lowered
            .blocks
            .get(index(block.get()))
            .zip(after.checked_sub(1))
            .and_then(|(block, position)| block.operations.get(position))
            .filter(|operation| operation.id == id)
            .ok_or_else(|| self.foreign(concerns, "an operation is not where the graph places it"))
    }

    pub(crate) fn safety_goal(
        &self,
        site: terminal_check_tables::obligations::ExecutionSite,
        obligation: ObligationId,
        types: &IdTable<ValueId, ScalarType>,
    ) -> Checked<Proposition> {
        use terminal_check_tables::obligations::ExecutionSite;
        let concerns = Construct::Obligation(obligation);
        let ExecutionSite::Operation(id) = site else {
            return Err(self.foreign(
                concerns,
                "terminator index bounds must be proved through a collection contract",
            ));
        };
        let operation = self.operation(id, concerns)?;
        if let Some(semantics) =
            terminal_semantics::proof_bearing_scalar_leaf_semantics(operation, types)
                .map_err(crate::semantics_refusal(self.machine, id))?
            && semantics.obligation() == obligation
        {
            return semantics
                .canonical_goal()
                .kernel_proposition()
                .map_err(crate::semantics_refusal(self.machine, id));
        }
        if let OperationKind::EstablishReference {
            source,
            storage:
                Some(terminal_psi::ReferenceStorageView {
                    window_end: Some((_, owned)),
                    ..
                }),
        } = &operation.kind
        {
            if *owned != obligation {
                return Err(self.foreign(concerns, "reference byte window owns another obligation"));
            }
            return terminal_semantics::reference_byte_window_goal(
                self.module,
                self.root_type(source.place, concerns)?,
                operation,
                |id| types.get(id).copied(),
            )
            .map(|(_, goal)| goal)
            .map_err(|reason| {
                if reason == "writable reference view cannot preserve the source's validity" {
                    refusal(RefusalReason::Violation, self.machine, concerns, reason)
                } else {
                    self.foreign(concerns, reason)
                }
            });
        }
        if let OperationKind::ElementViewFixedArray {
            obligation: owned, ..
        } = &operation.kind
        {
            if *owned != obligation {
                return Err(
                    self.foreign(concerns, "a fixed-array reference owns another obligation")
                );
            }
            return self.fixed_array_goal(operation, types);
        }
        if let OperationKind::ByteSequenceRead {
            obligation: owned, ..
        }
        | OperationKind::ByteSequenceWrite {
            obligation: owned, ..
        } = &operation.kind
            && terminal_semantics::byte_sequence_access_width(operation, types)
                .is_some_and(|width| width > 1)
        {
            if *owned != obligation {
                return Err(self.foreign(concerns, "a byte word access owns another obligation"));
            }
            return self.collection_index_goal(operation, types);
        }
        if let OperationKind::EstablishElementView {
            region:
                terminal_psi::ElementViewRegion::WholeRepresentation {
                    obligation: owned, ..
                },
            ..
        } = &operation.kind
        {
            if *owned != obligation {
                return Err(self.foreign(concerns, "a re-view owns another obligation"));
            }
            return self.representation_count_goal(operation);
        }
        if let OperationKind::WriteOnlyPrimitiveStore {
            destination,
            path,
            value,
            range_obligation: Some(owned),
        } = &operation.kind
            && *owned == obligation
        {
            let (root_type, whole, projected, additional) =
                if let Some(parameter) = self.lowered.structural_parameter(*destination) {
                    (
                        parameter.structural_type,
                        parameter.qualifications.as_slice(),
                        parameter.projected_qualifications.as_slice(),
                        parameter.additional_input_qualifications.as_slice(),
                    )
                } else if let Some(result) = self
                    .lowered
                    .operations()
                    .filter_map(|operation| operation.result.structural())
                    .find(|structural| structural.place == *destination)
                {
                    (
                        result.structural_type,
                        result.qualifications.as_slice(),
                        result.projected_qualifications.as_slice(),
                        result.additional_input_qualifications.as_slice(),
                    )
                } else {
                    return Err(self.foreign(
                        concerns,
                        "a primitive store range obligation has no declared destination",
                    ));
                };
            let Some(Some(restriction)) = terminal_semantics::primitive_store_restriction(
                self.type_index,
                self.module.types.structural_domains.iter(),
                root_type,
                whole,
                projected,
                additional,
                path,
            ) else {
                return Err(self.foreign(
                    concerns,
                    "a primitive store range obligation has no declared restriction",
                ));
            };
            return terminal_semantics::scalar_field_requirement(&restriction, *value).ok_or_else(
                || {
                    self.foreign(
                        concerns,
                        "a primitive store range obligation has no scalar goal",
                    )
                },
            );
        }
        Err(self.foreign(
            concerns,
            "operation owns no non-collection operation-safety obligation",
        ))
    }

    /// Independently validate one `CollectionOperationContract` against the
    /// actual Terminal Psi operation or `RuntimeIndex` path at `contract.site`
    /// (checking access, carrier, exact preceding length measurement, exact
    /// selector actuals, and exact array extent), and return the canonical
    /// Terminal Psi bound goal when the site carries a proof-bearing
    /// `terminal_obligation`.
    pub(crate) fn collection_contract_canonical_goal(
        &self,
        contract: &terminal_check_tables::contracts::CollectionOperationContract,
        types: &IdTable<ValueId, ScalarType>,
        concerns: Construct,
    ) -> Checked<Option<Proposition>> {
        use semantic_vocabulary::{IntegerValue, ScalarTerm};
        use terminal_check_tables::obligations::ExecutionSite;
        use terminal_semantics::CollectionExtent;

        let extent_matches = |declared: CollectionExtent, supplied: Option<&ScalarTerm>| -> bool {
            match (declared, supplied) {
                (
                    CollectionExtent::Fixed(expected),
                    Some(ScalarTerm::Integer {
                        value: IntegerValue::Unsigned(actual),
                        ..
                    }),
                ) => *actual == u128::from(expected),
                (
                    CollectionExtent::Parameter { owner, value },
                    Some(ScalarTerm::Value { id, .. }),
                ) => owner == self.machine && *id == value,
                (
                    CollectionExtent::Application(expected),
                    Some(ScalarTerm::Application { application, .. }),
                ) => *application == expected,
                (CollectionExtent::StoredLength | CollectionExtent::LiveLength { .. }, None) => {
                    true
                }
                _ => false,
            }
        };

        let Some(obligation) = contract.terminal_obligation else {
            let ExecutionSite::Operation(id) = contract.site else {
                return Err(self.foreign(
                    concerns,
                    "a bound-free collection contract must name a view formation operation",
                ));
            };
            let operation = self.operation(id, concerns)?;
            let extent = self.array_view_formation(operation)?;
            if !extent_matches(extent, contract.extent.as_ref()) {
                return Err(self.foreign(
                    concerns,
                    "array view collection contract extent disagrees with its backing array",
                ));
            }
            return Ok(None);
        };

        let projections = match contract.site {
            ExecutionSite::Operation(id) => {
                let operation = self.operation(id, concerns)?;
                match &operation.kind {
                    OperationKind::ByteSequenceSubslice {
                        start,
                        end,
                        length,
                        obligation: owned,
                        ..
                    }
                    | OperationKind::ElementViewSubslice {
                        start,
                        end,
                        length,
                        obligation: owned,
                        ..
                    } if *owned == obligation => {
                        if contract.collection_length != Some(*length)
                            || contract.scalar_actuals != [*start, *end]
                        {
                            return Err(self.foreign(
                                concerns,
                                "subslice collection contract actuals disagree with its operation",
                            ));
                        }
                        return self.subslice_goal(operation, types).map(Some);
                    }
                    OperationKind::ByteSequenceRead {
                        index,
                        length,
                        obligation: owned,
                        ..
                    }
                    | OperationKind::StructuralByteSequenceFieldRead {
                        index,
                        length,
                        obligation: owned,
                        ..
                    }
                    | OperationKind::ByteSequenceWrite {
                        index,
                        length,
                        obligation: owned,
                        ..
                    }
                    | OperationKind::ElementViewRead {
                        index,
                        length,
                        obligation: owned,
                        ..
                    }
                    | OperationKind::ElementViewWrite {
                        index,
                        length,
                        obligation: owned,
                        ..
                    } if *owned == obligation => {
                        if contract.collection_length != Some(*length)
                            || contract.scalar_actuals != [*index]
                        {
                            return Err(self.foreign(
                                concerns,
                                "collection read/write contract actuals disagree with its operation",
                            ));
                        }
                        return self.collection_index_goal(operation, types).map(Some);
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
                    | OperationKind::AtomicFence { .. } => operation.kind.structural_projections(),
                }
            }
            ExecutionSite::Block(id) => self.block(id)?.terminator.storage_uses(),
        };

        let preceding = match contract.site {
            ExecutionSite::Operation(id) => {
                let (block, after) = self.graph.locate(ProgramPoint::AfterOperation(id))?;
                let before = after.checked_sub(1).ok_or_else(|| {
                    self.foreign(concerns, "an indexed operation has no position")
                })?;
                &self.block(block)?.operations[..before]
            }
            ExecutionSite::Block(id) => self.block(id)?.operations.as_slice(),
        };

        let mut found = None;
        for projection in projections {
            let Some((step_position, (selector, _))) =
                projection
                    .path
                    .iter()
                    .enumerate()
                    .find_map(|(step_index, step)| {
                        step.runtime_index()
                            .filter(|&(_, owned)| owned == obligation)
                            .map(|pair| (step_index, pair))
                    })
            else {
                continue;
            };
            if contract.scalar_actuals != [selector] {
                return Err(self.foreign(
                    concerns,
                    "runtime index collection contract selector disagrees with its path segment",
                ));
            }
            let root = self.root_type(projection.root, concerns)?;
            let prefix = &projection.path[..step_position];
            let owner_declaration =
                terminal_semantics::runtime_structural_path_tip(self.type_index, root, prefix)
                    .ok_or_else(|| {
                        self.foreign(concerns, "an indexed path lost its actual array type")
                    })?;
            match owner_declaration.shape {
                StructuralTypeShape::FixedArray {
                    length: terminal_psi::ArrayExtent::Literal(extent),
                    ..
                } => {
                    if !extent_matches(CollectionExtent::Fixed(extent), contract.extent.as_ref()) {
                        return Err(self.foreign(
                            concerns,
                            "fixed-array collection contract extent disagrees with its array type",
                        ));
                    }
                }
                StructuralTypeShape::FixedArray {
                    length: terminal_psi::ArrayExtent::Parameter { owner, value },
                    ..
                } => {
                    if !extent_matches(
                        CollectionExtent::Parameter { owner, value },
                        contract.extent.as_ref(),
                    ) {
                        return Err(self.foreign(
                            concerns,
                            "const-generic array collection contract extent disagrees with its array type",
                        ));
                    }
                }
                StructuralTypeShape::FixedArray {
                    length: terminal_psi::ArrayExtent::Application(app),
                    ..
                } => {
                    if !extent_matches(CollectionExtent::Application(app), contract.extent.as_ref())
                    {
                        return Err(self.foreign(
                            concerns,
                            "computed-extent array collection contract disagrees with its array type",
                        ));
                    }
                }
                StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BoundedView { capacity, .. },
                ) => {
                    if !extent_matches(CollectionExtent::Fixed(capacity), contract.extent.as_ref())
                    {
                        return Err(self.foreign(
                            concerns,
                            "bounded-view collection contract extent disagrees with its capacity",
                        ));
                    }
                }
                StructuralTypeShape::ElementView { .. }
                | StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView { .. }
                    | terminal_psi::ByteSequenceCarrier::BoundedOwned { .. },
                ) => {
                    let measured = terminal_semantics::preceding_collection_length(
                        preceding,
                        projection.root,
                        prefix,
                        terminal_semantics::runtime_structural_field(self.type_index, root, prefix)
                            .map(|field| field.id),
                    );
                    if measured.is_none() || contract.collection_length != measured {
                        return Err(self.foreign(
                            concerns,
                            "view runtime-index collection contract length disagrees with its preceding measurement",
                        ));
                    }
                }
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::Reference { .. }
                | StructuralTypeShape::PrimitiveScalar(_)
                | StructuralTypeShape::Record { .. }
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. }
                | StructuralTypeShape::AtomicCell(_)
                | StructuralTypeShape::TypeParameter => {
                    return Err(
                        self.foreign(concerns, "index into storage without a closed array extent")
                    );
                }
            }
            let mut duplicate = false;
            terminal_semantics::visit_runtime_index_goals(
                self.type_index,
                |id| self.declaration(id, concerns).ok(),
                root,
                projection.path,
                types,
                |application| {
                    self.module
                        .scalars
                        .scalar_applications
                        .declaration(application)
                        .and_then(|declaration| declaration.scalar_type())
                },
                |prefix| {
                    terminal_semantics::preceding_collection_length(
                        preceding,
                        projection.root,
                        prefix,
                        terminal_semantics::runtime_structural_field(self.type_index, root, prefix)
                            .map(|field| field.id),
                    )
                },
                |owned, goal| {
                    if owned == obligation {
                        duplicate |= found.replace(goal).is_some();
                    }
                },
            )
            .map_err(|error| {
                use terminal_semantics::RuntimeIndexGoalError;
                match error {
                    RuntimeIndexGoalError::InvalidPath => {
                        self.foreign(concerns, "an indexed path lost its actual array type")
                    }
                    RuntimeIndexGoalError::OpenExtent => {
                        self.foreign(concerns, "index into storage without a closed array extent")
                    }
                    RuntimeIndexGoalError::MissingExtent => self.foreign(
                        concerns,
                        "index into a view without its current descriptor length",
                    ),
                    RuntimeIndexGoalError::MissingSelector => {
                        self.foreign(concerns, "an array selector has no scalar type")
                    }
                    RuntimeIndexGoalError::UnsupportedSelector => {
                        self.foreign(concerns, "array selector without integer bound semantics")
                    }
                }
            })?;
            if duplicate {
                return Err(
                    self.foreign(concerns, "two array projections own one index obligation")
                );
            }
        }
        found.map(Some).ok_or_else(|| {
            self.foreign(
                concerns,
                "collection contract names no matching indexing or range obligation",
            )
        })
    }

    /// Reads and writes prove their bound against the exact descriptor
    /// measured immediately before use. A write additionally needs exclusive
    /// backing access; neither an equal count nor another view supplies it.
    pub(in crate::storage::places) fn collection_index_goal(
        &self,
        operation: &Operation,
        types: &IdTable<ValueId, ScalarType>,
    ) -> Checked<Proposition> {
        let concerns = Construct::Operation(operation.id);
        let byte = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 8)
                .expect("u8 is valid"),
        );
        let element_read = matches!(
            operation.kind,
            OperationKind::ElementViewRead { .. } | OperationKind::ElementViewWrite { .. }
        );
        let (source, index, length) = match &operation.kind {
            OperationKind::ByteSequenceRead {
                source,
                index,
                length,
                ..
            } => {
                self.readable_byte_view(operation, source.place, &source.path)?;
                if source.access == terminal_psi::StructuralAccess::WriteOnlyBorrow
                    || terminal_semantics::byte_sequence_access_width(operation, types).is_none()
                {
                    return Err(
                        self.foreign(concerns, "a byte read must produce a plain u8, u32, or u64")
                    );
                }
                (source.clone(), *index, *length)
            }
            OperationKind::StructuralByteSequenceFieldRead {
                source,
                path,
                field,
                index,
                length,
                ..
            } => {
                let source = self.byte_field_argument(*source, path, *field, concerns)?;
                self.readable_byte_view(operation, source.place, &source.path)?;
                if !operation.result.scalar_ref().is_some_and(|result| {
                    result.scalar_type == byte && result.qualifications == Default::default()
                }) {
                    return Err(self.foreign(concerns, "a byte read must produce a plain u8"));
                }
                (source, *index, *length)
            }
            OperationKind::ByteSequenceWrite {
                destination,
                index,
                length,
                ..
            } => {
                self.writable_byte_view(operation, destination)?;
                if !matches!(operation.result, terminal_psi::OperationResult::Unit)
                    || terminal_semantics::byte_sequence_access_width(operation, types).is_none()
                {
                    return Err(self.foreign(
                        concerns,
                        "a byte store requires a u8, u32, or u64 value and Unit result",
                    ));
                }
                (destination.clone(), *index, *length)
            }
            OperationKind::ElementViewRead {
                source,
                index,
                length,
                path,
                ..
            } => {
                let root = self.root_type(source.place, concerns)?;
                let Some(terminal_psi::StructuralTypeShape::ElementView { element, .. }) =
                    terminal_semantics::runtime_structural_path_tip(
                        self.type_index,
                        root,
                        &source.path,
                    )
                    .map(|declaration| &declaration.shape)
                else {
                    return Err(self.foreign(concerns, "an element read needs a declared view"));
                };
                if !operation.result.scalar_ref().is_some_and(|result| {
                    terminal_semantics::element_view_read_scalar(self.types, *element, path)
                        == Some(result.scalar_type)
                }) {
                    return Err(
                        self.foreign(concerns, "an element read needs a copyable scalar leaf")
                    );
                }
                if source.access != terminal_psi::StructuralAccess::SharedBorrow
                    || !terminal_semantics::structural_projection_authority(
                        self.lowered,
                        self.types,
                        source,
                    )
                    .is_some_and(|available| source.access.admits_referent(available))
                {
                    return Err(self.foreign(concerns, "an element read needs a readable view"));
                }
                (source.clone(), *index, *length)
            }
            OperationKind::ElementViewWrite {
                destination,
                index,
                value,
                length,
                path,
                ..
            } => {
                self.writable_element_view(operation, destination)?;
                let root = self.root_type(destination.place, concerns)?;
                let Some(terminal_psi::StructuralTypeShape::ElementView { element, .. }) =
                    terminal_semantics::runtime_structural_path_tip(
                        self.type_index,
                        root,
                        &destination.path,
                    )
                    .map(|declaration| &declaration.shape)
                else {
                    return Err(self.foreign(concerns, "an element write needs a declared view"));
                };
                if !matches!(operation.result, terminal_psi::OperationResult::Unit)
                    || types.get(*value).copied()
                        != terminal_semantics::element_view_read_scalar(self.types, *element, path)
                {
                    return Err(self.foreign(
                        concerns,
                        "an element write requires a matching scalar leaf value and Unit result",
                    ));
                }
                (destination.clone(), *index, *length)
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
            | OperationKind::ByteSequenceSubslice { .. }
            | OperationKind::ByteSequencePredicate { .. }
            | OperationKind::ByteSequenceEqual { .. }
            | OperationKind::EstablishElementView { .. }
            | OperationKind::EstablishMutableElementView { .. }
            | OperationKind::ElementViewLength { .. }
            | OperationKind::ElementViewSubslice { .. }
            | OperationKind::ElementViewFixedArray { .. }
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
            | OperationKind::AtomicFence { .. } => {
                return Err(self.foreign(concerns, "byte bounds requested for another operation"));
            }
        };
        let (block, after) = self
            .graph
            .locate(ProgramPoint::AfterOperation(operation.id))?;
        let mut expected = self.argument(&source, concerns)?;
        expected.segments.push(Segment::Extent);
        let operations = &self.block(block)?.operations;
        let measurement = after
            .checked_sub(2)
            .and_then(|position| operations.get(position));
        let measured = match measurement {
            Some(measurement) => {
                self.read_leaf(measurement)?.as_ref() == Some(&expected)
                    && measurement
                        .result
                        .scalar_ref()
                        .is_some_and(|result| result.id == length)
            }
            None => false,
        };
        if !measured {
            return Err(self.foreign(
                concerns,
                if element_read {
                    "an element read whose length is not its view's measurement directly before it"
                } else {
                    "a byte operation whose length is not its view's measurement directly before it"
                },
            ));
        }
        let count = ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 64)
                .expect("u64 is valid"),
        );
        if types.get(index).copied() != Some(count) || types.get(length).copied() != Some(count) {
            return Err(self.foreign(
                concerns,
                if element_read {
                    "an element read's index or length is not a u64"
                } else {
                    "a byte operation's index or length is not a u64"
                },
            ));
        }
        terminal_semantics::operation_safety_goal(operation, types)
            .map_err(crate::semantics_refusal(self.machine, operation.id))?
            .map(|(_, goal)| goal)
            .ok_or_else(|| self.foreign(concerns, "a byte operation has no canonical bounds goal"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{StructuralCaseId, StructuralFieldId};
    use terminal_check_tables::RefusalReason;
    use terminal_check_tables::compilation::TerminalCompilation;
    use terminal_psi::{StructuralFieldType, StructuralTypeShape};

    fn prepare(source: &str) -> TerminalCompilation {
        crate::test_pipeline::prepare_source_with_core(source, None)
    }

    fn rewrite_float_fields_to_ieee_variant(program: &mut TerminalCompilation) {
        let mut rewritten = 0usize;
        let TerminalCompilation::Prepared(prepared) = program;
        if let Ok(closure) = &mut prepared.closure {
            for ty in &mut closure.module.types.structural_types {
                if let StructuralTypeShape::Record { fields, .. } = &mut ty.shape {
                    for field in fields {
                        if let StructuralFieldType::Scalar(ScalarType::IeeeFloat(format)) =
                            field.field_type
                        {
                            field.field_type = StructuralFieldType::IeeeFloat(format);
                            rewritten += 1;
                        }
                    }
                }
            }
        }
        assert!(rewritten > 0, "expected at least one f64 field to rewrite");
    }

    #[test]
    fn ieee_float_field_declarations_check_positive_and_uninitialized_negative_twins() {
        let positive_src = r#"
            public data Sample [copy] { reading: f64; }
            public machine inspect(x: f64) -> f64 {
                let items: [Sample; 2] = [Sample { reading: x }, Sample { reading: x }];
                items[0].reading
            }
        "#;
        let mut positive = prepare(positive_src);
        rewrite_float_fields_to_ieee_variant(&mut positive);
        let verdicts = crate::judge_compilation(positive);
        assert!(
            verdicts
                .iter()
                .all(|verdict| matches!(verdict, Ok(crate::RouteVerdict::Accepted(_)))),
            "IeeeFloat record field and array element must be judged and accepted: {verdicts:?}"
        );

        let negative_src = r#"
            public data Sample { reading: f64; }
            public machine inspect(item: Sample) -> f64 {
                let moved: Sample = item;
                let _discard: Sample = moved;
                item.reading
            }
        "#;
        let mut negative = prepare(negative_src);
        rewrite_float_fields_to_ieee_variant(&mut negative);
        let verdicts = crate::judge_compilation(negative);
        assert!(
            verdicts.iter().any(|verdict| matches!(
                verdict,
                Ok(crate::RouteVerdict::Rejected { unestablished, .. }) if !unestablished.is_empty()
            )),
            "uninitialized IeeeFloat field must reject as unestablished: {verdicts:?}"
        );
    }

    #[test]
    fn malformed_field_on_sum_and_case_on_record_refuse_as_foreign_identity() {
        let source = r#"
            public data Pair [copy] { value: u64; }
            public data Choice [copy] { case Left(x: u64); case Right; }
            public machine inspect(pair: Pair, choice: Choice) -> u64 {
                let _c: Choice = choice;
                pair.value
            }
        "#;
        let TerminalCompilation::Prepared(mut prepared) = prepare(source);
        let elaboration = prepared.closure.as_mut().expect("one closure");
        let machine_id = elaboration.module.machines[0].id;
        let machine = &elaboration.module.machines[0];
        let tables = elaboration
            .tables
            .machines
            .get_mut(machine_id)
            .expect("machine tables");
        let formed = crate::formation::FormedModule::new(
            &elaboration.module,
            &elaboration.nominal_calls,
            &elaboration.static_schemas,
        );
        let pair_place = machine.structural_parameters[0].place;
        let choice_place = machine.structural_parameters[1].place;
        let inhabitation =
            crate::discharge::prepare_inhabitation(&elaboration.module, machine_id).unwrap();
        crate::discharge::with_prepared_machine(
            formed,
            None,
            None,
            None,
            false,
            machine_id,
            tables,
            &inhabitation,
            crate::minted::ClaimRows::Alone,
            |prepared_machine, _| {
                let field_on_sum = prepared_machine
                    .storage
                    .shape(
                        &Lineage {
                            root: choice_place,
                            segments: vec![Segment::Field(StructuralFieldId::new(1).unwrap())],
                        },
                        Construct::Machine,
                    )
                    .err()
                    .expect("field projection on sum must refuse");
                assert_eq!(
                    field_on_sum.reason,
                    RefusalReason::ForeignIdentity,
                    "{field_on_sum:?}"
                );
                assert!(
                    field_on_sum
                        .detail
                        .contains("a field of storage that is no record"),
                    "{field_on_sum:?}"
                );

                let case_on_record = prepared_machine
                    .storage
                    .shape(
                        &Lineage {
                            root: pair_place,
                            segments: vec![Segment::Case(StructuralCaseId::new(1).unwrap())],
                        },
                        Construct::Machine,
                    )
                    .err()
                    .expect("case projection on record must refuse");
                assert_eq!(
                    case_on_record.reason,
                    RefusalReason::ForeignIdentity,
                    "{case_on_record:?}"
                );
                assert!(
                    case_on_record
                        .detail
                        .contains("a case of storage that is no sum"),
                    "{case_on_record:?}"
                );
                Ok(())
            },
        )
        .unwrap();
    }
}
